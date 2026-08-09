#include <lean/lean.h>

#include <limits.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <bcrypt.h>
#elif defined(__APPLE__)
#include <CommonCrypto/CommonDigest.h>
#include <CommonCrypto/CommonHMAC.h>
#include <CommonCrypto/CommonKeyDerivation.h>
#include <CoreFoundation/CoreFoundation.h>
#include <Security/Security.h>
#else
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>
#include <openssl/rsa.h>
#endif

static lean_obj_res pdd_crypto_error(const char *message) {
  return lean_io_result_mk_error(
      lean_mk_io_user_error(lean_mk_string(message)));
}

static lean_obj_res pdd_crypto_output_error(
    lean_object *output,
    const char *message) {
  lean_dec(output);
  return pdd_crypto_error(message);
}

static lean_object *pdd_crypto_bytes(size_t size) {
  return lean_alloc_sarray(1, size, size);
}

static void pdd_write_u32be(uint8_t output[4], uint32_t value) {
  output[0] = (uint8_t)(value >> 24);
  output[1] = (uint8_t)(value >> 16);
  output[2] = (uint8_t)(value >> 8);
  output[3] = (uint8_t)value;
}

static lean_obj_res pdd_crypto_public_components_result(
    const uint8_t *modulus,
    size_t modulus_size,
    const uint8_t *exponent,
    size_t exponent_size) {
  lean_object *output;
  uint8_t *destination;

  while (modulus_size > 1 && modulus[0] == 0) {
    modulus++;
    modulus_size--;
  }
  while (exponent_size > 1 && exponent[0] == 0) {
    exponent++;
    exponent_size--;
  }
  if (modulus_size == 0 || exponent_size == 0 ||
      modulus_size > UINT32_MAX ||
      exponent_size > SIZE_MAX - modulus_size - 4) {
    return pdd_crypto_error("invalid RSA public components");
  }
  output = pdd_crypto_bytes(4 + modulus_size + exponent_size);
  destination = lean_sarray_cptr(output);
  pdd_write_u32be(destination, (uint32_t)modulus_size);
  memcpy(destination + 4, modulus, modulus_size);
  memcpy(destination + 4 + modulus_size, exponent, exponent_size);
  return lean_io_result_mk_ok(output);
}

#if defined(_WIN32)

static int pdd_nt_success(NTSTATUS status) {
  return status >= 0;
}

static int pdd_windows_sha256(
    const uint8_t *input,
    size_t input_size,
    uint8_t output[32]) {
  BCRYPT_ALG_HANDLE algorithm = NULL;
  BCRYPT_HASH_HANDLE hash = NULL;
  PUCHAR hash_object = NULL;
  DWORD object_size = 0;
  DWORD received = 0;
  NTSTATUS status;
  int ok = 0;

  if (input_size > ULONG_MAX) {
    return 0;
  }

  status = BCryptOpenAlgorithmProvider(
      &algorithm, BCRYPT_SHA256_ALGORITHM, NULL, 0);
  if (!pdd_nt_success(status)) {
    goto cleanup;
  }
  status = BCryptGetProperty(
      algorithm,
      BCRYPT_OBJECT_LENGTH,
      (PUCHAR)&object_size,
      sizeof(object_size),
      &received,
      0);
  if (!pdd_nt_success(status)) {
    goto cleanup;
  }
  hash_object = (PUCHAR)HeapAlloc(
      GetProcessHeap(), HEAP_ZERO_MEMORY, object_size);
  if (hash_object == NULL) {
    goto cleanup;
  }
  status = BCryptCreateHash(
      algorithm, &hash, hash_object, object_size, NULL, 0, 0);
  if (!pdd_nt_success(status)) {
    goto cleanup;
  }
  status = BCryptHashData(
      hash, (PUCHAR)input, (ULONG)input_size, 0);
  if (!pdd_nt_success(status)) {
    goto cleanup;
  }
  status = BCryptFinishHash(hash, output, 32, 0);
  ok = pdd_nt_success(status);

cleanup:
  if (hash != NULL) {
    BCryptDestroyHash(hash);
  }
  if (hash_object != NULL) {
    HeapFree(GetProcessHeap(), 0, hash_object);
  }
  if (algorithm != NULL) {
    BCryptCloseAlgorithmProvider(algorithm, 0);
  }
  return ok;
}

#endif

LEAN_EXPORT lean_obj_res pdd_crypto_random_bytes(
    size_t byte_count,
    lean_obj_arg world) {
  lean_object *output;
  (void)world;

#if defined(_WIN32)
  if (byte_count > ULONG_MAX) {
    return pdd_crypto_error("random byte request is too large");
  }
#elif !defined(__APPLE__)
  if (byte_count > INT_MAX) {
    return pdd_crypto_error("random byte request is too large");
  }
#endif

  output = pdd_crypto_bytes(byte_count);

#if defined(_WIN32)
  if (!pdd_nt_success(BCryptGenRandom(
          NULL,
          lean_sarray_cptr(output),
          (ULONG)byte_count,
          BCRYPT_USE_SYSTEM_PREFERRED_RNG))) {
    return pdd_crypto_output_error(
        output, "Windows CNG random generation failed");
  }
#elif defined(__APPLE__)
  if (SecRandomCopyBytes(
          kSecRandomDefault,
          byte_count,
          lean_sarray_cptr(output)) != errSecSuccess) {
    return pdd_crypto_output_error(
        output, "Apple Security random generation failed");
  }
#else
  if (RAND_bytes(lean_sarray_cptr(output), (int)byte_count) != 1) {
    return pdd_crypto_output_error(
        output, "OpenSSL random generation failed");
  }
#endif

  return lean_io_result_mk_ok(output);
}

LEAN_EXPORT lean_obj_res pdd_crypto_sha256(
    b_lean_obj_arg input,
    lean_obj_arg world) {
  size_t input_size = lean_sarray_size(input);
  const uint8_t *input_data = lean_sarray_cptr(input);
  lean_object *output = pdd_crypto_bytes(32);
  (void)world;

#if defined(_WIN32)
  if (!pdd_windows_sha256(
          input_data, input_size, lean_sarray_cptr(output))) {
    return pdd_crypto_output_error(
        output, "Windows CNG SHA-256 failed");
  }
#elif defined(__APPLE__)
  if (input_size > UINT32_MAX) {
    return pdd_crypto_output_error(
        output, "SHA-256 input is too large");
  }
  if (CC_SHA256(
          input_data,
          (CC_LONG)input_size,
          lean_sarray_cptr(output)) == NULL) {
    return pdd_crypto_output_error(
        output, "Apple CommonCrypto SHA-256 failed");
  }
#else
  unsigned int output_size = 0;
  if (EVP_Digest(
          input_data,
          input_size,
          lean_sarray_cptr(output),
          &output_size,
          EVP_sha256(),
          NULL) != 1 || output_size != 32) {
    return pdd_crypto_output_error(
        output, "OpenSSL SHA-256 failed");
  }
#endif

  return lean_io_result_mk_ok(output);
}

LEAN_EXPORT lean_obj_res pdd_crypto_hmac_sha256(
    b_lean_obj_arg key,
    b_lean_obj_arg message,
    lean_obj_arg world) {
  size_t key_size = lean_sarray_size(key);
  size_t message_size = lean_sarray_size(message);
  const uint8_t *key_data = lean_sarray_cptr(key);
  const uint8_t *message_data = lean_sarray_cptr(message);
  lean_object *output = pdd_crypto_bytes(32);
  (void)world;

#if defined(_WIN32)
  BCRYPT_ALG_HANDLE algorithm = NULL;
  BCRYPT_HASH_HANDLE hash = NULL;
  PUCHAR hash_object = NULL;
  DWORD object_size = 0;
  DWORD received = 0;
  NTSTATUS status;

  if (key_size > ULONG_MAX || message_size > ULONG_MAX) {
    return pdd_crypto_output_error(output, "HMAC-SHA256 input is too large");
  }
  status = BCryptOpenAlgorithmProvider(
      &algorithm,
      BCRYPT_SHA256_ALGORITHM,
      NULL,
      BCRYPT_ALG_HANDLE_HMAC_FLAG);
  if (!pdd_nt_success(status)) {
    return pdd_crypto_output_error(
        output, "Windows CNG HMAC provider initialization failed");
  }
  status = BCryptGetProperty(
      algorithm,
      BCRYPT_OBJECT_LENGTH,
      (PUCHAR)&object_size,
      sizeof(object_size),
      &received,
      0);
  if (!pdd_nt_success(status)) {
    BCryptCloseAlgorithmProvider(algorithm, 0);
    return pdd_crypto_output_error(
        output, "Windows CNG HMAC object sizing failed");
  }
  hash_object = (PUCHAR)HeapAlloc(
      GetProcessHeap(), HEAP_ZERO_MEMORY, object_size);
  if (hash_object == NULL) {
    BCryptCloseAlgorithmProvider(algorithm, 0);
    return pdd_crypto_output_error(
        output, "Windows CNG HMAC object allocation failed");
  }
  status = BCryptCreateHash(
      algorithm,
      &hash,
      hash_object,
      object_size,
      (PUCHAR)key_data,
      (ULONG)key_size,
      0);
  if (pdd_nt_success(status)) {
    status = BCryptHashData(
        hash, (PUCHAR)message_data, (ULONG)message_size, 0);
  }
  if (pdd_nt_success(status)) {
    status = BCryptFinishHash(hash, lean_sarray_cptr(output), 32, 0);
  }
  if (hash != NULL) {
    BCryptDestroyHash(hash);
  }
  HeapFree(GetProcessHeap(), 0, hash_object);
  BCryptCloseAlgorithmProvider(algorithm, 0);
  if (!pdd_nt_success(status)) {
    return pdd_crypto_output_error(output, "Windows CNG HMAC-SHA256 failed");
  }
#elif defined(__APPLE__)
  CCHmac(
      kCCHmacAlgSHA256,
      key_data,
      key_size,
      message_data,
      message_size,
      lean_sarray_cptr(output));
#else
  unsigned int output_size = 0;
  if (key_size > INT_MAX ||
      HMAC(
          EVP_sha256(),
          key_data,
          (int)key_size,
          message_data,
          message_size,
          lean_sarray_cptr(output),
          &output_size) == NULL ||
      output_size != 32) {
    return pdd_crypto_output_error(output, "OpenSSL HMAC-SHA256 failed");
  }
#endif

  return lean_io_result_mk_ok(output);
}

LEAN_EXPORT lean_obj_res pdd_crypto_pbkdf2_sha256(
    b_lean_obj_arg password,
    b_lean_obj_arg salt,
    uint32_t iterations,
    lean_obj_arg world) {
  size_t password_size = lean_sarray_size(password);
  size_t salt_size = lean_sarray_size(salt);
  const uint8_t *password_data = lean_sarray_cptr(password);
  const uint8_t *salt_data = lean_sarray_cptr(salt);
  lean_object *output = pdd_crypto_bytes(32);
  (void)world;

  if (iterations == 0) {
    return pdd_crypto_output_error(
        output, "PBKDF2 iteration count must be positive");
  }

#if defined(_WIN32)
  BCRYPT_ALG_HANDLE algorithm = NULL;
  NTSTATUS status;
  if (password_size > ULONG_MAX || salt_size > ULONG_MAX) {
    return pdd_crypto_output_error(
        output, "PBKDF2 input is too large");
  }
  status = BCryptOpenAlgorithmProvider(
      &algorithm,
      BCRYPT_SHA256_ALGORITHM,
      NULL,
      BCRYPT_ALG_HANDLE_HMAC_FLAG);
  if (!pdd_nt_success(status)) {
    return pdd_crypto_output_error(
        output,
        "Windows CNG PBKDF2 provider initialization failed");
  }
  status = BCryptDeriveKeyPBKDF2(
      algorithm,
      (PUCHAR)password_data,
      (ULONG)password_size,
      (PUCHAR)salt_data,
      (ULONG)salt_size,
      (ULONGLONG)iterations,
      lean_sarray_cptr(output),
      32,
      0);
  BCryptCloseAlgorithmProvider(algorithm, 0);
  if (!pdd_nt_success(status)) {
    return pdd_crypto_output_error(
        output, "Windows CNG PBKDF2-HMAC-SHA256 failed");
  }
#elif defined(__APPLE__)
  if (iterations > UINT_MAX) {
    return pdd_crypto_output_error(
        output, "PBKDF2 iteration count is too large");
  }
  if (CCKeyDerivationPBKDF(
          kCCPBKDF2,
          (const char *)password_data,
          password_size,
          salt_data,
          salt_size,
          kCCPRFHmacAlgSHA256,
          (unsigned int)iterations,
          lean_sarray_cptr(output),
          32) != kCCSuccess) {
    return pdd_crypto_output_error(
        output,
        "Apple CommonCrypto PBKDF2-HMAC-SHA256 failed");
  }
#else
  if (password_size > INT_MAX || salt_size > INT_MAX
      || iterations > INT_MAX) {
    return pdd_crypto_output_error(
        output, "PBKDF2 input is too large");
  }
  if (PKCS5_PBKDF2_HMAC(
          (const char *)password_data,
          (int)password_size,
          salt_data,
          (int)salt_size,
          (int)iterations,
          EVP_sha256(),
          32,
          lean_sarray_cptr(output)) != 1) {
    return pdd_crypto_output_error(
        output, "OpenSSL PBKDF2-HMAC-SHA256 failed");
  }
#endif

  return lean_io_result_mk_ok(output);
}

LEAN_EXPORT lean_obj_res pdd_crypto_constant_time_equal(
    b_lean_obj_arg left,
    b_lean_obj_arg right,
    lean_obj_arg world) {
  size_t left_size = lean_sarray_size(left);
  size_t right_size = lean_sarray_size(right);
  int equal = 0;
  (void)world;

  if (left_size == right_size) {
#if !defined(_WIN32) && !defined(__APPLE__)
    equal = CRYPTO_memcmp(
        lean_sarray_cptr(left),
        lean_sarray_cptr(right),
        left_size) == 0;
#else
    const uint8_t *left_data = lean_sarray_cptr(left);
    const uint8_t *right_data = lean_sarray_cptr(right);
    volatile uint8_t difference = 0;
    size_t index;
    for (index = 0; index < left_size; ++index) {
      difference |= left_data[index] ^ right_data[index];
    }
    equal = difference == 0;
#endif
  }

  return lean_io_result_mk_ok(lean_box(equal ? 1 : 0));
}

#if defined(__APPLE__)

static int pdd_der_read_length(
    const uint8_t **cursor,
    const uint8_t *end,
    size_t *length) {
  uint8_t first;
  size_t count;
  size_t value = 0;
  if (*cursor >= end) {
    return 0;
  }
  first = *(*cursor)++;
  if ((first & 0x80) == 0) {
    *length = first;
    return (size_t)(end - *cursor) >= *length;
  }
  count = first & 0x7f;
  if (count == 0 || count > sizeof(size_t) ||
      (size_t)(end - *cursor) < count) {
    return 0;
  }
  while (count-- > 0) {
    value = (value << 8) | *(*cursor)++;
  }
  if ((size_t)(end - *cursor) < value) {
    return 0;
  }
  *length = value;
  return 1;
}

static int pdd_der_read_tlv(
    const uint8_t **cursor,
    const uint8_t *end,
    uint8_t expected_tag,
    const uint8_t **value,
    size_t *length) {
  if (*cursor >= end || *(*cursor)++ != expected_tag ||
      !pdd_der_read_length(cursor, end, length)) {
    return 0;
  }
  *value = *cursor;
  *cursor += *length;
  return 1;
}

static int pdd_parse_pkcs1_public_key(
    const uint8_t *source,
    size_t source_size,
    const uint8_t **modulus,
    size_t *modulus_size,
    const uint8_t **exponent,
    size_t *exponent_size) {
  const uint8_t *cursor = source;
  const uint8_t *end = source + source_size;
  const uint8_t *sequence;
  size_t sequence_size;
  const uint8_t *sequence_end;
  if (!pdd_der_read_tlv(
          &cursor, end, 0x30, &sequence, &sequence_size) || cursor != end) {
    return 0;
  }
  cursor = sequence;
  sequence_end = sequence + sequence_size;
  if (!pdd_der_read_tlv(
          &cursor, sequence_end, 0x02, modulus, modulus_size) ||
      !pdd_der_read_tlv(
          &cursor, sequence_end, 0x02, exponent, exponent_size) ||
      cursor != sequence_end) {
    return 0;
  }
  while (*modulus_size > 1 && (*modulus)[0] == 0) {
    (*modulus)++;
    (*modulus_size)--;
  }
  while (*exponent_size > 1 && (*exponent)[0] == 0) {
    (*exponent)++;
    (*exponent_size)--;
  }
  return *modulus_size > 0 && *exponent_size > 0;
}

static size_t pdd_der_length_size(size_t length) {
  size_t bytes = 0;
  size_t value = length;
  if (length < 128) {
    return 1;
  }
  while (value > 0) {
    bytes++;
    value >>= 8;
  }
  return 1 + bytes;
}

static uint8_t *pdd_der_write_length(uint8_t *cursor, size_t length) {
  size_t bytes;
  size_t index;
  if (length < 128) {
    *cursor++ = (uint8_t)length;
    return cursor;
  }
  bytes = pdd_der_length_size(length) - 1;
  *cursor++ = 0x80 | (uint8_t)bytes;
  for (index = bytes; index > 0; --index) {
    *cursor++ = (uint8_t)(length >> ((index - 1) * 8));
  }
  return cursor;
}

static uint8_t *pdd_encode_pkcs1_public_key(
    const uint8_t *modulus,
    size_t modulus_size,
    const uint8_t *exponent,
    size_t exponent_size,
    size_t *output_size) {
  int modulus_pad = modulus_size > 0 && (modulus[0] & 0x80) != 0;
  int exponent_pad = exponent_size > 0 && (exponent[0] & 0x80) != 0;
  size_t modulus_value_size = modulus_size + (size_t)modulus_pad;
  size_t exponent_value_size = exponent_size + (size_t)exponent_pad;
  size_t content_size =
      1 + pdd_der_length_size(modulus_value_size) + modulus_value_size +
      1 + pdd_der_length_size(exponent_value_size) + exponent_value_size;
  size_t total_size = 1 + pdd_der_length_size(content_size) + content_size;
  uint8_t *output = (uint8_t *)malloc(total_size);
  uint8_t *cursor;
  if (output == NULL) {
    return NULL;
  }
  cursor = output;
  *cursor++ = 0x30;
  cursor = pdd_der_write_length(cursor, content_size);
  *cursor++ = 0x02;
  cursor = pdd_der_write_length(cursor, modulus_value_size);
  if (modulus_pad) {
    *cursor++ = 0;
  }
  memcpy(cursor, modulus, modulus_size);
  cursor += modulus_size;
  *cursor++ = 0x02;
  cursor = pdd_der_write_length(cursor, exponent_value_size);
  if (exponent_pad) {
    *cursor++ = 0;
  }
  memcpy(cursor, exponent, exponent_size);
  *output_size = total_size;
  return output;
}

static CFDictionaryRef pdd_apple_rsa_attributes(
    CFTypeRef key_class,
    const uint32_t *modulus_bits) {
  const void *keys[3];
  const void *values[3];
  CFNumberRef key_size = NULL;
  CFIndex count = 2;
  keys[0] = kSecAttrKeyType;
  values[0] = kSecAttrKeyTypeRSA;
  keys[1] = kSecAttrKeyClass;
  values[1] = key_class;
  if (modulus_bits != NULL) {
    key_size = CFNumberCreate(
        kCFAllocatorDefault, kCFNumberSInt32Type, modulus_bits);
    if (key_size == NULL) {
      return NULL;
    }
    keys[2] = kSecAttrKeySizeInBits;
    values[2] = key_size;
    count = 3;
  }
  CFDictionaryRef attributes = CFDictionaryCreate(
      kCFAllocatorDefault,
      keys,
      values,
      count,
      &kCFTypeDictionaryKeyCallBacks,
      &kCFTypeDictionaryValueCallBacks);
  if (key_size != NULL) {
    CFRelease(key_size);
  }
  return attributes;
}

#endif

LEAN_EXPORT lean_obj_res pdd_crypto_rsa_generate_private_key(
    uint32_t modulus_bits,
    lean_obj_arg world) {
  (void)world;
  if (modulus_bits < 2048 || modulus_bits % 8 != 0 ||
      modulus_bits > 16384) {
    return pdd_crypto_error("RSA modulus size is outside the supported range");
  }

#if defined(_WIN32)
  BCRYPT_ALG_HANDLE algorithm = NULL;
  BCRYPT_KEY_HANDLE key = NULL;
  DWORD output_size = 0;
  lean_object *output = NULL;
  NTSTATUS status = BCryptOpenAlgorithmProvider(
      &algorithm, BCRYPT_RSA_ALGORITHM, NULL, 0);
  if (pdd_nt_success(status)) {
    status = BCryptGenerateKeyPair(algorithm, &key, modulus_bits, 0);
  }
  if (pdd_nt_success(status)) {
    status = BCryptFinalizeKeyPair(key, 0);
  }
  if (pdd_nt_success(status)) {
    status = BCryptExportKey(
        key, NULL, BCRYPT_RSAFULLPRIVATE_BLOB, NULL, 0, &output_size, 0);
  }
  if (pdd_nt_success(status)) {
    output = pdd_crypto_bytes(output_size);
    status = BCryptExportKey(
        key,
        NULL,
        BCRYPT_RSAFULLPRIVATE_BLOB,
        lean_sarray_cptr(output),
        output_size,
        &output_size,
        0);
  }
  if (key != NULL) {
    BCryptDestroyKey(key);
  }
  if (algorithm != NULL) {
    BCryptCloseAlgorithmProvider(algorithm, 0);
  }
  if (!pdd_nt_success(status) || output == NULL) {
    if (output != NULL) {
      lean_dec(output);
    }
    return pdd_crypto_error("Windows CNG RSA key generation failed");
  }
  return lean_io_result_mk_ok(output);
#elif defined(__APPLE__)
  CFDictionaryRef attributes =
      pdd_apple_rsa_attributes(kSecAttrKeyClassPrivate, &modulus_bits);
  CFErrorRef error = NULL;
  SecKeyRef key;
  CFDataRef data;
  lean_object *output;
  if (attributes == NULL) {
    return pdd_crypto_error("Apple RSA attribute allocation failed");
  }
  key = SecKeyCreateRandomKey(attributes, &error);
  CFRelease(attributes);
  if (key == NULL) {
    if (error != NULL) {
      CFRelease(error);
    }
    return pdd_crypto_error("Apple Security RSA key generation failed");
  }
  data = SecKeyCopyExternalRepresentation(key, &error);
  CFRelease(key);
  if (data == NULL) {
    if (error != NULL) {
      CFRelease(error);
    }
    return pdd_crypto_error("Apple Security RSA key export failed");
  }
  output = pdd_crypto_bytes((size_t)CFDataGetLength(data));
  memcpy(
      lean_sarray_cptr(output),
      CFDataGetBytePtr(data),
      (size_t)CFDataGetLength(data));
  CFRelease(data);
  return lean_io_result_mk_ok(output);
#else
  EVP_PKEY_CTX *context = EVP_PKEY_CTX_new_id(EVP_PKEY_RSA, NULL);
  EVP_PKEY *key = NULL;
  int encoded_size;
  unsigned char *cursor;
  lean_object *output;
  if (context == NULL || EVP_PKEY_keygen_init(context) <= 0 ||
      EVP_PKEY_CTX_set_rsa_keygen_bits(context, (int)modulus_bits) <= 0 ||
      EVP_PKEY_keygen(context, &key) <= 0) {
    if (context != NULL) {
      EVP_PKEY_CTX_free(context);
    }
    if (key != NULL) {
      EVP_PKEY_free(key);
    }
    return pdd_crypto_error("OpenSSL RSA key generation failed");
  }
  EVP_PKEY_CTX_free(context);
  encoded_size = i2d_PrivateKey(key, NULL);
  if (encoded_size <= 0) {
    EVP_PKEY_free(key);
    return pdd_crypto_error("OpenSSL RSA key export failed");
  }
  output = pdd_crypto_bytes((size_t)encoded_size);
  cursor = lean_sarray_cptr(output);
  if (i2d_PrivateKey(key, &cursor) != encoded_size) {
    EVP_PKEY_free(key);
    return pdd_crypto_output_error(output, "OpenSSL RSA key export failed");
  }
  EVP_PKEY_free(key);
  return lean_io_result_mk_ok(output);
#endif
}

LEAN_EXPORT lean_obj_res pdd_crypto_rsa_public_components(
    b_lean_obj_arg private_key,
    lean_obj_arg world) {
  size_t private_size = lean_sarray_size(private_key);
  const uint8_t *private_data = lean_sarray_cptr(private_key);
  (void)world;

#if defined(_WIN32)
  const BCRYPT_RSAKEY_BLOB *header;
  size_t required;
  const uint8_t *exponent;
  const uint8_t *modulus;
  if (private_size < sizeof(BCRYPT_RSAKEY_BLOB)) {
    return pdd_crypto_error("Windows CNG RSA private key is truncated");
  }
  header = (const BCRYPT_RSAKEY_BLOB *)private_data;
  if (header->Magic != BCRYPT_RSAFULLPRIVATE_MAGIC) {
    return pdd_crypto_error("Windows CNG RSA private key has an invalid format");
  }
  required = sizeof(BCRYPT_RSAKEY_BLOB) +
      (size_t)header->cbPublicExp + (size_t)header->cbModulus +
      (size_t)header->cbPrime1 + (size_t)header->cbPrime2;
  if (required > private_size || header->cbPublicExp == 0 ||
      header->cbModulus == 0) {
    return pdd_crypto_error("Windows CNG RSA private key has invalid lengths");
  }
  exponent = private_data + sizeof(BCRYPT_RSAKEY_BLOB);
  modulus = exponent + header->cbPublicExp;
  return pdd_crypto_public_components_result(
      modulus, header->cbModulus, exponent, header->cbPublicExp);
#elif defined(__APPLE__)
  CFDataRef private_data_ref = CFDataCreate(
      kCFAllocatorDefault, private_data, (CFIndex)private_size);
  CFDictionaryRef attributes =
      pdd_apple_rsa_attributes(kSecAttrKeyClassPrivate, NULL);
  CFErrorRef error = NULL;
  SecKeyRef private_ref;
  SecKeyRef public_ref;
  CFDataRef public_data;
  const uint8_t *modulus;
  const uint8_t *exponent;
  size_t modulus_size;
  size_t exponent_size;
  lean_obj_res result;
  if (private_data_ref == NULL || attributes == NULL) {
    if (private_data_ref != NULL) CFRelease(private_data_ref);
    if (attributes != NULL) CFRelease(attributes);
    return pdd_crypto_error("Apple RSA key import allocation failed");
  }
  private_ref = SecKeyCreateWithData(private_data_ref, attributes, &error);
  CFRelease(private_data_ref);
  CFRelease(attributes);
  if (private_ref == NULL) {
    if (error != NULL) CFRelease(error);
    return pdd_crypto_error("Apple Security RSA private key import failed");
  }
  public_ref = SecKeyCopyPublicKey(private_ref);
  CFRelease(private_ref);
  if (public_ref == NULL) {
    return pdd_crypto_error("Apple Security RSA public key derivation failed");
  }
  public_data = SecKeyCopyExternalRepresentation(public_ref, &error);
  CFRelease(public_ref);
  if (public_data == NULL) {
    if (error != NULL) CFRelease(error);
    return pdd_crypto_error("Apple Security RSA public key export failed");
  }
  if (!pdd_parse_pkcs1_public_key(
          CFDataGetBytePtr(public_data),
          (size_t)CFDataGetLength(public_data),
          &modulus,
          &modulus_size,
          &exponent,
          &exponent_size)) {
    CFRelease(public_data);
    return pdd_crypto_error("Apple RSA public key has an unsupported format");
  }
  result = pdd_crypto_public_components_result(
      modulus, modulus_size, exponent, exponent_size);
  CFRelease(public_data);
  return result;
#else
  const unsigned char *cursor = private_data;
  EVP_PKEY *key = d2i_AutoPrivateKey(
      NULL, &cursor, (long)private_size);
  const RSA *rsa;
  const BIGNUM *modulus;
  const BIGNUM *exponent;
  uint8_t *modulus_bytes;
  uint8_t *exponent_bytes;
  size_t modulus_size;
  size_t exponent_size;
  lean_obj_res result;
  if (key == NULL || cursor != private_data + private_size) {
    if (key != NULL) EVP_PKEY_free(key);
    return pdd_crypto_error("OpenSSL RSA private key import failed");
  }
  rsa = EVP_PKEY_get0_RSA(key);
  if (rsa == NULL) {
    EVP_PKEY_free(key);
    return pdd_crypto_error("OpenSSL private key is not RSA");
  }
  RSA_get0_key(rsa, &modulus, &exponent, NULL);
  modulus_size = (size_t)BN_num_bytes(modulus);
  exponent_size = (size_t)BN_num_bytes(exponent);
  modulus_bytes = (uint8_t *)malloc(modulus_size);
  exponent_bytes = (uint8_t *)malloc(exponent_size);
  if (modulus_bytes == NULL || exponent_bytes == NULL ||
      BN_bn2bin(modulus, modulus_bytes) != (int)modulus_size ||
      BN_bn2bin(exponent, exponent_bytes) != (int)exponent_size) {
    free(modulus_bytes);
    free(exponent_bytes);
    EVP_PKEY_free(key);
    return pdd_crypto_error("OpenSSL RSA public key export failed");
  }
  result = pdd_crypto_public_components_result(
      modulus_bytes, modulus_size, exponent_bytes, exponent_size);
  free(modulus_bytes);
  free(exponent_bytes);
  EVP_PKEY_free(key);
  return result;
#endif
}

LEAN_EXPORT lean_obj_res pdd_crypto_rsa_sign_sha256(
    b_lean_obj_arg private_key,
    b_lean_obj_arg message,
    lean_obj_arg world) {
  size_t private_size = lean_sarray_size(private_key);
  size_t message_size = lean_sarray_size(message);
  const uint8_t *private_data = lean_sarray_cptr(private_key);
  const uint8_t *message_data = lean_sarray_cptr(message);
  (void)world;

#if defined(_WIN32)
  BCRYPT_ALG_HANDLE algorithm = NULL;
  BCRYPT_KEY_HANDLE key = NULL;
  BCRYPT_PKCS1_PADDING_INFO padding = { BCRYPT_SHA256_ALGORITHM };
  uint8_t digest[32];
  DWORD output_size = 0;
  lean_object *output = NULL;
  NTSTATUS status;
  if (private_size > ULONG_MAX || message_size > ULONG_MAX ||
      !pdd_windows_sha256(message_data, message_size, digest)) {
    return pdd_crypto_error("Windows CNG RS256 input is invalid");
  }
  status = BCryptOpenAlgorithmProvider(
      &algorithm, BCRYPT_RSA_ALGORITHM, NULL, 0);
  if (pdd_nt_success(status)) {
    status = BCryptImportKeyPair(
        algorithm,
        NULL,
        BCRYPT_RSAFULLPRIVATE_BLOB,
        &key,
        (PUCHAR)private_data,
        (ULONG)private_size,
        0);
  }
  if (pdd_nt_success(status)) {
    status = BCryptSignHash(
        key, &padding, digest, 32, NULL, 0, &output_size, BCRYPT_PAD_PKCS1);
  }
  if (pdd_nt_success(status)) {
    output = pdd_crypto_bytes(output_size);
    status = BCryptSignHash(
        key,
        &padding,
        digest,
        32,
        lean_sarray_cptr(output),
        output_size,
        &output_size,
        BCRYPT_PAD_PKCS1);
  }
  if (key != NULL) BCryptDestroyKey(key);
  if (algorithm != NULL) BCryptCloseAlgorithmProvider(algorithm, 0);
  if (!pdd_nt_success(status) || output == NULL) {
    if (output != NULL) lean_dec(output);
    return pdd_crypto_error("Windows CNG RS256 signing failed");
  }
  return lean_io_result_mk_ok(output);
#elif defined(__APPLE__)
  CFDataRef private_data_ref = CFDataCreate(
      kCFAllocatorDefault, private_data, (CFIndex)private_size);
  CFDataRef message_data_ref = CFDataCreate(
      kCFAllocatorDefault, message_data, (CFIndex)message_size);
  CFDictionaryRef attributes =
      pdd_apple_rsa_attributes(kSecAttrKeyClassPrivate, NULL);
  CFErrorRef error = NULL;
  SecKeyRef key;
  CFDataRef signature;
  lean_object *output;
  if (private_data_ref == NULL || message_data_ref == NULL ||
      attributes == NULL) {
    if (private_data_ref != NULL) CFRelease(private_data_ref);
    if (message_data_ref != NULL) CFRelease(message_data_ref);
    if (attributes != NULL) CFRelease(attributes);
    return pdd_crypto_error("Apple RS256 allocation failed");
  }
  key = SecKeyCreateWithData(private_data_ref, attributes, &error);
  CFRelease(private_data_ref);
  CFRelease(attributes);
  if (key == NULL) {
    CFRelease(message_data_ref);
    if (error != NULL) CFRelease(error);
    return pdd_crypto_error("Apple Security RSA private key import failed");
  }
  signature = SecKeyCreateSignature(
      key,
      kSecKeyAlgorithmRSASignatureMessagePKCS1v15SHA256,
      message_data_ref,
      &error);
  CFRelease(message_data_ref);
  CFRelease(key);
  if (signature == NULL) {
    if (error != NULL) CFRelease(error);
    return pdd_crypto_error("Apple Security RS256 signing failed");
  }
  output = pdd_crypto_bytes((size_t)CFDataGetLength(signature));
  memcpy(
      lean_sarray_cptr(output),
      CFDataGetBytePtr(signature),
      (size_t)CFDataGetLength(signature));
  CFRelease(signature);
  return lean_io_result_mk_ok(output);
#else
  const unsigned char *cursor = private_data;
  EVP_PKEY *key = d2i_AutoPrivateKey(NULL, &cursor, (long)private_size);
  EVP_MD_CTX *context = NULL;
  size_t output_size = 0;
  lean_object *output = NULL;
  int ok = key != NULL && cursor == private_data + private_size;
  if (ok) context = EVP_MD_CTX_new();
  if (ok) ok = context != NULL;
  if (ok) ok = EVP_DigestSignInit(context, NULL, EVP_sha256(), NULL, key) > 0;
  if (ok) ok = EVP_DigestSignUpdate(context, message_data, message_size) > 0;
  if (ok) ok = EVP_DigestSignFinal(context, NULL, &output_size) > 0;
  if (ok) {
    output = pdd_crypto_bytes(output_size);
    ok = EVP_DigestSignFinal(
        context, lean_sarray_cptr(output), &output_size) > 0;
  }
  if (context != NULL) EVP_MD_CTX_free(context);
  if (key != NULL) EVP_PKEY_free(key);
  if (!ok || output == NULL) {
    if (output != NULL) lean_dec(output);
    return pdd_crypto_error("OpenSSL RS256 signing failed");
  }
  return lean_io_result_mk_ok(output);
#endif
}

LEAN_EXPORT lean_obj_res pdd_crypto_rsa_verify_sha256(
    b_lean_obj_arg modulus,
    b_lean_obj_arg exponent,
    b_lean_obj_arg message,
    b_lean_obj_arg signature,
    lean_obj_arg world) {
  size_t modulus_size = lean_sarray_size(modulus);
  size_t exponent_size = lean_sarray_size(exponent);
  size_t message_size = lean_sarray_size(message);
  size_t signature_size = lean_sarray_size(signature);
  const uint8_t *modulus_data = lean_sarray_cptr(modulus);
  const uint8_t *exponent_data = lean_sarray_cptr(exponent);
  const uint8_t *message_data = lean_sarray_cptr(message);
  const uint8_t *signature_data = lean_sarray_cptr(signature);
  int valid = 0;
  (void)world;
  if (modulus_size < 256 || exponent_size == 0 ||
      signature_size != modulus_size) {
    return lean_io_result_mk_ok(lean_box(0));
  }

#if defined(_WIN32)
  BCRYPT_ALG_HANDLE algorithm = NULL;
  BCRYPT_KEY_HANDLE key = NULL;
  BCRYPT_PKCS1_PADDING_INFO padding = { BCRYPT_SHA256_ALGORITHM };
  BCRYPT_RSAKEY_BLOB *blob;
  size_t blob_size;
  uint8_t digest[32];
  NTSTATUS status;
  if (modulus_size > ULONG_MAX || exponent_size > ULONG_MAX ||
      message_size > ULONG_MAX || signature_size > ULONG_MAX ||
      exponent_size > SIZE_MAX - sizeof(BCRYPT_RSAKEY_BLOB) - modulus_size ||
      !pdd_windows_sha256(message_data, message_size, digest)) {
    return pdd_crypto_error("Windows CNG RS256 input is too large");
  }
  blob_size = sizeof(BCRYPT_RSAKEY_BLOB) + exponent_size + modulus_size;
  blob = (BCRYPT_RSAKEY_BLOB *)malloc(blob_size);
  if (blob == NULL) {
    return pdd_crypto_error("Windows CNG RSA public key allocation failed");
  }
  memset(blob, 0, sizeof(*blob));
  blob->Magic = BCRYPT_RSAPUBLIC_MAGIC;
  blob->BitLength = (ULONG)(modulus_size * 8);
  blob->cbPublicExp = (ULONG)exponent_size;
  blob->cbModulus = (ULONG)modulus_size;
  memcpy((uint8_t *)(blob + 1), exponent_data, exponent_size);
  memcpy((uint8_t *)(blob + 1) + exponent_size, modulus_data, modulus_size);
  status = BCryptOpenAlgorithmProvider(
      &algorithm, BCRYPT_RSA_ALGORITHM, NULL, 0);
  if (pdd_nt_success(status)) {
    status = BCryptImportKeyPair(
        algorithm,
        NULL,
        BCRYPT_RSAPUBLIC_BLOB,
        &key,
        (PUCHAR)blob,
        (ULONG)blob_size,
        0);
  }
  free(blob);
  if (pdd_nt_success(status)) {
    status = BCryptVerifySignature(
        key,
        &padding,
        digest,
        32,
        (PUCHAR)signature_data,
        (ULONG)signature_size,
        BCRYPT_PAD_PKCS1);
    valid = pdd_nt_success(status);
  }
  if (key != NULL) BCryptDestroyKey(key);
  if (algorithm != NULL) BCryptCloseAlgorithmProvider(algorithm, 0);
#elif defined(__APPLE__)
  size_t encoded_size = 0;
  uint8_t *encoded = pdd_encode_pkcs1_public_key(
      modulus_data,
      modulus_size,
      exponent_data,
      exponent_size,
      &encoded_size);
  CFDataRef key_data;
  CFDataRef message_data_ref;
  CFDataRef signature_data_ref;
  CFDictionaryRef attributes;
  CFErrorRef error = NULL;
  SecKeyRef key;
  if (encoded == NULL) {
    return pdd_crypto_error("Apple RSA public key encoding failed");
  }
  key_data = CFDataCreate(
      kCFAllocatorDefault, encoded, (CFIndex)encoded_size);
  free(encoded);
  message_data_ref = CFDataCreate(
      kCFAllocatorDefault, message_data, (CFIndex)message_size);
  signature_data_ref = CFDataCreate(
      kCFAllocatorDefault, signature_data, (CFIndex)signature_size);
  attributes = pdd_apple_rsa_attributes(kSecAttrKeyClassPublic, NULL);
  if (key_data == NULL || message_data_ref == NULL ||
      signature_data_ref == NULL || attributes == NULL) {
    if (key_data != NULL) CFRelease(key_data);
    if (message_data_ref != NULL) CFRelease(message_data_ref);
    if (signature_data_ref != NULL) CFRelease(signature_data_ref);
    if (attributes != NULL) CFRelease(attributes);
    return pdd_crypto_error("Apple RS256 allocation failed");
  }
  key = SecKeyCreateWithData(key_data, attributes, &error);
  CFRelease(key_data);
  CFRelease(attributes);
  if (key != NULL) {
    valid = SecKeyVerifySignature(
        key,
        kSecKeyAlgorithmRSASignatureMessagePKCS1v15SHA256,
        message_data_ref,
        signature_data_ref,
        &error);
    CFRelease(key);
  }
  CFRelease(message_data_ref);
  CFRelease(signature_data_ref);
  if (error != NULL) CFRelease(error);
#else
  RSA *rsa = RSA_new();
  BIGNUM *modulus_bn = BN_bin2bn(modulus_data, (int)modulus_size, NULL);
  BIGNUM *exponent_bn = BN_bin2bn(exponent_data, (int)exponent_size, NULL);
  EVP_PKEY *key = NULL;
  EVP_MD_CTX *context = NULL;
  int ok = rsa != NULL && modulus_bn != NULL && exponent_bn != NULL;
  if (ok) {
    ok = RSA_set0_key(rsa, modulus_bn, exponent_bn, NULL) == 1;
    if (ok) {
      modulus_bn = NULL;
      exponent_bn = NULL;
    }
  }
  if (ok) {
    key = EVP_PKEY_new();
    ok = key != NULL && EVP_PKEY_assign_RSA(key, rsa) == 1;
    if (ok) rsa = NULL;
  }
  if (ok) context = EVP_MD_CTX_new();
  if (ok) ok = context != NULL;
  if (ok) ok = EVP_DigestVerifyInit(context, NULL, EVP_sha256(), NULL, key) > 0;
  if (ok) ok = EVP_DigestVerifyUpdate(context, message_data, message_size) > 0;
  if (ok) {
    valid = EVP_DigestVerifyFinal(
        context, signature_data, signature_size) == 1;
  }
  if (context != NULL) EVP_MD_CTX_free(context);
  if (key != NULL) EVP_PKEY_free(key);
  if (rsa != NULL) RSA_free(rsa);
  if (modulus_bn != NULL) BN_free(modulus_bn);
  if (exponent_bn != NULL) BN_free(exponent_bn);
#endif

  return lean_io_result_mk_ok(lean_box(valid ? 1 : 0));
}
