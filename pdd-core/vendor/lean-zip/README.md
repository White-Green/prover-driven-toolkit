# ZIP implementation

The update archiver uses the pure Lean DEFLATE, inflate, and CRC-32 implementations from [lean-zip at 2564aae](https://github.com/kim-em/lean-zip/tree/2564aae9241fb94cff2a89638c241aadf0a61110) and the bit reader and binary primitives from [lean-zip-common at 89204d6](https://github.com/kim-em/lean-zip-common/tree/89204d61227069f5c5d19dc69418ab57f96fe61c). The corresponding Apache 2.0 licenses are included here.

This subset builds with the project's Lean 4.31 toolchain and does not require the upstream packages' native zlib build. `Zip/Archive.lean` adapts the upstream ZIP and ZIP64 header reader and writer to read an immutable byte buffer, write the supplied archive members in order, and use the Lean codecs. PDD accepts regular files and validates archive paths and inventory separately.

The writer bounds the encoder's LZ77 token buffer by encoding large members in 256 KiB blocks. The reader and writer compute CRC-32 by folding the upstream table step over packed bytes.
