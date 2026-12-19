# SQLite で保存と再起動を試す

[開発ガイド](README.md) / SQLite 動作確認

[TODO サンプル](https://github.com/White-Green/pdd-todo-sample) を使い、HTTP で作った TODO をサーバー再起動後に読み出します。
新しい一時 DB を使うので、既存の DB の移行は不要です。以下は PowerShell 7 で、端末を2つ使う手順です。

## 1. 作業場所とツールを用意する

Git と elan を用意し、両リポジトリを読めるアカウントで親ディレクトリから clone します。
取得済みの場合は既存のディレクトリで進めてください。2つのディレクトリを同じ階層に置きます。

```powershell
git clone https://github.com/White-Green/prover-driven-toolkit.git pdd
git clone https://github.com/White-Green/pdd-todo-sample.git todo-sample
Set-Location todo-sample
lake --version
```

- [lean-toolchain](../lean-toolchain) で指定された Lean と Lake を使います。初回は依存取得のためネットワークが必要です。
- 64 ビット環境で SQLite の C ソースをビルドするための `cc` が必要です。SQLite のサーバーやコマンドは不要です。
- Windows x64 では MSYS2 の `ucrt64/bin` または `mingw64/bin` を `usr/bin` より先に PATH に入れます。Linux では C のビルド環境と OpenSSL 開発用ファイル（Ubuntu なら `build-essential` と `libssl-dev`）、macOS では Xcode Command Line Tools を用意します。[暗号処理のビルド設定](../pdd-crypto/lakefile.lean) も確認してください。

サンプルは生成物と依存ファイルを含みます。初回の動作確認ではそのままビルドします。

## 2. 端末 A で起動する

```powershell
lake build PddTodoHttp
$env:PDD_TODO_DB = Join-Path $PWD ('.lake/demo-' + [guid]::NewGuid().ToString('N') + '.sqlite3')
$env:PDD_TODO_DB
./.lake/build/bin/PddTodoHttp 8080
```

初回起動で指定先に新形式の DB が作られます。`http://127.0.0.1:8080` の待ち受けが始まるまで待ちます。
Windows では実行ファイル名の末尾に `.exe` を付けても構いません。`.lake/` は動作確認用です。消すとデータも失われるため、継続して使う DB は書き込み可能な専用ディレクトリに置きます。

## 3. 端末 B でユーザー登録、ログイン、TODO 作成を行う

ローカル検証専用のユーザーを作ります。サンプルはセッションを `Secure` Cookie で返します。
この例ではループバックの平文 HTTP で確認するため、ログイン応答から取得した Cookie を同じサーバーにだけ明示的に渡します。Cookie の値をログや Git に残さないでください。

```powershell
$password = [guid]::NewGuid().ToString('N')
$base = 'http://127.0.0.1:8080'
$json = 'application/json'
$user = Invoke-RestMethod "$base/register" -Method Post -ContentType $json `
  -Body (@{userName='owner'; password=$password} | ConvertTo-Json)
$login = Invoke-RestMethod "$base/login" -Method Post -ContentType $json `
  -Body (@{userId=$user.principal; password=$password} | ConvertTo-Json) `
  -ResponseHeadersVariable loginHeaders
$cookie = ($loginHeaders['Set-Cookie'] | Select-Object -First 1).Split(';')[0]
$headers = @{ Cookie = $cookie }
$created = Invoke-RestMethod "$base/todos" -Method Post -ContentType $json `
  -Headers $headers -Body (@{title='first'} | ConvertTo-Json)
$id = $created.todo.id
$created.todo | Select-Object id, title
```

タイトルが `first` の TODO が表示されます。ID は応答から取得します。端末 B は開いたままにします。

## 4. 端末 A で再起動し、端末 B で読み直す

端末 A で Ctrl+C を押し、**同じ端末で起動コマンドだけ**を再実行します。`PDD_TODO_DB` を別の値にすると別の DB が作られます。

```powershell
./.lake/build/bin/PddTodoHttp 8080
```

端末 B で次を実行し、作成時と同じ ID とタイトルが返ることを確認します。

```powershell
$saved = Invoke-RestMethod "$base/todos/$id" -Headers $headers
$saved.todo | Select-Object id, title
if ($saved.todo.id -ne $id -or $saved.todo.title -ne 'first') {
  throw '保存した TODO と一致しません'
}
```

- 認証エラーになった場合は、同じ `$user.principal` と `$password` でログインし直して `$headers` を更新します。
- 見つからない場合は、接続先のポートと端末 A の `$env:PDD_TODO_DB` を確認します。
- 終了するときは端末 A で Ctrl+C を押します。別の DB を試す場合は手順 2 からやり直します。

## 5. 証明と移行試験を実行する

`todo-sample` で実行します。手動で確認したのは再起動を1回挟むケースです。全体検査と、別の一時 DB を使う移行・中断・再開の試験も用意されています。

```powershell
lake run pdd.check
lake test
```

[テスト内容](https://github.com/White-Green/pdd-todo-sample/blob/main/tests/README.md) と [状態仕様・リリース設定](https://github.com/White-Green/pdd-todo-sample/blob/main/state/README.md) はサンプル側にあります。自分のアプリへ進む場合は [SQLite の実装ガイド](persistence.md) を参照してください。
