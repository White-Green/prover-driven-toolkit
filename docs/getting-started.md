# HTTP サーバーを新しく作る

[開発ガイド](README.md) / 新規作成

このページでは新しい Lake プロジェクトを起動し、`GET /health` に 204 が返るところまで進めます。
DB に書き込むところから試す場合は [SQLite で保存と再起動を試す](sqlite-quickstart.md) に進めます。

Lean の通常の Lake プロジェクトから `pdd_http` を利用できます。
[雛形](../pdd-http/templates/http) は、状態を持たない `GET /health` が HTTP 204 を返す例です。
TODO の履歴、DB、認証設定は不要です。Lean のバージョンを
[`lean-toolchain`](../pdd-http/lean-toolchain) に合わせてください。初回の依存取得には Git とネットワークを使います。

## 準備

Git、elan、Lean 4.31.0 と Lake を使います。コマンド例は PowerShell 7 です。
作業用の親ディレクトリで次を実行します。すでに `pdd` がある場合は clone を省略できます。

```powershell
git clone https://github.com/White-Green/pdd-toolkit.git pdd
Set-Location pdd/pdd-http
lake --version
Set-Location ../..
```

以降は、手動設定と `init` のどちらかを選びます。リリース履歴を使う計画がある場合は、
後で [永続化用の依存設定](persistence.md) に切り替えます。

## 手動で設定する

以下は `pdd` と `my-server` を同じ親ディレクトリに置く例です。
新しいディレクトリに `lean-toolchain` をコピーし、`lakefile.lean` に次の依存を追加します。
相対パスの起点はアプリの `lakefile.lean` です。

```lean
require pdd_http from "../pdd/pdd-http"
```

これで `PddHttpProfile` と `PddCore` のモジュールをインポートできます。
OpenAPI 生成と証明検査を使うには、アプリ側に何を生成・検査するかの設定も必要です。
既存のプロジェクトなら [Lake の設定例](../pdd-http/templates/http/lakefile.lean) の
`lean_lib`、2つの `lean_exe`、スクリプトを取り込み、`App`、`api`、`tests` を追加してください。
既存の同名モジュールや実行ファイルがある場合は、名前と参照先を合わせます。

空のプロジェクトで設定例をそのまま試すには、`pdd` の親で次を実行します。

```powershell
$http = (Resolve-Path ./pdd/pdd-http).Path
$app = New-Item -ItemType Directory -Path ./my-server -ErrorAction Stop
Copy-Item -LiteralPath "$http/lean-toolchain" -Destination $app.FullName
Copy-Item -Path "$http/templates/http/*" -Destination $app.FullName -Recurse -Force
Set-Location $app.FullName
```

## init で雛形を配置する場合

上のコピー手順の代わりに、親ディレクトリから次を実行できます。
新規または空のディレクトリだけを受け付け、出力先に合わせて依存パスを調整します。
Windows で別のドライブに作成した場合は、依存先を絶対パスで記録します。

```powershell
Set-Location pdd/pdd-http
lake run init ../../my-server
Set-Location ../../my-server
```

## 生成・検査・起動

どちらの方法でも、以後の作業場所は `my-server` です。

```powershell
lake update
lake run pdd.generate
lake run pdd.check
lake test
lake exe AppHttp 8080
```

別のターミナルで `curl.exe -i http://127.0.0.1:8080/health` を実行し、
ステータスが 204 で、本文が空であることを確認します。サーバーはループバックで待ち受けます。確認後は Ctrl+C で停止します。

新規プロジェクトでまだ Git を初期化していない場合は、アプリのルートで次を実行します。
`App/Generated/` と `lake-manifest.json` は検査の入力です。生成したものも含めて登録します。

```powershell
git init -b main
git add .gitignore lean-toolchain lakefile.lean lake-manifest.json App api tests
git diff --cached --stat
git commit -m "Create verified HTTP service"
```

## 変更するときに読むファイル

| ファイル | 内容 |
|---|---|
| [api/openapi.yaml](../pdd-http/templates/http/api/openapi.yaml) | 経路、応答、`x-pdd.leanStatement` による操作の仕様 |
| [App/Spec.lean](../pdd-http/templates/http/App/Spec.lean)・[App/Contract.lean](../pdd-http/templates/http/App/Contract.lean) | エフェクト、応答変換、実装と HTTP エンコードに求める条件 |
| [App/Tooling/Main.lean](../pdd-http/templates/http/App/Tooling/Main.lean) | 生成対象、ファイルの役割、検査ルート、監査する宣言 |
| [App/Impl.lean](../pdd-http/templates/http/App/Impl.lean)・[App/Proof.lean](../pdd-http/templates/http/App/Proof.lean) | 操作の実装と仕様を満たす証明 |
| [App/Service.lean](../pdd-http/templates/http/App/Service.lean) | エラー時の応答と、証明した実装をサーバーに接続する処理 |
| [tests/Http.lean](../pdd-http/templates/http/tests/Http.lean) | `lake test` でサーバーを起動し、`GET /health` の成功を確認する試験 |

雛形は状態に `Unit`、正常時の出力に `Std.Http.Status` を使い、外部効果を持ちません。
JSON 本文、認証、永続化を使うアプリでは、それぞれの型、変換、実行方法と証明対象を
設定してください。利用できる OpenAPI の範囲は [プロファイルの説明](../pdd-http/PddHttpProfile/README.md) にあります。

次は [HTTP の仕様を変更する](changes.md) か、[アプリに永続化を組み込む](persistence.md) に進みます。
