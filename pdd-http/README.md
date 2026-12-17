# pdd-http

## HTTP サーバーを新しく作る

Lean の通常の Lake プロジェクトから `pdd_http` を利用できます。
[雛形](templates/http) は、状態を持たない `GET /health` が HTTP 204 を返す例です。
TODO の履歴、DB、認証設定は不要です。Lean のバージョンを
[`lean-toolchain`](lean-toolchain) に合わせてください。初回の依存取得には Git とネットワークを使います。

### 手動で設定する

以下は `pdd` と `my-server` を同じ親ディレクトリに置く例です。
新しいディレクトリに `lean-toolchain` をコピーし、`lakefile.lean` に次の依存を追加します。
相対パスの起点はアプリの `lakefile.lean` です。

```lean
require pdd_http from "../pdd/pdd-http"
```

これで `PddHttpProfile` と `PddCore` のモジュールをインポートできます。
OpenAPI 生成と証明検査を使うには、アプリ側に何を生成・検査するかの設定も必要です。
既存のプロジェクトなら [Lake の設定例](templates/http/lakefile.lean) の
`lean_lib`、2つの `lean_exe`、スクリプトを取り込み、`App` と `api` を追加してください。
既存の同名モジュールや実行ファイルがある場合は、名前と参照先を合わせます。

空のプロジェクトで設定例をそのまま試すには、`pdd` の親で次を実行します。

```powershell
$http = (Resolve-Path ./pdd/pdd-http).Path
$app = New-Item -ItemType Directory -Path ./my-server -ErrorAction Stop
Copy-Item -LiteralPath "$http/lean-toolchain" -Destination $app.FullName
Copy-Item -Path "$http/templates/http/*" -Destination $app.FullName -Recurse -Force
Set-Location $app.FullName
```

### init で雛形を配置する場合

上のコピー手順の代わりに、`pdd/pdd-http` で次を実行できます。
新規または空のディレクトリだけを受け付け、出力先に合わせて依存パスを調整します。
Windows で別のドライブに作成した場合は、依存先を絶対パスで記録します。

```powershell
lake run init ../../my-server
Set-Location ../../my-server
```

### 生成・検査・起動

どちらの方法でも、以後の作業場所は `my-server` です。

```powershell
lake update
lake run pdd.generate
lake run pdd.check
lake test
lake exe AppHttp 8080
```

別のターミナルで `curl.exe -i http://127.0.0.1:8080/health` を実行し、
ステータスが 204 で、本文が空であることを確認します。サーバーはループバックで待ち受けます。

### 変更するときに読むファイル

| ファイル | 内容 |
|---|---|
| [api/openapi.yaml](templates/http/api/openapi.yaml) | 経路、応答、`x-pdd.leanStatement` による操作の仕様 |
| [App/Spec.lean](templates/http/App/Spec.lean)・[App/Contract.lean](templates/http/App/Contract.lean) | エフェクト、応答変換、実装と HTTP エンコードに求める条件 |
| [App/Tooling/Main.lean](templates/http/App/Tooling/Main.lean) | 生成対象、ファイルの役割、検査ルート、監査する宣言 |
| [App/Impl.lean](templates/http/App/Impl.lean)・[App/Proof.lean](templates/http/App/Proof.lean) | 操作の実装と仕様を満たす証明 |
| [App/Service.lean](templates/http/App/Service.lean) | エラー時の応答と、証明した実装をサーバーに接続する処理 |
| [tests/Http.lean](templates/http/tests/Http.lean) | `lake test` でサーバーを起動し、`GET /health` の成功を確認する試験 |

雛形は状態に `Unit`、正常時の出力に `Std.Http.Status` を使い、外部効果を持ちません。
JSON 本文、認証、永続化を使うアプリでは、それぞれの型、変換、実行方法と証明対象を
設定してください。利用できる OpenAPI の範囲は [プロファイルの説明](PddHttpProfile/README.md) にあります。

## HTTP の仕様を変更する

例として、`GET /health` の成功応答を本文なしの 204 から本文なしの 200 に変更します。
以下は作成済みのアプリのルートで実行します。再度の `init` は不要です。

### 1. 人が仕様を編集し、仕様だけを検査する

`api/openapi.yaml` で、同じ操作の次の2か所を更新します。
`responses` は許可する HTTP 応答を、`x-pdd.leanStatement.statement` は
操作が成功したときに実装が満たす条件を定めます。400 と 500 の定義は残します。

```diff
           name: App.HealthSpec
-          statement: 'out = Std.Http.Status.noContent'
+          statement: 'out = Std.Http.Status.ok'
       responses:
-        '204':
+        '200':
           description: Ready
```

```powershell
lake run pdd.generate
lake run pdd.check --no-llm
```

`App/Generated/` は生成器が管理します。生成した `Contracts.lean` の
`App.HealthSpec` と `HttpServer.lean` の許可ステータスに意図した変更が現れるかを確認します。
仕様と実装の PR を分ける場合は、ここで仕様と生成物を一緒にレビューできます。
この検査は仕様側のコンパイルとソースの規則を確認します。既存の実装が新仕様を満たすか、
既存のクライアントが新しい応答を扱えるかは、別途確認が必要です。

### 2. 実装と証明を新仕様に合わせる

この例では次の2行をそれぞれのファイルで変更します。
LLM に作業を依頼するときは、承認済みの仕様と生成物を固定し、実装と証明を更新対象にします。

```diff
--- App/Impl.lean
-  | .health => .pure (.ok { response := .noContent })
+  | .health => .pure (.ok { response := .ok })
--- App/Proof.lean
-  | health => exact ⟨.noContent, _, rfl, rfl, rfl, rfl⟩
+  | health => exact ⟨.ok, _, rfl, rfl, rfl, rfl⟩
```

### 3. 全体を検査し、HTTP で確認する

```powershell
lake run pdd.check
lake exe AppHttp 8080
```

全体検査では実装と証明をビルドし、登録した宣言の依存公理も監査します。
雛形の `pdd.check` は最初に生成物の一致を確認します。生成物が古いというエラーが出たら
`lake run pdd.generate` で再生成し、差分を確認してから再検査してください。
CI では先に再生成せずに `pdd.check` を実行すると、生成し忘れを検出できます。

起動中の旧サーバーがあれば停止してから新版を起動し、別のターミナルで
`curl.exe -i http://127.0.0.1:8080/health` を実行します。この例の期待値は 200 と空の本文です。
`lake exe AppHttp` だけでは全体検査は実行されません。

### 変更内容ごとの注意点

- パスだけを変える場合は、同じ操作の `operationId` を維持すると、生成される入力のコンストラクタ名も維持できます。新旧のパスを実際に呼び出して確認します。
- 操作を追加する場合は、一意な `operationId`、操作の定理、成功・失敗時の応答を書きます。再生成後は `App/Impl.lean` と `App/Proof.lean` の分岐を追加し、`App/Service.lean` の失敗時の証明も確認します。
- この雛形で初めて JSON の応答本文を返す場合は、`App/Spec.lean` のエンコード処理と `App/Tooling/Main.lean` の出力型・生成設定も変更します。本文の内容に要求があれば `App/Contract.lean` で何を検査するかも確認します。

### 状態履歴を導入している場合

この雛形では状態履歴とリリース管理を無効にしています。上の例では以下の手順は不要です。
履歴を管理するアプリで表層状態を変更する場合は、仕様 PR に次の手順を加えます。

1. `lake exe pdd_core/PddHistoryTool spec next` で直前の状態版を親とする下書きを作ります。
2. 新しい `State.lean` に状態型を、`FromParent.lean` に親からの移行関係 `migrate` を記述します。
3. `lake exe pdd_core/PddHistoryTool spec seal` で確定してから、上記の再生成と仕様検査を行います。
4. CI で `lake exe pdd_core/PddHistoryTool spec check --base <マージ先のコミット>` を実行し、履歴の連続性を検査します。

表層状態が変わらず保存形式だけが変わる場合には、同じ状態版を使い、移行前後で値が保存されることを証明します。
リリース管理も導入している場合、旧実装を保存するのは承認済みの仕様を配布に取り込む段階です。
その場合の実装・証明の編集先は `release prepare` で作成した版付きのディレクトリです。

## GitHub Actions で仕様と実装を別々に検査する

[開発フローと導入手順](ci/README.md) に、`main` での仕様レビュー、承認済みの版を指定した実装依頼、
`release` での証明検査と配布の流れをまとめています。
検査はアプリの workflow から固定した toolkit の CLI を直接呼びます。

```yaml
- working-directory: pdd/pdd-core
  run: lake exe PddCi ../../app github --editable App/Impl.lean App/Proof.lean
```

[検査用](ci/examples/pdd-verify.yml) と [実装依頼用](ci/examples/pdd-request.yml) の workflow は任意で導入できます。
状態履歴を使う場合は [履歴用の検査手順](ci/README.md#履歴を使うアプリ) も確認してください。

## Routing and validation

`PddHttpProfile` generates Lean request and response types, routing,
validation and HTTP handlers from the supported OpenAPI profile.

Routes with a fixed segment take precedence over templates that contain
them, independently of declaration order. For example, `/todos/recent`
precedes `/todos/{id}`. Two indistinguishable templates, or overlapping
templates where neither is more specific, produce a generation error
identifying both paths.

For JSON object schemas use `additionalProperties: false` to reject unknown
keys and `minProperties: 1` to reject an empty object. These are independent
decisions. When a PATCH has only optional fields, both constraints are
needed to require at least one recognized field. The TODO sample uses
this combination. Run `lake test` here for decoder and routing regressions.
