# 仕様と実装を更新する

[開発ガイド](README.md) / 仕様変更

| 変更する内容 | 人が決めること | 実装・証明で確かめること |
|---|---|---|
| パス、応答、認証条件など | OpenAPI と必要な共通述語 | 操作の実装と実際の HTTP 応答が条件を満たす |
| 表層状態の項目、型、引き継ぐ意味 | [新しい状態版と移行関係](history.md) | 更新処理で旧状態から新状態への関係が成り立つ |
| SQLite のテーブル構成など、保存方法だけ | 現行の状態版を維持 | 移行の前後で観測できる表層状態が等しい |
| 実装の最適化のみ | 同じ仕様のコミットを採用できる | 全体検査を通す。履歴管理中なら旧実装も保存する |

## HTTP の仕様を変更する

例として、`GET /health` の成功応答を本文なしの 204 から本文なしの 200 に変更します。
以下は [HTTP 雛形から作成したアプリ](getting-started.md) のルートで実行します。再度の `init` は不要です。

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
lake test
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

## 永続化を使うアプリの更新順

1. 人が `main` から分岐します。表層状態が変わる場合は [状態版の追加](history.md) を先に行います。
2. OpenAPI と仕様を更新し、`lake run pdd.generate` で再生成します。状態履歴がある場合は `lake exe pdd_core/PddHistoryTool spec check --base <マージ先のコミット>` を実行します。続けて `lake run pdd.check --no-llm` を実行し、仕様と生成物を一緒にレビューします。
3. 仕様 PR を必要なだけマージし、採用する仕様と稼働版に対応する Git コミットを固定します。
4. リリース履歴がある場合は [リリース準備と移行](releases.md) に従います。実装と証明の編集先は `prepare` が作る版付きディレクトリです。
5. アプリ固有のテストには新規 DB、旧版のデータ、更新中の中断・再開を含めます。実際の動作確認例は [SQLite の再起動試験](sqlite-quickstart.md) と [TODO の移行テスト](https://github.com/White-Green/pdd-todo-sample/blob/main/tests/README.md) にあります。

自動検査は [GitHub Actions の設定](ci.md) で導入できます。
