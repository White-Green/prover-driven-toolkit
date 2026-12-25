# OpenAPI を直接読み込む HTTP プロジェクト

[開発ガイド](README.md) / HTTP 仕様

`GET /health` に対して `204 No Content` を返す例です。仕様の作業中は `lake run pdd.check --no-llm` で検査できます。実装と証明を用意した後は `lake run pdd.check` で実行入口まで検査します。

## ファイルと担当

| 場所 | 内容 |
| --- | --- |
| `api/openapi.yaml` | HTTP の入出力と各操作の `x-pdd.leanStatement` |
| `Config/PddConfig.lean` | ディレクトリ、OpenAPI の場所、利用可能なストアと互換性の方針 |
| `Spec/Spec.lean` | 定理の選択、追加の主張、複数の操作に共通する条件 |
| `State/State.lean` と `State/FromParent.lean` | 表層状態と直前の状態仕様からの移行関係。初版に `FromParent` は不要 |
| `State/archive/` と `State/Current.lean` | CLI が確定した履歴と現在の型への別名 |
| `LLMGenerated/Impl.lean` と `LLMGenerated/Proof.lean` | 実装と証明。各ファイルを同名のディレクトリ以下に分割可能 |
| `LLMGenerated/Migration.lean` | 移行プログラム。証明は `Proof/` に置ける |
| `Entrypoint/` | レビュー済みの HTTP 起動と移行の入口 |
| `PddTool.lean` | 検査対象を登録する Lake 実行ファイルの入口 |

## Lake に入力を登録する

以下ではアプリと同じ親ディレクトリに toolkit の checkout を `pdd/` として置き、同じ `lean-toolchain` を使います。

```lean
import Lake
open Lake DSL

package bookshelf
require pdd_toolkit from "../pdd"

input_file openapi where
  path := "api/openapi.yaml"

lean_lib Bookshelf where
  globs := #[.submodules `Config, .submodules `Spec, .submodules `LLMGenerated, .submodules `State]
  needs := #[openapi]

lean_exe PddProjectTool where
  root := `PddTool
  supportInterpreter := true

@[default_target]
lean_exe HttpApp where
  root := `Entrypoint.Http
```

`input_file` と `needs` が YAML だけを変更した場合の再ビルドを担います。Lean のコマンドは仕様モジュールをコンパイルするときにファイルを読みます。YAML を別の場所に移したら設定と Lake の入力を合わせて更新してください。複数のファイルを管理する場合はディレクトリ全体を Lake の入力にできます。

`lake update` 後、次の設定を `Config/PddConfig.lean` に置きます。まずは状態を持たない例です。

```lean
import PddHttpProfile.Config

namespace Bookshelf.Config
def pdd_config : PddCore.Config where
  spec := "Spec"
  llm_generated := "LLMGenerated"
  history := .none

def http_config : PddHttp.Config where
  openapi_spec := "api/openapi.yaml"
end Bookshelf.Config
```

`PddTool.lean` には次を置きます。

```lean
import Config.PddConfig
import PddCore.Command

def main := PddCore.Command.dispatch (PddHttp.project Bookshelf.Config.pdd_config "bookshelf")
```

## 仕様と証明を分ける

[サンプルの OpenAPI](../pdd-http/templates/http/api/openapi.yaml) を `api/openapi.yaml` にコピーします。操作の主張は `out = Std.Http.Status.noContent` です。仕様ファイル `Spec/Spec.lean` では操作ごとの分岐を書かずに、任意の追加の主張を `where` に並べます。

```lean
import Config.PddConfig
import PddHttpProfile.Include

PddHttp.include_openapi_spec Bookshelf.Config.http_config PddHttp.spec_recommended where
  theorem increment (a : Nat) : a > 0 → a + 1 > 0
```

`where` 以下は省略できます。ここで書いた主張は証明書の必須フィールドになります。仕様から無条件に利用できる公理は追加されません。
`LLMGenerated/` と `Entrypoint/` の作成後、仕様だけを検査できます。

```sh
lake run pdd.check --no-llm
```

実装を `LLMGenerated/Impl.lean` に置きます。

```lean
import Spec.Spec

def Bookshelf.handle : PddHttp.Generated.HttpServer.RuntimeProgram
  | .health => .pure (.ok { response := .noContent })
```

`LLMGenerated/Proof.lean` で、結果が操作の主張を満たし、実際のエンコーダーで正しく返せることと、追加の主張を証明します。

```lean
import LLMGenerated.Impl

namespace Bookshelf
open PddHttp.Generated
theorem correct : Contract handle where
  endpoints := by
    intro request
    cases request
    exact ⟨.noContent, _, rfl, rfl, rfl, rfl⟩
  increment a _ := Nat.succ_pos a

def app : Application where
  handle := handle
  correct := correct
  failureStatus := fun _ _ => .internalServerError
  failureAllowed := by
    intro endpoint _
    cases endpoint
    exact ⟨rfl, trivial⟩
  properties := ⟨{}⟩
end Bookshelf
```

`Entrypoint/Http.lean` で証明付きのプログラムを渡します。

```lean
import LLMGenerated.Proof
def main := PddHttp.EntryPoint.run Bookshelf.app
```

```sh
lake run pdd.check
lake exe HttpApp 8080
```

別の端末で `curl -i http://127.0.0.1:8080/health` を実行します。[リリース検査](ci.md) ではアプリの `lake test` も実行するので、プロジェクトにテストを登録してください。

## 推奨する定理と保証範囲

`PddHttp.spec_recommended` は [11 種類のリスト](../pdd-http/PddHttpProfile/Recommended.lean) です。個別に選ぶには `[PddHttp.spec_routing, PddHttp.spec_linearizability]` のように指定します。空リストでも、OpenAPI の明示的な主張、応答のエンコード、追加の主張、失敗時の応答方針は必須です。

| 指定 | 検査内容 |
| --- | --- |
| `spec_endpoint`, `spec_response` | 正常応答が対象の操作に属し、エンコード後も指定のステータスになる |
| `spec_routing`, `spec_request` | デコード成功時の操作と入力の対応、リクエスト行の保持、不正入力と未登録経路の扱い |
| `spec_failure` | 未処理のエラーを返さない。共有ストアでは要求が中断した後も含めた履歴を直列実行で説明できる。エラー応答は別に検査する |
| `spec_authorization` | 共有状態モデルでは権限のない操作が状態を変更せず、公開イベントを発生させず、401 または 403 を返す |
| `spec_invariant`, `spec_recovery` | 不変条件と再起動時の状態の保持 |
| `spec_atomicity`, `spec_linearizability` | 複数サーバーにまたがるリクエスト全体を、観測結果と実時間順序を保った直列実行で説明できる。後者は再起動も含む |
| `spec_progress` | 単独の要求を完了できる実行が存在する。無限に競合する状況での公平性までは保証しない |

### 認証情報と応答本文

`security` で Bearer、Basic、Cookie の API キーを選ぶと、操作の主張から `credential` を参照できます。`PddHttp.Generated.decodedCredential` はデコーダーの結果と実際のヘッダーの対応を示します。`credential` は `.present 方式名 値`、`.absent`、`.malformed` のいずれかです。値の有効期限や権限はアプリの仕様に記述してください。

* 認証必須の操作には 401 または 403 の応答が必要です。情報が欠けている場合と形式が不正な場合はどちらかを返し、状態を変えず、公開イベントも発生させないことを証明します。`security` の選択肢に `{}` を含めると、匿名アクセスの扱いを操作の仕様で決められます。
* 取り出し元を区別できない複数の認証方式と、資格情報を発行・解除する専用アダプターが必要な指定は、生成時にエラーになります。[認証の例](../pdd-http/tests/credentials.yaml) と [デコードのテスト](../pdd-http/tests/CredentialsStatus.lean) を参照してください。

応答の `content` に対応するスキーマがあると、生成する `Properties.Reply` のコンストラクターが操作とステータスに対応します。例えば `.readOk {title := "Lean"}` から HTTP ステータスと JSON のバイト列を生成します。操作全体の仕様での `res.body` はこの直和型です。`responses.200.x-pdd.properties` のように応答を限定すると `res.body.title` のようにそのスキーマの値に直接アクセスできます。本文のない応答の射影は `Unit` です。

[型付き応答](../pdd-http/tests/Typed.lean) と [認証を伴う状態遷移](../pdd-http/tests/TypedCredentials.lean) の例があります。204 や実行時の失敗方針がステータスだけを返す応答には本文を指定できません。追加の import が必要な場合は仕様モジュールで明示します。

### 独自の入出力や証明を使う場合

TODO では、セッション Cookie や API キーの発行、失敗時の応答、HTTP と CLI が共有する操作型を扱います。操作型を参照する共通仕様を先に定義し、その後で各操作の定理を展開するため、同じコマンドで必要な部分を選択しています。

```lean
import PddHttpProfile.Include
import PddTodo.Config.PddConfig
import PddTodo.Config.OpenApi
import PddTodo.Spec.Surface
import Std.Http

PddHttp.include_openapi_spec PddTodo.Config.http_config using PddTodo.Config.profile
    [EndpointId, DomainRequest, DomainResponse]
```

`profile` は別モジュールで定義した `PddHttpProfile.OpenApiApplicationConfig` です。入力ファイルは常に `http_config.openapi_spec` から選びます。各モジュールには展開する宣言が使う型や共通仕様を先に import します。TODO の `Spec/Spec.lean` は `[OpenApiPropertyObligations]` を、`Entrypoint/Server.lean` は `[HttpServer]` を展開します。リリース準備時には展開後の Lean 宣言を保存します。

`using` は生成する宣言を選ぶ低水準の形式です。`spec_recommended` の定理や状態不変条件の検査が自動で追加されるのは通常の形式です。独自の形式を使う場合、アプリ側で不変条件や並行実行を含む証明の検査対象を登録します。

## 永続化と更新

1. [状態履歴](history.md) に沿って初版を確定し、`pdd_config.history` を `.state` にします。これが既定値です。`State.Current` を import し、`PddPersist.Config.state` に現在の表層状態型を渡します。
2. `drivers` で利用を認めるストアを指定します。例えば `[PddPersistSqlite.driver, PddPersistFilesystem.driver]` が許可されていても、SQLite だけを開けます。[ファイルシステム](../pdd-persist-filesystem/README.md) は現在、形式モデルを提供しています。複数のストアの原子性は個別に証明が必要です。
3. 永続化する操作では [Shared](../pdd-http/PddHttpProfile/Shared.lean) で物理状態と表層状態の関係、過去版を含む実行可能な初期状態、許される状態遷移と復旧を指定します。実装側は `SharedApplication model` にプログラムと `SharedContract` の証明を渡します。`model.certify` は共通の証明から各項目を導きます。[共有ストアの例](../pdd-http/PddHttpProfile/SharedTest.lean) も参照してください。
4. `PddHttp.EntryPoint.runShared app` は、証明の `model.storeProtocol` と同じ成功・失敗・復旧規則を持つ `PddCore.StoreHandler` を要求します。SQLite の場合は下の例のように、人間が管理する起動処理で `PddPersistSQLite.withStore` を使います。接続に失敗すると HTTP は待ち受けを開始しません。
5. [リリース準備](releases.md) を登録したら `history := .releases` を使い、検査に `--history` を付けます。実装履歴は `releases/` に、表層状態の履歴は `State/archive/` に保存します。`PddPersist.load_archives storage` はデプロイ用 Lean モジュールで使います。`release.lock` をそのモジュールの Lake 入力に含めてください。
6. `compatibility` には旧版のデータに関する保証と同時稼働の対象を別々に指定します。下に HTTP と CLI の例があります。
7. 移行元のない初回はストアを初期化します。次回からは人が登録した `plan : PddPersist.DeploymentPlan storage` に対して `migration : PddPersist.Migrate plan` を作り、`def main := PddPersist.Migrate.run migration` で実行します。旧版稼働中の移行、混在期間、新版のみの各段階を [更新の実行モデル](releases.md) と結び付けます。異なる世代の入力型や効果を共通の実行モデルへ変換する処理と証明はアプリ側で用意します。

### SQLite を使う HTTP の起動

証明側で `PddPersistSQLite.Driver.Protocol` を import し、`p := PddPersistSQLite.Service.storeProtocol` の `ops`、`failed`、`recover` を `Shared` にそのまま指定します。テーブル構成、表層状態との対応、各要求のトランザクションはアプリで決めます。失敗時にはロールバックと、同じ操作のコミット後に応答が失われた場合の両方を扱います。SQL 文の記録はコミットの証拠に残り、HTTP の公開イベントは空です。

次の例では `storage.drivers` の先頭が SQLite で、`app : PddHttp.Generated.SharedApplication model` の物理モデルが上記の `p` に定義上等しいとします。起動モジュールで `PddPersistSQLite.Setup` を import します。

```lean
def main := PddPersistSQLite.withStore (cfg := storage) (.head _) "app.sqlite3" {} fun h =>
  PddHttp.EntryPoint.runShared app (h.mapFailure fun failure => reprStr failure.kind)
```

新規 DB を受け付ける場合は、`model.StartsAt p PddPersistSQLite.emptyDatabase initialState` の証明を起動関数に要求できます。これにより、物理モデルの一致、空の DB が `model.initial` に含まれること、その DB が指定した表層状態を表すことを確認できます。既存 DB を使う場合は、対応する実行履歴から到達する状態が証明の対象に含まれることを別途確認してください。

### 永続化設定の状態型を直接検査する

状態型と不変条件を `State/State.lean` にまとめます。次の例では本の ID が正で重複せず、次に割り当てる番号より小さいことを要求します。

```lean
def invariant (s : SurfaceState) : Prop :=
  0 < s.nextId ∧ (s.books.map (·.id)).Nodup ∧
  ∀ b ∈ s.books, 0 < b.id ∧ b.id < s.nextId
```

`State/config.json` の `aliases` に `"invariant"` を加え、`bindings` に次の 3 件を登録します。状態型と、永続化・HTTP が使う述語を [確定した状態版](history.md) に結び付けます。

```json
[
  {"module":"Config.PddConfig","name":"Bookshelf.Config.pdd_persist_config","projection":"PddPersist.Config.state"},
  {"module":"Config.PddConfig","name":"Bookshelf.Config.pdd_persist_config","invariant":"PddPersist.Config.invariant"},
  {"module":"Config.PddConfig","name":"Bookshelf.Config.http_config","invariant":"PddHttp.Config.invariant"}
]
```

```lean
def pdd_persist_config : PddPersist.Config where
  state := State.SurfaceState
  invariant := State.invariant
  drivers := [PddPersistSqlite.driver]

def http_config : PddHttp.Config where
  state := some pdd_persist_config.state
  invariant := pdd_persist_config.invariant
```

状態付きの `include_openapi_spec` では、選択した定理の一覧が空でも不変条件を検査します。`OperationSpec` は YAML から生成した操作の仕様で、`EndpointSpec` は前後状態の不変条件と操作の仕様を合わせた命題です。YAML には応答と個々の状態遷移だけを書きます。たとえば ID の再利用を防ぐには、削除しても `nextId` を戻さないという遷移が必要です。

`SharedContract.reviewedInvariant` でモデルの述語と `surfaceInvariant` の一致を証明します。`SharedApplication.valid` は初期状態からの任意の有限実行について、表層状態が存在し、すべての表層表現が不変条件を満たすことを保証します。長さ 0 の実行、並行実行、失敗や再起動を含みます。ローリング更新では稼働中の各版にその版の述語を適用し、新版には移行が確定した時点から適用します。

### 操作ごとの状態と観測値

状態を検査する HTTP 設定には `state := some pdd_persist_config.state` を指定します。公開するイベントがあれば `event := MyEvent` も指定します。既定のイベント型は `Empty` です。状態を指定した場合、状態を無視して起動できる `Application` と `EntryPoint.run` は生成されません。

例えば、表層状態とイベントがともに `Nat` のとき、カウンターに加算する操作の `x-pdd.leanStatement.statement` は次のように書けます。

```lean
res.line.status = .noContent ∧
after = before + req.body.amount.toNat ∧
context.events = [after]
```

* `req` は `Std.Http.Request` です。要求ヘッダーは実際のデコード結果から取得し、本文はスキーマから生成した型、本文のない操作では `Unit` です。パスやクエリの引数はその操作のローカル変数として使えます。
* この例の `res` は実際のエンコーダーが返す応答のヘッダーを持つ `Std.Http.Response Unit` です。型付きの場合は `Std.Http.Response Properties.Reply` で、エンコードした本文との一致も証明します。`out` は `res.line.status` の別名です。
* `before` と `after` は直列実行における操作の開始時と終了時です。並行する二つの加算が同じ瞬間に到着しても、一方が 0 → 1、もう一方が 1 → 2 になり得ます。
* `context.invocation` はスケジューラーが付けた ID、実行者、版などです。`context.events` はその操作が公開したイベント列です。要求の資格情報は要求から、失効状態は表層状態から参照します。純粋な検証関数は仕様から呼び出せます。内部で取得した乱数や時刻を任意に仮定できる仕組みはありません。秘密の値を公開イベントに含めないでください。

`SharedContract.serial` と `transitions` は、推奨定理の選択にかかわらず必要です。`transitions` では同じ操作の入力、前後状態、実際の応答とイベントに対して生成した命題を証明します。`PddHttp.Transition.outputs` で `model.certify` に渡す応答条件も導けます。[YAML](../pdd-http/tests/state.yaml) と [証明例](../pdd-http/tests/Stateful.lean) を参照してください。

### 失敗と再試行

`Shared.failed` は値を返せずに終了したストア操作の状態変化とイベントを定めます。失敗した要求だけを取り除き、同じサーバー上のほかの要求は継続します。直列実行では、未確定のまま終了するか、仕様に従って一度確定して応答だけを失います。途中までしか書き込めなかった結果を自動で受け入れることはありません。[失敗・継続の例](../pdd-http/PddHttpProfile/SharedTest.lean) に、不正な更新を拒否するテストがあります。

HTTP の再送は新たな要求です。再送で二重登録を防ぐ必要があれば、対応するエンドポイントでキーとその状態変化を指定します。

### 旧版のデータと同時稼働

[互換性ルール](../pdd-persist/PddPersist/Config.lean) の `data` では、各版に適用する保証を指定します。ルールの適用範囲が重なった場合はエラーです。どれにも該当しない版は `fallback` に従います。既定では全版に `.read` のルールがあり、`fallback` は `.unsupported` です。

| モード | 旧データを読める | 旧データに書ける | 書いた結果を旧版も解釈できる |
| --- | --- | --- | --- |
| `.unsupported` | — | — | — |
| `.readWritePreserving` | ✓ | ✓ | ✓ |
| `.writePreserving` | — | ✓ | ✓ |
| `.read` | ✓ | — | — |
| `.readWrite` | ✓ | ✓ | — |

```lean
-- HTTP で直前版と共存し、それより前のデータには直接の保証を与えない
compatibility := {
  data := [⟨.previous 1, .readWritePreserving⟩]
  concurrent := .previous 1 }

-- CLI で過去の全版のデータを読み書きできる。旧版との同時稼働は要求しない
compatibility := {
  data := [⟨.all, .readWrite⟩]
  concurrent := .previous 0 }
```

`.release id` は特定の版、`.since id` はその版以降、`.months n` は直前版の保存時を基準とした期間です。保証対象外の版も、過去に生成された状態の由来として履歴に残ります。

[データ互換性の証明](../pdd-persist/PddPersist/Migrate.lean) は各版の実行履歴から引き継げる保存状態を対象にします。書き込みには成功経路と全結果の妥当性が必要です。旧版との互換性を保つモードでは、正当な書き込みを何回繰り返した状態も対象です。結果が不明な場合は変更なし、または正当な確定結果のいずれかを証明します。

### 配布中の HTTP

[配布方針](../pdd-persist/PddPersist/Rolling.lean) と [HTTP との接続](../PddToolkit/Deployment.lean) は `PddPersist.Deployment.Model` の同じ履歴を使います。

| 段階 | 新規受付 | 次の段階に関する条件 |
| --- | --- | --- |
| `original` | 旧版 | 中間版が加わる |
| `mixed12` | 旧版・中間版 | 旧版の新規受付を止める |
| `migrating` | 中間版 | 旧版の処理中の要求を引き継ぐ。移行完了、旧版停止、旧版の未完了要求がゼロであることを確認する |
| `mixed23` | 中間版・新版 | 中間版の停止と未完了要求がゼロであることを確認する |
| `current` | 新版 | 退役済みの版を起動した場合の要求処理は保証の対象外 |

`PddHttp.Rollout.Plan.Checked` は各版の実行コードと生成した操作仕様、実行可能な要求と処理中の要求の正常な完了経路、全履歴の直列化を要求します。状態付きの `app.service` を各版の定義として利用できます。`Plan.Coexists` は旧版の保存済み実行モデルからの引き継ぎも要求します。すでに確定した未応答の要求も同じ結果を引き継ぎます。`Plan.Migrates` はワンショットの確定イベントと永続マーカーを接続します。`Migrates.once` は切り替えまでの有効な確定が、未適用なら 1 回、適用済みなら 0 回であることを導きます。

同じ型で実装を比較する `Shared.previous` は全期間にわたってその版の要求を許すため、退役を表す用途には使いません。現行版単独の検査は `current := 0`、`previous := Fin.elim0` で行えます。

### 版と証明の接続

1. `release.config.json` の `rollover` に `storage`、`continuity` と `service` を登録します。HTTP の `service` は保護されたモジュールに `def service := PddHttp.Generated.serviceOf handle` のように定義します。`outgoing` には同じハンドラーの `PddHttp.Rollout.server handle` を登録します。HTTP の `.releases` で準備済みの版を検査するときは `service` が必須です。
2. リリース準備時に `<版>.<rollover.module>.Archives` が生成されます。版ごとの名前空間 `A_<マニフェストの SHA-256>` に、出荷したコード、実行モデル、表層状態とその観測、現行の状態まで合成した移行関係、登録したサービスを置きます。同じ状態仕様を使う二つの版も実装単位で区別します。
3. 配布用のモジュールから現行実装と生成モジュールを import し、`def frozen := PddPersist.load_archives storage` と書きます。実行モデルに引数がある場合は、例えば `PddPersist.load_archives_with storage (ctx : Providers) [ctx.store, ctx.clock]` とします。原子性の証明と同じ型の環境を使います。参照が欠けている版を保証対象に含めるとエラーになります。
4. `DeploymentPlan.data` が使う実行モデル、旧版・現行版の観測、読み込みの移行関係と書き込みプログラムの一致を `DataAccess.Attached` で証明します。`binding.target` は対応する保存状態に対する観測である必要があります。既存の観測の引数が異なる場合は、両者がどう対応するかをアプリ側で定義してください。
5. HTTP の同時稼働対象ごとに `DeploymentPlan.coexists` で `PddHttp.Rollout.Scenario` を渡します。`Migrate` の証明書は各シナリオに対し旧版と現行版のコード・サービスの一致、`Plan.Coexists` と `Plan.Migrates` を要求します。CLI のデータ互換性だけを検査するときは `concurrent := .previous 0` を指定できます。

状態付きの仕様で `PddToolkit.Deployment` を import してから OpenAPI を読み込むと `RollingApplication` と `EntryPoint.runRolling` も生成されます。[使用例](../PddToolkit/RollingHttpTest.lean) では `DeploymentCheck` が証明済みの更新、対象版、環境を選び、配布モデルから直列化・継続・移行の証明を取り出します。`Shared` 用の二つ目の実行モデルは不要です。認可、不変条件、復旧の検査も同じモデルに対して行います。

アプリ側には、物理的に停止済みと判断する条件、実際の配布操作とモデルの対応、保存状態の観測、書き込みの成功条件と結果の仕様が残ります。ツールが稼働中のサーバーの停止を観測したり、配布を実行したりすることはありません。
