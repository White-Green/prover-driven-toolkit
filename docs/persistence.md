# HTTP アプリに SQLite 永続化を加える

[開発ガイド](README.md) / 永続化の実装

[HTTP の雛形](getting-started.md) に、再起動しても値が残るカウンターを加える場合を考えます。まず一時 DB で書き込みと再読み出しを試し、次に、その処理を HTTP の仕様・実装・証明にどう組み込むかを説明します。完成した HTTP サービスを動かす場合は [TODO サンプルの起動と再起動](sqlite-quickstart.md) から始めてください。

## 1. アプリから toolkit を参照する

`pdd/` とアプリを同じ親ディレクトリに置きます。履歴管理まで使う構成では、アプリの `lakefile.lean` で、雛形の `require pdd_http from "../pdd/pdd-http"` を次の1行に置き換えます。

```lean
require pdd_toolkit from "../pdd"
```

[このパッケージ](../lakefile.lean) が HTTP、永続化、SQLite、状態更新に使うパッケージをまとめて提供します。リリース準備の作業領域にも `../pdd` を同じ配置で展開できます。TODO サンプルの `sqliteHistory` オプションはサンプル固有の旧版を読み込むためのもので、新規アプリでは省略します。

- Lean の版は [lean-toolchain](../lean-toolchain) に合わせます。依存を初めて取得するには Git とネットワークを使います。
- [sqlite-formal](../sqlite-formal/lakefile.lean) が依存する `leansqlite` は SQLite の C ソースをビルドします。64 ビット環境で Lean と互換性のある `cc` を使ってください。Windows x64 では MSYS2 の `ucrt64/bin` または `mingw64/bin` を `usr/bin` より前に置きます。SQLite サーバーや `sqlite3` コマンドは不要です。
- Windows でリンク時に `cygwin_conv_path` や `readlink` が未定義になる場合、MSYS 用のオブジェクトが残っている可能性があります。`Get-Command cc` でパスを確認し、コンパイラの切り替え後に `leansqlite` の C ソースも再ビルドします。

## 2. SQLite への保存を単独で試す

以下はアプリのルートで行います。`lakefile.lean` の末尾に動作確認用の実行対象を追加します。HTTP のエントリーポイントと既存の `lake test` はそのまま残します。

```lean
lean_exe CounterSmoke where
  root := `tests.CounterSmoke
```

`tests/CounterSmoke.lean` を作成して次を保存します。テーブルと形式番号を同じトランザクションで初期化します。2回目の接続では初期値の挿入を繰り返さず、保存済みの値を読みます。

```lean
import PddPersistSQLite.Format

open PddPersistSQLite

def counter : TableSchema where
  name := "counter"
  columns := [
    { name := "id", affinity := .integer, primaryKey := true },
    { name := "value", affinity := .integer, notNull := true }]

def config : Service.Config where
  schemaPolicy := some (schemaPolicy [{ version := 1, schema := { tables := [counter] } }])

def prepare : Service.TransactionProgram Unit := do
  let empty ← Service.TransactionProgram.execute { statement := .schemaIsEmpty } .initialize
  if let .selected ["empty"] [⟨[("empty", .integer 1)]⟩] := empty then
    createSchemaProgram (managedSchema [counter])
    let _ ← Service.TransactionProgram.execute (metadataInsert 1) .initialize
    let _ ← Service.TransactionProgram.execute
      { statement := .insert { table := "counter", values := [
          ("id", .value (.integer 1)), ("value", .value (.integer 0))] } } .initialize
  let _ ← requireFormatProgram [1]
  pure ()

def increment : Service.TransactionProgram Unit := do
  let result ← Service.TransactionProgram.execute {
    statement := .update {
      table := "counter"
      assignments := [("value", .binary .add (.column { column := "value" }) (.value (.integer 1)))]
      whereExpr := some (.binary .eq (.column { column := "id" }) (.parameter "key")) }
    parameters := [{ name := "key", value := .integer 1 }] }
  let .changed 1 := result
    | .abort (Service.TransactionProgram.codecFailure .execute "expected one counter")
  pure ()

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let openStore := Service.Interpreter.openPreparedResult (dir / "counter.db") config prepare
  let .ok db ← openStore | throw (IO.userError "open failed")
  let .ok () ← db.fallibleHandler.run (.transaction .immediate increment)
    | throw (IO.userError "increment failed")
  let .ok db2 ← openStore | throw (IO.userError "reopen failed")
  let read := Service.TransactionProgram.execute
    { statement := .select { table := "counter", projection := ["value"] } }
  let .ok (.selected ["value"] [⟨[("value", .integer 1)]⟩]) ←
      db2.fallibleHandler.run (.transaction .deferred read)
    | throw (IO.userError "unexpected counter")
  IO.println "counter = 1"
```

```sh
lake update
lake exe CounterSmoke
```

`counter = 1` と表示されれば成功です。実行ごとに一時ディレクトリを作るため、既存の DB には触れません。変更した `lake-manifest.json` もアプリの Git に含めます。`CounterSmoke` は独立した動作確認用です。CI の `lake test` でも実行する場合はアプリのテストドライバーに呼び出しを追加します。

### 例に出てくる API

- [`TableSchema` と `BoundStatement`](../sqlite-formal/SQLiteFormal/AST.lean) で列、式、束縛する値を記述します。例の `.parameter "key"` は `parameters` の同名の値に対応します。
- [`schemaPolicy`](../pdd-persist-sqlite/PddPersistSQLite/Format.lean) には形式ごとのアプリのテーブルを登録します。実際に初期化するときは `managedSchema` で形式管理用の `pdd_metadata` を加えます。新規作成を許可しない運用では `allowEmpty := false` を指定します。
- [`Service.Interpreter.openPreparedResult`](../pdd-persist-sqlite/PddPersistSQLite/Service.lean) が DB を開き、既定では `.exclusive` のトランザクションで `prepare` を実行します。形式が不明な DB や管理テーブルの定義が異なる DB を検出したら、起動を止めます。テーブル定義は生成した DDL と厳密に照合されます。
- [`Service.TransactionProgram.execute`](../pdd-persist-sqlite/PddPersistSQLite/Transaction.lean) は SQL の失敗時にトランザクションを中止します。失敗の種類を見て分岐する箇所だけ `executeRaw` を使います。`.changed 1` のような更新件数の条件はアプリ側で確認します。

この例は SQLite の動作を試すため、`IO` から直接実行しています。実際のサービスでは、既存の行が正しくデコードできることや、カウンターがちょうど1行あることも起動時に確認し、失敗を `PddPersist.Failure` のまま呼び出し側へ伝えます。

## 3. 人がレビューする仕様を決める

カウンターなら「初期値は0」「読み取りで値が変わらない」「加算が成功したら1増える」「上限に達した場合は値を保ち、決めたエラーを返す」を定めます。表層の `Nat` は任意の自然数を表せますが、SQLite の `INTEGER` は符号付き64ビットです。格納できる範囲を不変条件に含めるか、別の符号化を選ぶ必要があります。

| 人が定めるもの | 実装で選べるもの |
|---|---|
| 保存すべき値、初期状態、操作ごとの前後関係と応答 | テーブル名、列、索引、エンコードとデコード |
| 並行呼び出しや失敗時に利用者が観測できる結果 | SQL の組み合わせ、ロック、トランザクションの区切り |
| 表層状態を変更したときの移行関係 `migrate` | DB 形式の版、移行 SQL、再試行方法 |

表層状態の型と親版との関係は [状態履歴の作成手順](history.md) に沿って管理します。TODO の [RuntimeState](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Spec/Runtime.lean) は、表層状態に認証用の内部状態を加えた論理状態です。アプリごとに必要な内部状態を選びます。

[`PddCore.ActionSpec`](../pdd-core/PddCore/Basic.lean) の `State`、`Action`、`Result`、`step` に、論理状態、操作、操作に応じた結果型、許される遷移を指定します。例えば加算の成功条件を `after.value = before.value + 1` とし、失敗条件や応答も `step` で区別します。実際に何が保存されているかは [`PddPersist.Representation Surface World`](../pdd-persist/PddPersist/Refinement.lean) で表します。`represents surface world` は、外部状態 `world` が値 `surface` を表すという命題です。複数ストアにまたがる場合は、各ストアの状態をまとめて `World` とし、途中で中断した状態も扱います。

## 4. HTTP の要求をトランザクションにつなぐ

雛形の `GET /health` は空のエフェクト型で動き、契約は結果が `.pure` になることを要求しています。永続化を使う経路を追加するときは、次の順で契約と配線を変更します。

1. **HTTP 仕様を更新する。** `api/openapi.yaml` の対象操作に、応答と操作後の状態についての `x-pdd` の条件を書きます。`App/Tooling/Main.lean` の `stateType`、`operationContracts.binders`、結果の型と変換を対応させます。[TODO の設定例](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Tooling/Main.lean) では `SurfaceState` を参照します。
2. **論理操作を組み立てる。** `App/Spec.lean` で使用可能なエフェクトを宣言し、`App/Contract.lean` で実行前後の状態と応答が満たす条件を定義します。実装は [`PddPersist.execute`](../pdd-persist/PddPersist/Program.lean) で `StoreM spec` のプログラムを作れます。仕様と実装で同じ API 条件を共有し、仕様から実装を import しないようにします。
3. **論理操作を SQL に変換する。** [`PddPersist.Compiler`](../pdd-persist/PddPersist/Backend.lean) の `compileOperation` で各操作を `Service.transaction .immediate program` などに対応させます。`compileProgram` は操作の戻り値の型を保ってプログラム全体を変換します。TODO の [Access.lean](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Impl/Access.lean) では、必要なデータの読み出し、操作、書き込み、再読み出しを同じトランザクションで行います。
4. **実行入口を接続する。** 人が管理する `App/Service.lean` で DB を開き、準備に成功したときだけ HTTP サーバーを起動します。生成サーバーの `effectType` に実行するプログラムのエフェクト型を指定し、`Runtime.ofEffectProgram` に `db.fallibleHandler`、実行プログラム、失敗時の応答とその証明を渡します。複数のエフェクトを使う [TODO の配線例](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Generated/RuntimeConfig.lean) では `mapFailure` と `sum` を組み合わせています。変更元は [Composition/Runtime.lean](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Composition/Runtime.lean) です。
5. **検証対象を登録する。** `App/Tooling/Main.lean` のファイル区分と許可する import を更新し、[`PddPersistSQLite.ProjectConfig`](../pdd-persist-sqlite/PddPersistSQLite/Project.lean) の `contribution` を `Project.adapters` に加えます。証明対象と結び付ける `verifiedBindings` や `verificationTargets` はアプリ側で指定します。空の設定を登録しても永続化の正しさを示す定理は生成されません。[TODO の証明の登録例](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Trust/Bindings.lean) を参照してください。

仕様変更時は `lake run pdd.generate` で再生成し、`lake run pdd.check --no-llm` で仕様を検査します。実装・証明の更新後は `lake run pdd.check`、`lake build`、`lake test` を実行します。実際の HTTP 経路からも同じ DB を使って書き込みと再起動後の読み出しを試します。

## 5. どこまで証明し、何を試験するか

- **初期化と保存。** 空の DB を初期化した後で初期値を観測できること、成功した書き込みが `step` を満たすことを示します。成功できる実行が存在するかは [`Service.CanReturn`](../pdd-persist-sqlite/PddPersistSQLite/Progress.lean) で検査できます。[証明と実機試験の例](../pdd-persist-sqlite/PddPersistSQLite/CertificateTest.lean) には重複キーによる挿入の失敗もあります。
- **部分読み出し。** [`ObservedCommit`](../pdd-persist/PddPersist/ObservedCommit.lean) では、要求と事前状態から観測すべきキーを決めます。例えば所有者別の一覧なら、対象の全件を返し、他人の行を変更しないことも確認します。全実行履歴の対応が必要なら [`AllConcreteExecutionsRefine`](../pdd-persist/PddPersist/Refinement.lean) を検討します。
- **障害と再試行。** [`Service.DurabilityLaws`](../pdd-persist-sqlite/PddPersistSQLite/Contracts.lean) では、エラーが返っても書き込みの確定後に応答だけが失われた可能性があります。加算を無条件で再送すると二重加算になり得ます。1回だけ反映する必要がある場合は、要求 ID と処理済み記録を値と同時に永続化し、同じ ID の再送を試験します。
- **版の更新。** 旧版の操作が実行中に残る場合と移行中の中断を含めて、移行後の値が `migrate` を満たすことを示します。詳しくは [リリースと移行](releases.md) を参照してください。

## 6. 既存のカウンターにラベルを追加する場合

[状態管理の演習](history.md) では、すでに保存した値に空のラベルを付ける条件を定めます。上の SQLite 例から拡張するときは、例えば以下のように具体化します。

1. 空の DB は新形式で初期化します。移行用の起動設定では旧形式と新形式の両方を `schemaPolicy` に登録し、未知の形式で起動しないことを確認します。
2. 旧形式の DB では、移行前の行を確認し、値を維持して空文字列のラベルを持つ行を用意します。SQLite だけを使うこの例では、変換と形式番号の更新を同じトランザクションで行えます。新形式で再実行した場合は既存のラベルを上書きしません。
3. 初期値の 0 だけでなく、例えば 7 を格納した旧 DB で更新を試します。更新後の読み出しが `(7, "")` であること、ラベルを設定してから再起動してもその値が残ることを確認します。証明では、任意の到達可能な旧状態からの移行が `migrate` を満たすことを示します。

実装例は TODO の [優先度を追加する処理](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Impl/PersistenceRuntime.lean) と [表層状態を保ってテーブル名だけを変える試験用の移行](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Impl/StorageUpgrade.lean) を比較できます。

## ファイルに保存する場合

[`pdd-persist-filesystem`](../pdd-persist-filesystem/README.md) の `filesystemModelBackend` は排他ロック、書き込み途中の一時ファイル、公開と中断をモデル化します。現時点では OS 上でその操作を実行するインタープリターは同梱されていません。実際にファイルへ保存するには、実行側の実装と、モデルに対する対応関係を別途用意する必要があります。
