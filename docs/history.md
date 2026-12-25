# 表層状態を版管理する

[開発ガイド](README.md) / 状態履歴

「カウンターの値が残る」という約束に、後から「ラベルも残る」を追加します。
**初版に記録した数値を引き継ぎ、既存のカウンターのラベルを空文字列にする**ことを、人が仕様として書きます。
数値をどのテーブルに保存するか、移行時に列を追加するかは実装側で決められます。

ここでは状態型と移行関係を独立して試します。SQLite の操作は [永続化の実装](persistence.md)、実際の移行処理との対応は [リリースと移行](releases.md) で扱います。

## State/State.lean を固定の編集場所にする

状態の仕様は、版が変わっても同じ場所を編集します。保存形式だけを変えて、利用者から見える状態もその意味も変えない場合は、状態の版を増やす必要はありません。

| 置き場所 | 担当と用途 |
| --- | --- |
| `State/State.lean` | 人が表層状態の型、不変条件、永続化する範囲を定義します。 |
| `State/FromParent.lean` | 2版目から、人が直前の状態版との移行関係 `migrate` を定義します。 |
| `State/config.json` | 人が現行型の公開先と、型や不変条件の利用箇所を登録します。 |
| `State/archive/<版名>/` | CLI が確定時に版名付きの Lean ソースと `node.json` を保存します。現行版もここにあり、次版の編集中に参照できます。 |
| `State/head.json`、`State/Current.lean` | CLI が確定済みの版とハッシュを記録し、アプリが import する現行型の別名を生成します。別名の公開先は設定で変更できます。 |

新規アプリには `State/` を使います。既存の [TODO サンプル](https://github.com/White-Green/pdd-todo-sample/tree/main/state) は `state/` で同じ手順を使います。1 つのプロジェクトではどちらかに統一してください。

## 1. 練習用プロジェクトを作る

`pdd` の親ディレクトリから PowerShell 7 で実行します。
既存のアプリに組み込む場合は、下の [アプリへの接続](#アプリへの接続) も先に確認してください。

```powershell
New-Item -ItemType Directory state-lab
Set-Location state-lab
New-Item -ItemType Directory State, Spec
Copy-Item ../pdd/pdd-core/lean-toolchain .
git init -b main
```

`lakefile.lean` に以下を保存します。状態履歴の確認だけなら `pdd_core` だけを使えます。

```lean
import Lake
open Lake DSL

package state_lab where

require pdd_core from "../pdd/pdd-core"

lean_lib State where
  globs := #[.submodules `State]

lean_lib Spec where
  globs := #[.submodules `Spec]
```

`.gitignore` に `/.lake/` を書き、`.gitattributes` を次のようにします。状態版はファイルのハッシュを記録するので、改行を LF に揃えます。

```text
State/** text eol=lf
```

## 2. アプリのどこで状態を使うかを登録する

`State/config.json` を作ります。

```json
{
  "currentModule": "State.Current",
  "currentNamespace": "State",
  "bindings": [
    { "module": "Spec.Spec", "name": "Spec.initial",
      "argument": 0, "parameters": [], "target": "surface" }
  ]
}
```

`State.Current` は CLI が生成する現行版の別名の置き場です。この例では `State/Current.lean` が生成されます。
`bindings` には、現行の状態型を使うべき公開仕様を少なくとも1つ登録します。
ここでは後で書く `Spec.initial` の先頭の引数を検査します。

| キー | 意味 |
|---|---|
| `module`、`name` | 宣言を定義するモジュールと宣言の完全名 |
| `argument` | 宣言の型を先頭から数えた引数の位置。0 始まりで暗黙引数も含む |
| `parameters` | 引数型の内部に状態型が含まれる場合、Lean の型適用の引数をたどる位置の列。直接状態型を取る場合は `[]` |
| `target` | `surface` は表層状態、`durable` は永続化する部分の型 |
| `projection` | 設定値の中で表層状態を指定する構造体フィールドの完全名。`argument`、`parameters`、`target` は併記しない |
| `invariant` | 不変条件を指定する構造体フィールドの完全名。型の登録とは別の項目にする |
| `aliases` | `bindings` と同じ階層に置く任意の配列。最新の状態版から公開する追加の型・関数名 |

永続化の設定に表層状態を指定済みなら、`bindings` にその設定を直接登録できます。

```json
{"module":"Config.PddConfig","name":"Bookshelf.Config.pdd_persist_config","projection":"PddPersist.Config.state"}
```

検査は `PddPersist.Config.state` が型パラメータのない構造体の `Type` 型フィールドであることを確認し、指定した設定値に適用した結果が現行版の `SurfaceState` に定義上等しいことを Lean カーネルで確かめます。

### 状態全体の不変条件を保存する

`State/State.lean` に `def invariant (s : SurfaceState) : Prop := …` を定義します。型が変わらなくても、この条件を変更する場合は新しい状態版と移行関係が必要です。[HTTP と永続化の例](http-spec.md#永続化設定の状態型を直接検査する) のように `aliases` と `bindings` に登録します。条件のない旧版のファイルはそのまま残します。

`seal` は述語の完全名を状態版に記録します。`check` は定義元・型・依存先を検査し、各設定のフィールドがこの版の述語と定義上等しいことを確認します。以前の登録を取り外したり、次の版で宣言を省略したりすることはできません。

リリース準備で複数の移行関係を合成するときは、中間状態にもその版の不変条件を課します。移行元の全データが新版の条件を満たすとは仮定しません。実際に旧版から引き継げるデータに対する証明は実装側で行います。

## 3. 初版を確定する

```powershell
lake update
lake run pdd.spec next --node S_A
```

この例では説明用に版名を指定します。`--node` を省略すると CLI が名前を割り当てます。

生成された `State/State.lean` を次の内容にします。初版には親がいないので `FromParent.lean` は不要です。版名の名前空間は CLI が保存時に追加します。

```lean
structure SurfaceState where
  value : Nat

abbrev DurableSurfaceState := SurfaceState
def durableSurfaceState (s : SurfaceState) := s
```

この例では表層状態全体を保存します。一時的な値も仕様に含める場合は、残すべき部分を `DurableSurfaceState` として定義し、`durableSurfaceState` で取り出します。

```powershell
lake run pdd.spec seal
```

`State/archive/S_A/` に `State.lean` と `node.json` が生成されます。確定した状態版の識別子は `State.archive.S_A`、型の完全名は `State.archive.S_A.SurfaceState` です。`State/head.json` と `State/Current.lean` も生成されます。

次に `Spec/Spec.lean` を作ります。アプリ側は `State.Current` を import して現行版の型を使います。

```lean
import State.Current

def Spec.initial (s : State.SurfaceState) : Prop := s.value = 0
```

```powershell
lake run pdd.spec check
git add .gitignore .gitattributes lean-toolchain lakefile.lean lake-manifest.json Spec State
git commit -m "Define initial counter state"
```

**既存の未管理のファイルを取り込む場合**は、最初に状態の意味を変えずに初版を登録します。`next` は既存の `State/State.lean` を保持します。元の型と初版の一致をレビューしてから確定してください。既存の `State/` に `head.json` がないコミットは親版を特定できず、`check --base` の比較元にできません。初版の登録を独立した変更として取り込み、確定コミット以降を CI の比較元にします。

## 4. 次版にラベルを追加する

**編集を始める前に** 次のコマンドを実行します。`State/head.json` が指す初版を親として下書きが作られます。

```powershell
lake run pdd.spec next --node S_B
```

`State/State.lean` の `SurfaceState` にフィールドを追加します。`DurableSurfaceState` と `durableSurfaceState` はそのまま残します。

```lean
structure SurfaceState where
  value : Nat
  label : String
```

`State/FromParent.lean` のひな型には親と編集中の型を参照する `import` と `migrate` の型があります。`exact ?_` を埋めると次のようになります。

```lean
import State.State
import State.archive.S_A.State

def migrate (before : State.archive.S_A.SurfaceState) (after : SurfaceState) : Prop := by
  exact after.value = before.value ∧ after.label = ""
```

```powershell
lake run pdd.spec seal
lake run pdd.spec check --base HEAD
git status --short
```

`State/archive/S_B/` に2版目の型と移行関係が保存され、`State/head.json` と `State/Current.lean` が更新されます。初版の `State/archive/S_A/` はそのまま残ります。`Spec.initial` は現行版の型を参照し続けます。

```powershell
git add State
git commit -m "Preserve the count and initialize labels"
```

この例では検査時の `HEAD` が初版です。CI では `--base` にマージ先の最新コミットを渡します。別の変更が先にマージされた場合は、その状態版を親に下書きを作り直して移行関係を確認します。

## アプリへの接続

1. [HTTP 雛形](getting-started.md) では `lean_lib App` の `globs` に `` .submodules `State `` を加えます。`Spec` は登録済みです。`.gitattributes` にも `State/** text eol=lf` を追加します。
2. [HTTP の設定](http-spec.md) では、`pdd_config.history` を `.state` にし、`State.Current` を import します。HTTP と永続化で同じ表層状態型と不変条件を指定し、利用箇所を `bindings` に登録します。[TODO の登録例](https://github.com/White-Green/pdd-todo-sample/blob/main/state/config.json) では、永続化の設定と HTTP・CLI の操作前後の型を検査します。
3. 状態の変更は `lake run pdd.spec next`、編集、`lake run pdd.spec seal` の順で進めます。状態の検査に加え、`PddProjectTool` を登録済みのアプリでは `lake run pdd.check --no-llm` で仕様も検査します。
4. 出荷までに複数回変更した場合は、[リリースの準備](releases.md) でその間の移行関係を順に合成します。履歴付きリリースの設定には `ReleaseHistory` の登録が必要です。

### TODO の既存履歴を引き継ぐ場合

TODO の `state/S_A/` と `state/S_B/` は確定済みで、パスもファイルのハッシュも過去の検査に使われます。`state/State.lean` と `state/FromParent.lean` は `S_B` の編集用コピーです。編集場所を統一した時点では状態の意味が変わらないため、現行版は `S_B` のままです。

次に状態を変更するとき、たとえば `lake run pdd.spec next --node S_C` を実行すると、ひな型は親の型に `state.S_B.SurfaceState` を使います。確定時に `state/archive/S_C/` が作られ、識別子は `state.archive.S_C` になります。アプリは引き続き `PddTodo.Generated.CurrentSurface` を import します。

## 検査で分かること

- `seal` は状態型と射影の定義、参照先、親子の型に合う `migrate`、公開名を検査します。`spec check` は確定済み履歴・現行の別名・登録した引数型を検査します。`--base` 付きでは親の連続性、既存の登録を外していないことも確認します。
- `migrate` に `True` と書いても、型だけでは値の保存を要求できません。例なら「移行後の値が変わっても条件を満たしてしまわないか」を人が確認します。SQL や移行プログラムがその関係を満たすことは、リリース時の証明で検査します。
- 下書きの作成中に中断した場合は `spec next` を再実行できます。確定前の編集は残ります。確定済み版の内容を修正するとハッシュが合わなくなるため、次の状態版で変更します。

[状態履歴 CLI](../pdd-core/PddCore/StateHistory.lean) · [検査の実装](../pdd-core/PddCore/SemanticHistory.lean) · [リリース準備へ進む](releases.md)
