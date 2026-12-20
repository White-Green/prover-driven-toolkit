# 表層状態を版管理する

[開発ガイド](README.md) / 状態履歴

「カウンターの値が残る」という約束に、後から「ラベルも残る」を追加します。
**初版に記録した数値を引き継ぎ、既存のカウンターのラベルを空文字列にする**ことを、人が仕様として書きます。
数値をどのテーブルに保存するか、移行時に列を追加するかは実装側で決められます。

ここでは状態型と移行関係を独立して試します。SQLite の操作は [永続化の実装](persistence.md)、実際の移行処理との対応は [リリースと移行](releases.md) で扱います。

## State/State.lean を固定の編集場所にする

新規アプリは `State/State.lean` に通常の Lean の型を書き、CLI が `State/archive/<版>/` に版名付きのコピーを作ります。現行版のコピーも確定時に保存するので、次の変更中も前版の型を参照できます。下のカウンターの例と TODO は版ごとに編集場所が変わる従来の `state/` を使います。両形式は同じプロジェクト内で混在させないでください。

`pdd_core` を依存に持つプロジェクトに、以下の Lake 設定と `.gitattributes` の `State/** text eol=lf` を追加します。

```lean
lean_lib State where
  globs := #[.submodules `State]

lean_lib Spec where
  globs := #[.submodules `Spec]
```

`State/config.json` に公開先と、状態を使う仕様の検査位置を指定します。

```json
{
  "currentModule": "State.Current",
  "currentNamespace": "State",
  "aliases": ["Book", "BookshelfState"],
  "bindings": [{"module": "Spec.Spec", "name": "Spec.initial", "argument": 0}]
}
```

1. `lake update` と `lake run pdd.spec next --node S_A` を実行します。既存の `State/State.lean` はそのまま使えます。次の例では永続化する範囲を表層状態全体とします。

   ```lean
   structure Book where
     title : String

   structure BookshelfState where
     books : List Book

   abbrev SurfaceState := BookshelfState
   abbrev DurableSurfaceState := SurfaceState
   def durableSurfaceState (s : SurfaceState) := s
   ```

2. `lake run pdd.spec seal` を実行します。`Spec/Spec.lean` など利用側は `State.Current` を import します。

   ```lean
   import State.Current
   def Spec.initial (s : State.BookshelfState) : Prop := s.books = []
   ```

3. `lake run pdd.spec check` が通ったら、生成された `State/Current.lean`、`State/head.json`、`State/archive/` も含めてコミットします。
4. 次版では、**編集前に** `lake run pdd.spec next` を実行します。`State/State.lean` の `Book` に `author : Option String` を追加する場合、生成される `State/FromParent.lean` の `exact ?_` を次のように埋めます。

   ```lean
   exact after.books = before.books.map (fun b => ⟨b.title, none⟩)
   ```

5. `lake run pdd.spec seal`、`lake run pdd.spec check --base HEAD` の順に実行してからコミットします。CI では `HEAD` の代わりにマージ先の最新コミットを渡します。別の変更が先にマージされた場合は、その状態版を親に下書きを作り直します。

**既存の未管理のファイルを取り込む場合**は、最初に状態の意味を変えずに上の手順 1〜3 だけを行い、元の型と初版の一致をレビューして履歴管理の開始点を確定します。未管理の `State/State.lean` だけがあるコミットは親版を特定できないため、`check --base` の比較元にできません。初版の登録は履歴比較を必須にする前に独立した変更として取り込み、その確定コミット以降を CI の比較元にします。既存データの解釈を変える変更は手順 4 からの別の PR に分けます。

## 1. 練習用プロジェクトを作る

`pdd` の親ディレクトリから PowerShell 7 で実行します。
既存のアプリに組み込む場合は、下の [アプリへの接続](#アプリへの接続) も先に確認してください。

```powershell
New-Item -ItemType Directory state-lab
Set-Location state-lab
New-Item -ItemType Directory state, Counter
Copy-Item ../pdd/pdd-core/lean-toolchain .
git init -b main
```

`lakefile.lean` に以下を保存します。状態履歴の確認だけなら `pdd_core` だけを使えます。

```lean
import Lake
open Lake DSL

package state_lab where

require pdd_core from "../pdd/pdd-core"

lean_lib state where
  globs := #[.submodules `state]

lean_lib Counter where
  globs := #[.submodules `Counter]
```

`.gitignore` に `/.lake/` を書き、`.gitattributes` を次のようにします。状態版はファイルのハッシュを記録するので、改行を LF に揃えます。

```text
state/** text eol=lf
Counter/Current.lean text eol=lf
```

## 2. アプリのどこで状態を使うかを登録する

`state/config.json` を作ります。

```json
{
  "currentModule": "Counter.Current",
  "currentNamespace": "Counter",
  "bindings": [
    { "module": "Counter.Spec", "name": "Counter.initial",
      "argument": 0, "parameters": [], "target": "surface" }
  ]
}
```

`Counter.Current` は CLI が生成する現行版の別名の置き場です。`state/` の外に置きます。
`bindings` には、現行の状態型を使うべき公開仕様を少なくとも1つ登録します。
ここでは後で書く `Counter.initial` の先頭の引数を検査します。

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
lake exe pdd_core/PddHistoryTool spec next --node S_A
```

生成された `state/S_A/State.lean` を次の内容にします。初版には親からの移行関係はありません。

```lean
namespace state.S_A

structure SurfaceState where
  value : Nat

abbrev DurableSurfaceState := SurfaceState
def durableSurfaceState (s : SurfaceState) := s

end state.S_A
```

この例では表層状態全体を保存します。一時的な値も仕様に含める場合は、残すべき部分を `DurableSurfaceState` として定義し、`durableSurfaceState` で取り出します。

```powershell
lake exe pdd_core/PddHistoryTool spec seal
```

`state/S_A/node.json`、`state/head.json`、`Counter/Current.lean` が生成されます。これらは直接編集しません。
次に `Counter/Spec.lean` を作ります。アプリ側は `Counter.Current` を import して、現行版の型を使います。

```lean
import Counter.Current

namespace Counter

def initial (s : SurfaceState) : Prop := s.value = 0

end Counter
```

```powershell
lake exe pdd_core/PddHistoryTool spec check
git add .gitignore .gitattributes lean-toolchain lakefile.lean lake-manifest.json Counter state
git commit -m "Define initial counter state"
```

成功すると `verified 1 state nodes at S_A` とハッシュが表示されます。ここで初版のコミットができました。

## 4. 次版にラベルを追加する

```powershell
lake exe pdd_core/PddHistoryTool spec next --node S_B
```

説明のため版名を指定しています。通常は `--node` を省略すると一意な名前が生成されます。親には `state/head.json` の版が使われます。

`state/S_B/State.lean` を編集します。

```lean
import state.S_A.State

namespace state.S_B

structure SurfaceState where
  value : Nat
  label : String

abbrev DurableSurfaceState := SurfaceState
def durableSurfaceState (s : SurfaceState) := s

end state.S_B
```

`state/S_B/FromParent.lean` には、移行前後の状態が満たす条件を記述します。

```lean
import state.S_B.State

namespace state.S_B

def migrate (before : state.S_A.SurfaceState) (after : SurfaceState) : Prop :=
  after.value = before.value ∧ after.label = ""

end state.S_B
```

```powershell
lake exe pdd_core/PddHistoryTool spec seal
lake exe pdd_core/PddHistoryTool spec check --base HEAD
git status --short
```

`verified 2 state nodes at S_B` と表示されれば、移行関係と型の検査が完了しています。
`state/S_B/` が追加され、`state/head.json` と `Counter/Current.lean` が更新されます。`S_A` は残したままです。
この時点の `HEAD` は初版です。PR で検査するときは、`--base` にマージ先のコミットを渡します。

```powershell
git add state Counter/Current.lean
git commit -m "Preserve the count and initialize labels"
```

## アプリへの接続

1. 既存の `lakefile.lean` に `lean_lib state` を追加します。`Counter` の部分はアプリのライブラリを使います。履歴付きリリースでは `ReleaseHistory` も登録します。依存設定は [永続化の実装](persistence.md) に従います。
2. アプリの状態を定義し、HTTP の操作前後や CLI の事前・事後条件で使う状態型を `bindings` に登録します。[TODO の登録例](https://github.com/White-Green/pdd-todo-sample/blob/main/state/config.json) では HTTP と CLI の両方を検査します。管理したい状態型とその構成要素は `state/` の版内に置き、過去の版や許可された標準定義を参照します。
3. `currentModule` を例えば `App.Generated.CurrentSurface` にする場合は、生成器にも同じファイルを登録します。`Project.core.generatedFiles` の中で `PddCore.StateHistory.readConfig`、`readChain` で現行ノードを取得し、`leanPath cfg.currentModule` と `aliasSource cfg node` を戻り値に加えます。封印済みの状態モジュールをソース規則の許可 import に加えます。[TODO の Tooling 設定](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/Tooling/Main.lean) の `coreContribution` と `main` が実例です。
4. `seal` 後に `lake run pdd.generate` でアプリの契約も再生成し、`lake run pdd.spec check` と `lake run pdd.check --no-llm` を実行します。`pdd_core` が提供する `lake run pdd.spec` は `lake exe pdd_core/PddHistoryTool spec` の短縮用スクリプトです。
5. 状態変更のたびに手順 4 の新しい版を追加します。出荷までに複数回変更した場合でも、移行関係は直前の状態版との間に書きます。リリース準備時にその間の関係を順に合成します。

## 検査で分かること

- `seal` は状態型と射影の定義、参照先、親子の型に合う `migrate`、公開名を検査します。`spec check` は確定済み履歴・現行の別名・登録した引数型を検査します。`--base` 付きでは親の連続性、既存の登録を外していないことも確認します。
- `migrate` に `True` と書いても、型だけでは値の保存を要求できません。例なら「移行後の値が変わっても条件を満たしてしまわないか」を人が確認します。SQL や移行プログラムがその関係を満たすことは、リリース時の証明で検査します。
- 下書きの作成中に中断した場合は `spec next` を再実行できます。確定前の編集は残ります。確定済み版の内容を修正するとハッシュが合わなくなるため、次の状態版で変更します。

[状態履歴 CLI](../pdd-core/PddCore/StateHistory.lean) · [検査の実装](../pdd-core/PddCore/SemanticHistory.lean) · [リリース準備へ進む](releases.md)
