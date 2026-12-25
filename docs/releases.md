# 初回配布とリリース時の移行

[開発ガイド](README.md) / リリース

[状態履歴](history.md) は人が承認した表層状態の変化を、リリース履歴は出荷する実装とその実行方法を記録します。稼働版が `S_A` で、`main` にはすでに `S_B` と `S_C` が入っていても、1回の配布で `S_A` から `S_C` に移行できます。

| 場面 | 作業 |
|---|---|
| 旧版のない新規アプリ | 初版の実装・証明・状態版と、次回の保存に必要な設定を登録する |
| 保存済みの旧版を履歴管理に取り込む | 条件が合う場合に `release adopt` を一度実行する |
| 稼働版を更新する | 更新元と承認済み仕様の2コミットを指定し、`release prepare` で旧実装を保存する |

以下はアプリのルートで実行します。`pdd_core` が提供する `lake run pdd.release` は `lake exe pdd_core/PddHistoryTool release` の短縮用スクリプトです。`prepare` はローカルの Git コミットを作ります。DB の内容や稼働中のプロセスには触れません。

## 1. 初回配布の前に登録するもの

HTTP 雛形に、アプリ固有の実行モデル、状態の観測方法、移行処理と証明を [永続化の実装](persistence.md) に沿って追加します。最小構成は [初版から次の版を準備するテスト](../pdd-core/tests/PrepareWorkflow.lean) の `setup` と `suite`、実際の構成は [TODO の release.config.json](https://github.com/White-Green/pdd-todo-sample/blob/main/release.config.json) で確認できます。

### 依存とファイルの配置

- アプリと `pdd` を隣に置き、`require pdd_toolkit from "../pdd"` を使います。Lake の依存変更時は `lake update` を実行し、`lake-manifest.json` をコミットします。準備時はオフラインで作業するため、両版の依存コミットとビルドに必要なツールを先に用意します。
- `State/` または `state/` の初版を [確定](history.md) します。アーカイブ内の改行変換を防ぐため、[TODO の .gitattributes](https://github.com/White-Green/pdd-todo-sample/blob/main/.gitattributes) の `releases/*/** -text` と `ReleaseHistory/** text eol=lf` を参考にします。
- `AppHttp` の例では、`ReleaseHistory/Current/AppHttp.lean` を作り、`import Entrypoint.Http` と末尾改行だけを置きます。`lakefile.lean` では `lean_lib App` の `globs` に `` .submodules `Entrypoint `` を含め、次のライブラリを追加して既存の `AppHttp` 定義を置き換えます。更新時は CLI が参照先を版付きモジュールへ切り替えます。

```lean
lean_lib ReleaseHistory where
  globs := #[.submodules `ReleaseHistory]

@[default_target]
lean_exe AppHttp where
  root := `ReleaseHistory.Current.AppHttp
```

### release.config.json

アプリのルートに置きます。以下は [設定の読み込み](../pdd-core/PddCore/ReleasePreparation/Plan.lean) と [版の生成処理](../pdd-core/PddCore/ReleasePreparation/Edition.lean) を読むための対応表です。

| 項目 | 登録するもの |
|---|---|
| `specInputs` | 採用する仕様のパス。例は `["api", "Config", "Spec", "State", "Entrypoint"]`。状態ディレクトリは実際の名前で指定する。従来の形式では `state` |
| `projectTool`・`relationModule` | 生成器を呼ぶ実行対象（通常 `PddProjectTool`）と移行関係の合成先（例 `ReleaseHistory.Relation`） |
| `dependencies` | 隣接リポジトリの `path` と完全な `commit`、または開発用の `sha256`。同じ依存に両方は指定できない |
| `parents`・`history` | 旧版の保存が初めてなら `parents: []`。`history.roots` に保存すべき宣言を登録する。別ファイルで管理するときは `history` の代わりに `historyRegistration` でパスを指定する |
| `binding` | `world`、移行元・先の観測述語 `source`・`target`、実行関係 `semantics`、移行処理 `program`、証明 `proof`、呼び出す入口 `drivers`。宣言は `module` と `name` の組で指定する |
| `editableModules`・`edition` | LLM が編集可能な実装・証明のモジュール。編集を許す場合は `edition` に版ごとに分離する `localRoots`・`generatedRoots`、検査対象 `verificationModules`、配布対象 `executables`、必要なら `testModules` を指定する |
| `rollover` | 旧版と新版が混在する場合の呼び出し先、初期の旧版、保存先、実行履歴の引き継ぎ。`binding.route.input` を使ってローリング更新する場合は `continuity` で引き継ぎの証明も登録する |
| `deployment` | 配布記録と稼働環境を照合する場合の役割とフェーズ |

`binding.target` は編集対象の外に置きます。SQLite の物理配置や移行の実装は、その観測条件を満たす範囲で変更できます。

`State/State.lean` を使う場合、`edition.localRoots` には現行版の別名を持つ `State.Current` を含めます。`State.archive` の型は版名をすでに持つため、`State` 全体をリリースごとに複製する指定はできません。

HTTP 雛形では、`PddHttp.include_openapi_spec` を書いた `Spec/Spec.lean` で `PddHttpProfile.Include` を直接 import します。`edition.localRoots` には `Config`、`Spec`、`LLMGenerated`、`Entrypoint` も含めます。`specInputs` にそのソースと YAML、設定を登録してください。`prepare` は各コミットの入力からコマンドを展開し、版付きモジュールに生成した Lean の定義と `PddHttpProfile.IncludedRuntime` の import を保存します。過去の版の検査で現行 YAML を読む必要がなくなります。

`dependencies` には `git -C ../pdd rev-parse HEAD` で得た完全な ID を使います。TODO サンプルのように作業ツリーを使う場合は `lake exe pdd_core/PddHistoryTool release pin-dependency ../pdd` でハッシュを計算します。Git が無視していないファイルは文書も含めて対象です。CI で値を取り直して上書きすると、承認した依存との不一致を見落とします。

## 2. 初版を確定する

**新規アプリ**には、まだ保存する旧実装がありません。`Config/PddConfig.lean` の `history` は `.state` にします。`.releases` は `release.lock` を使って `release check-local` を実行するため、初回の `prepare` でロックを作る版から指定します。`PddHttp.project` を使う場合は `rollover.service` とストレージの契約を登録してください。

```powershell
lake run pdd.spec check
lake run pdd.check
lake build
lake test
```

初版の実装、仕様、証明、状態履歴、生成物、設定と実行入口をレビューしてコミットします。初版を配布する場合は、そのコミットを `release` の起点として記録します。最初の更新から `prepare` と `release check` を使います。CI では [`lake exe pdd.ci spec --git` と `lake exe pdd.ci release --git`](ci.md#履歴を使うアプリ) に `--history` を付け、履歴を検査します。

**既存アーカイブを引き継ぐ場合**は、初期状態版に `origin.json` を含めて確定し、保存済みの `releases/<版>/release.json` と参照モジュールのハッシュを照合します。`lake exe pdd_core/PddHistoryTool release adopt` で初期の移行関係と `release.lock` を作り、`release check-adoption` で再検査します。TODO にはこの [初期登録](https://github.com/White-Green/pdd-todo-sample/blob/main/release.lock) がすでに入っています。

## 3. 更新元と採用する仕様を固定する

[仕様変更](changes.md) をマージ済みで、アプリの作業ツリーがクリーンであることを確認します。次の例は [実装依頼](ci.md) で作った軽量タグを使います。`git rev-parse --is-shallow-repository` が `true` の場合は先に `git fetch --unshallow` を実行します。

```powershell
git fetch origin --tags
$B = git rev-parse --verify origin/release
if ($LASTEXITCODE -ne 0) { throw '更新元の release がありません' }
$S = git rev-parse --verify "refs/tags/pdd/request/$B^{commit}"
if ($LASTEXITCODE -ne 0) { throw 'この更新元の実装依頼がありません' }
git merge-base --is-ancestor $S origin/main
if ($LASTEXITCODE -ne 0) { throw '採用する仕様が main の履歴にありません' }
git switch -c "impl/$B" $B
if ($LASTEXITCODE -ne 0) { throw '実装用ブランチの作成に失敗しました' }
lake exe pdd_core/PddHistoryTool release prepare --base $B --spec $S
```

手動で試す場合は `$B` と `$S` に更新元と承認済み仕様の完全なコミット ID を直接指定できます。`prepare` はこの2つを入力にします。[GitHub Actions の例](examples/pdd-verify.yml) では、workflow が依頼タグを確認してから `--spec` に承認済み仕様の ID を渡します。

**取り込むのは登録した入力です。** `specInputs` のほか、`lean-toolchain`、`lake-manifest.json`、`release.config.json` の `dependencies` の変更を扱います。`specInputs` にない `lakefile.lean` や検査用ツール、その他の設定の変更は自動では反映されません。必要な変更を先に更新元にも反映し、レビューしておきます。

## 4. 準備された版を実装し、証明する

`prepare` は旧実装とその履歴を保存し、承認した仕様と生成物を取り込んだコミットを作ります。`git show --stat HEAD` と `release.lock` を確認します。

| パス | 役割 |
|---|---|
| `releases/vYYYYMMDDHHmmSSZ-…/` | 旧実装と仕様、証明などの保存済みソースとマニフェスト |
| `release.lock` | 更新元、仕様コミット、状態の経路、依存、保存した旧版、新しい `edition` |
| `ReleaseHistory/E_…/` | 今回の版。ここにある `editableModules` の Lean ファイルを編集する |
| `ReleaseHistory/Current/` | 出荷対象とテストが参照する版を選ぶ入口 |

`release.lock` の `historyPins.history` は、保存した更新元から親をたどった全履歴を古い順に並べたものです。各要素に版名、マニフェストの SHA-256、保存日時を記録します。`historyPins.asOf` は更新元を保存した UTC 日時で、互換性のサポート期間を再検査する際もこの時点を使います。検査では保存済みマニフェストと親のハッシュから一覧を再構成します。初期登録用の `adoption` ロックにはこの一覧がないため、互換性を参照する移行処理は最初の `prepare` 以降に使います。

旧版を含め、履歴中のいずれかの `release.json` に `archivedAt` がないと、互換性の自動判定はその版名とファイルを示して停止します。元の保存日時と出所を検証できるアーカイブがあるか確認してください。後継版の日時を代用したり、保存済みのマニフェストを書き換えたりしないでください。

`S_A → S_B → S_C` なら生成される関係は `∃ b, migrateAB a b ∧ migrateBC b c` と同じ意味です。中間版を稼働させる必要はありません。状態版が同じなら関係は等値です。

証明する内容は、旧状態を観測できる更新元で登録した移行処理を実行したとき、更新後の世界から新状態を観測でき、かつ旧状態と新状態がこの関係を満たすことです。[生成する定理の型](../pdd-core/PddCore/ReleasePreparation/Plan.lean) と [TODO の証明](https://github.com/White-Green/pdd-todo-sample/blob/main/PddTodo/LLMGenerated/Proof/Deployment.lean) が対応します。

```powershell
$edition = (Get-Content -Raw release.lock | ConvertFrom-Json).edition.Replace('.', '/')
$edition
```

表示されたディレクトリ内の `Impl` や `Proof` など、登録した範囲を編集した後で実行します。

```powershell
lake exe pdd_core/PddHistoryTool release check-local
git status --short
git add -- $edition
git diff --cached --stat
git commit -m "Implement and prove the prepared release"
lake exe pdd_core/PddHistoryTool release check --base $B --spec $S
lake run pdd.check
lake build
lake test
```

`check-local` は編集中の確認用です。`check` はコミット済みの `HEAD` が対象です。元の2コミットから準備結果を再構築し、保護された入力や旧版の差し替えを検出します。更新元が進んだ場合は新しい更新元から準備し直します。

## 5. 配布先で照合する

マージ後の `release` を再検査し、その実行でビルドした成果物を使います。`release record-build` でコミットと成果物のハッシュを記録し、`release check-environment` に配布記録と、実際に動いているプロセスの観測値を渡します。

TODO の例は旧版のみ、旧版と橋渡し版、移行中、橋渡し版と新版、新版のみの順です。どの段階でどの役割を許すかはアプリごとに決めます。移行用の単発コマンドの終了結果と DB 形式も確認してください。

[配布記録と照合コマンド](https://github.com/White-Green/pdd-todo-sample/blob/main/state/README.md#配布時の照合) · [TODO のローリング更新手順](https://github.com/White-Green/pdd-todo-sample/blob/main/README.md#running-a-rolling-upgrade)
