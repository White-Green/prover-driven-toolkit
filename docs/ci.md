# GitHub Actions で仕様と実装を検査する

[開発ガイド](README.md) / CI

人が `main` で仕様を決め、LLM が `release` から分岐して実装と証明を更新します。
**仕様を承認する回数と、実装を出荷する回数は独立です。** 例えば仕様 PR を3件マージした時点で1回だけ実装を依頼できます。作業中の4件目は次の依頼に回せます。

[検査用 workflow](examples/pdd-verify.yml) と [実装依頼用 workflow](examples/pdd-request.yml) は
[状態を持たない HTTP 雛形](../pdd-http/templates/http) 用です。
検査はアプリの workflow から、固定した toolkit の [PddCi](../pdd-core/PddCore/Ci.lean) を直接呼びます。
LLM の起動、自動マージ、本番配布は接続先と権限設定が必要なため、ここでは接続方法を示します。
[履歴を使うアプリ](#履歴を使うアプリ) では差分の判定と依存の取得方法も変わります。

## コミットを直接指定する

[ディレクトリ別の HTTP プロジェクト](http-spec.md) は GitHub のイベント形式に依存しません。
信頼するジョブで比較元、承認済み仕様、検査対象の完全なコミット ID を決めます。
履歴を省略せずに取得し、検査対象を `app/` に checkout して、固定した toolkit の `pdd/pdd-core/` から該当する方を実行します。

```sh
lake exe pdd.ci spec --git --app ../../app --base "$BASE" --candidate "$CANDIDATE"
lake exe pdd.ci release --git --app ../../app --base "$BASE" --spec "$APPROVED" --candidate "$CANDIDATE"
```

仕様 PR では比較元から `LLMGenerated/` を変更できません。リリース PR では承認済み仕様との相違をこのディレクトリの通常の Lean ファイルに限定します。
名前を変えた場合は両方に `--editable-dir` を指定します。状態のあるプロジェクトでは `State/` の履歴も比較元と照合します。
リリースの準備を登録したプロジェクトでは、両方に `--history` を付けます。リリース PR で新しいアーカイブや移行関係の再構築を検査するためです。
この場合、実装の変更範囲は登録済みのリリース設定で決めます。

`--spec` は検査する実装の作者が自由に指定できないようにします。承認元の判定は呼び出し側の責任です。
候補側の Lake を起動する前に差分を検査するため、検査コマンド自体は候補から独立した checkout で実行してください。
仕様検査では `pdd.check --no-llm`、リリース検査では `pdd.check`、ビルド、`lake test` まで実行します。

## 利用側の workflow に書く処理

`app/` にアプリ、`pdd/` にレビュー済みの toolkit を配置し、Lean が使える状態で次の1ステップを実行します。
[検査用の YAML 全体](examples/pdd-verify.yml) には checkout と Lean のセットアップも含めています。

```yaml
- working-directory: pdd/pdd-core
  run: lake exe PddCi ../../app github --editable App/Impl.lean App/Proof.lean
```

`--editable` には、LLM に変更を許可する Lean ファイルをアプリのルートからの相対パスで列挙します。雛形の [ソースの区分](../pdd-http/templates/http/App/Tooling/Main.lean) と揃えます。アプリの設定を実行する前に変更範囲を判定できるよう、許可リストは workflow 側で指定します。履歴管理を使う場合は `--editable` とファイル名を `--history` に置き換えます。

`github` は [GitHub Actions の環境変数](https://docs.github.com/en/actions/reference/workflows-and-actions/variables) と `GITHUB_EVENT_PATH` の JSON から検査するコミットを決めます。手元では同じ CLI にコミットを直接渡せます。いずれもアプリは検査対象を checkout した状態で、未コミットの変更がないことが必要です。

```bash
# pdd/pdd-core で実行。A, B, H, M は完全なコミット ID
lake exe PddCi ../../app spec "$A" "$M" --editable App/Impl.lean App/Proof.lean
lake exe PddCi ../../app release "$B" "$H" --editable App/Impl.lean App/Proof.lean
```

`release` は手元でも依頼タグと `origin/main` を照合します。作業中の確認はアプリで `lake run pdd.check` を実行します。

## どのコミットを検査するか

| 契機 | 検査対象 | 成功の条件 |
|---|---|---|
| `main` 向け PR | マージ先 `A` とマージ予定のコミット `M` | 実装・証明に変更がなく、生成物が最新で `lake run pdd.check --no-llm` が通る |
| `main` で `Request PDD implementation` を手動実行 | 現在の `release` の先頭 `B` と承認済み `main` の先頭 `S` | 専用の権限で軽量タグ `pdd/request/<B>` を `S` に作成できた |
| `release` 向け PR | PR の先頭 `H` | `B` を含み、タグの指す `S` が `main` の履歴にあり、許可した2ファイル以外は `S` と同一。さらに全体検査・ビルド・HTTP 起動試験に成功 |
| `release` へのマージ | push 前の `B` とマージ後の `T` | `H` と同じ条件を `T` で再検査。配布する場合はこの実行で作ったものだけを使う |

`main` の PR では [GitHub の仮マージコミット](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request) を検査します。`release` の PR では実装者が準備したコミットそのものを検査するため `pull_request.head.sha` を取得します。どちらもマージ先の更新時に再検査を必須にします。

例えば `GET /health` を 204 から 200 に変更したとき、`main` の検査では旧実装のままで構いません。`release` の検査では `App.accepted` と `App.serve` を含む証明と公理の監査まで行います。`lake build` と `lake test` でサーバーを起動し、実際の `/health` に接続し、2xx を確認します。正確なステータスは仕様と証明で検査します。経路や成功条件が違うアプリでは [起動試験](../pdd-http/templates/http/tests/Http.lean) も合わせてください。

## 初回の設定

1. アプリ側で [セットアップと全体検査](getting-started.md) を済ませます。`lakefile.lean` の依存先を `../pdd/pdd-http` とし、`lean-toolchain`、`lake-manifest.json`、`App/Generated/` と初期の実装・証明を追跡します。生成物は LF で保存します。CI では `lake update` や `pdd.generate` を先に実行せず、コミットした内容を検査します。
2. アプリの `.github/workflows/` に [pdd-verify.yml](examples/pdd-verify.yml) と [pdd-request.yml](examples/pdd-request.yml) を置きます。`init` は workflow を配置しません。
3. `pdd-verify.yml` の2回目の checkout は toolkit を配置するためのものです。すでに同じ配置で依存を取得している場合はその手順を使えます。例のまま使う場合は `PDD_TOOLKIT_COMMIT` をレビュー済みの40桁のコミット ID に置き換えます。アプリ側の履歴と依頼タグの取得には `fetch-depth: 0` が必要です。
4. `main` を既定ブランチにし、検査済みの同一コミットから `main` と `release` を開始します。初回のブランチ作成は Actions を有効にする前に済ませます。更新元のない push は検査を通りません。
5. 下記の保護設定を行い、まずは自動マージと配布を無効にして1往復を確認します。両ブランチに同じ検査設定を導入してから通常運用に入ります。

### toolkit の取得方法

- 例の2回目の checkout では公開リポジトリ [White-Green/prover-driven-toolkit](https://github.com/White-Green/prover-driven-toolkit) を `pdd/` に取得します。`PDD_TOOLKIT_COMMIT` にはこのリポジトリのレビュー済みコミットを指定します。
- [別の非公開リポジトリの checkout](https://github.com/actions/checkout#checkout-multiple-repos-private) には専用の認証が必要です。PR にその秘密を渡せない環境では、保護された準備処理で依存を供給します。検査用 CLI はその固定した版から起動し、アプリの Lake 設定を読む前に Git の検査を行います。

### 権限とマージ条件

- `main` と `release` は直接更新・強制更新・削除を禁止し、[ルールセット](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets) で PR、必須チェック `PDD verification`、マージ先が最新であることを要求します。例は同じリポジトリからの PR と通常のマージコミットを前提にします。マージキューを使う場合は `merge_group` の取得先と比較基点を別途定めます。
- `main` は人のレビューを必須とし、追加コミット時に再承認を求めます。特に `.github/`、Lake 設定、ツールチェーン、`App/Tooling/`、`App/Contract.lean`、`App/Service.lean` は、検査条件や実行の入口を決めるため担当者を指定します。workflow 自体の変更を含むリリースは人が準備します。
- [Environment](https://docs.github.com/en/actions/reference/workflows-and-actions/deployments-and-environments) `pdd-request` を保護し、実行元を `main` だけに制限します。ここだけに対象リポジトリの Contents 書き込み権限を持つ専用アカウントの `PDD_REQUEST_TOKEN` を置きます。タグ `pdd/request/*` の作成はその主体に限り、更新・削除の禁止は別ルールにして作成者にも適用します。ほかの保護ブランチのバイパス権は与えません。これらを強制できない環境では、管理者が保護された別の仕組みで依頼を登録し、自動マージは見送ります。
- 検査ジョブは毎回新しい GitHub ホストランナーで、`contents: read`、`persist-credentials: false`、秘密情報なしで実行します。PR と配布で書き込み可能なキャッシュを共有しません。`pull_request_target` で PR の Lean や Lake スクリプトを実行しません。依頼用ジョブはアプリを取得せず、Git の参照だけを操作します。
- **自動マージを有効にする前に、PR の作者が合否判定を変更できないようにします。** 同名のチェックが成功しただけでは、PR で workflow を書き換えた場合を区別できません。例えば別の保護リポジトリから強制する必須 workflow、または独立した GitHub App で `B/S/H` と固定された検査の成功を確認し、その結果を必須にします。LLM の出力を受け取る仲介側でも許可ファイルだけを採用し、LLM に workflow 更新・タグ操作・承認・配布の権限を渡しません。

## 1回の仕様変更を配布まで進める

### 人が仕様を承認して実装を依頼する

1. `main` から分岐し、仕様と `lake run pdd.generate` の生成物を PR に含めます。検査後、人がレビューしてマージします。ここでは実装ジョブもリリースの保存も走りません。
2. 出荷したい時点で Actions の `Request PDD implementation` を `main` で実行します。登録時に `main` が進んでいれば依頼は失敗します。先頭を確認して再実行します。成功時は実行のサマリーに `B` と `S` が残ります。
3. 同じ `B` への二重登録は失敗します。実装をやり直すときは同じ依頼を使います。仕様を撤回するときは旧 PR と自動マージを停止し、管理者の記録を残して依頼を失効させます。タグを付け替えて既存の緑のチェックを再利用しないでください。新しい依頼では新しい PR と検査が必要です。

### LLM が実装と証明を更新する

以下の `git restore` は `--editable` を使う HTTP 雛形用です。`--history` の場合は [リリース準備](releases.md#3-更新元と採用する仕様を固定する) から進めてください。

依頼の成功を確認した仲介サービスが `B` と `S` を読み、隔離した作業領域を用意します。
手動で試す場合も、以下は**未保存の変更がない使い捨ての新規クローン**で、リポジトリのルートから実行します。`git restore` は作業ツリーとインデックスを置き換えます。

```bash
set -euo pipefail
git fetch origin --tags
B=$(git rev-parse refs/remotes/origin/release)
S=$(git rev-parse --verify "refs/tags/pdd/request/$B^{commit}")
git merge-base --is-ancestor "$S" refs/remotes/origin/main
git switch -c "impl/$B" "$B"
git restore --source="$S" --staged --worktree -- .
git restore --source="$B" --staged --worktree -- App/Impl.lean App/Proof.lean
```

`main` に残る初期実装が最新とは限らないため、`B` の実装・証明を出発点にします。
LLM は `App/Impl.lean` と `App/Proof.lean` を更新し、`lake run pdd.check` と `lake build AppHttp` を通します。
仲介サービスは変更をコミットして `release` 向け PR を作成します。PR 本文には `B`、`S` と依頼の実行 URL を残し、検査では [Git ツリーと保護タグ](../pdd-core/PddCore/Ci.lean) を参照します。更新元が進んでいたら古い依頼を停止し、新しい更新元から準備し直します。

### マージ後に配布する

`pdd-verify.yml` の `push` 時だけ、検査に成功した `verify` に続けて次の処理を接続します。

1. 読み取り専用のビルド側で `.lake/build/bin/AppHttp` を実行権限ごと固め、`B/S/T`、toolkit のコミット、成果物の SHA-256、実行 ID を関連付けます。PR の成果物は使いません。
2. 独立した配布ジョブで `needs: verify`、`if: github.event_name == 'push' && github.ref == 'refs/heads/release'`、保護された `production` Environment を要求します。配布資格情報はこのジョブだけに付与します。承認した実行の成果物とハッシュを照合し、配布先で再ビルドしません。
3. 同一環境への更新は直列化し、進行中の配布をキャンセルしません。実際の稼働版が `B` であることを配布直前に確認し、配布後は `T` と疎通結果を記録します。順序を Actions の待ち行列だけに任せず、未配布の版が残る間は次の `release` マージを止めます。失敗時は現在の稼働状態を確認して同じ配布記録から再開します。

## 履歴を使うアプリ

TODO サンプルでは上の2ファイル判定を使うと、正当なアーカイブや移行証明の変更まで拒否します。依頼の `B/S` は共通にし、`PddCi` に履歴の検査を指定します。

```yaml
- working-directory: pdd/pdd-core
  run: lake exe PddCi ../../app github --history
```

[状態の初版](history.md) と [初回配布の設定](releases.md) ができてから使います。
`--history` の仕様 PR は状態履歴を検査し、`--editable` のファイル差分制限は適用しません。実装・証明の変更を仕様 PR でも禁止する運用では、別途レビューまたはパス制限を設けます。

`PddCi` は仕様 PR と実装 PR に応じて以下の検査を選択します。実装の準備と配布は別の段階で実行します。

| 段階 | TODO サンプルで行う処理 |
|---|---|
| 仕様を書く | 表層状態を変えるごとに `lake run pdd.spec next`、`State.lean` と `FromParent.lean` の `migrate` を編集、`lake run pdd.spec seal`。その後 `lake run pdd.generate` |
| `main` 向け PR | マージ予定のツリーで `lake run pdd.spec check --base "$A"` と `lake run pdd.check --no-llm`。親が進んだら新しい親との移行関係を再レビュー |
| 実装の準備 | `B` から切ったクリーンなブランチで `lake run pdd.release prepare --base "$B" --spec "$S"`。旧版を保存して仕様を取り込む準備コミットができる。LLM は `ReleaseHistory/E_…/PddTodo/` の `Impl` と `Proofs` を編集 |
| 実装 PR・マージ後 | `H` と `T` のそれぞれで `lake run pdd.release check --base "$B" --spec "$S"` を実行。続けて `lake run pdd.check`、`lake build`、`lake test`。`check-local` は手元での確認用 |
| 配布 | `T` で `lake run pdd.release record-build` の結果を保存し、実際の各フェーズで `lake run pdd.release check-environment` に配布記録と独立に取得した観測結果を渡す |

この運用では、以下の条件も満たします。

- `prepare` にはコミットを作れる作業ブランチと Git の作成者名・メールアドレスが必要です。仕様入力は `release.config.json` の `specInputs` に従います。TODO では `api`、`state`、`PddTodo/Spec` です。複数の状態版を通る場合はその間の移行関係を合成します。旧実装を保存する回数は実装依頼の単位で決まります。
- アプリの全履歴に加え、隣接する `../pdd` で更新元・更新先双方の依存コミットを参照できるようにします。`dependencies` は配布用の `commit` で固定し、Lake の Git 依存も両版分を用意します。例の2回目の checkout にも `fetch-depth: 0` を追加してください。依存を準備する認証付きジョブと候補コードを評価するジョブを分離します。CI が作業ツリーの `sha256` を取り直して承認済みの値を書き換えることは禁止します。
- `PddCi` は固定した toolkit 内の `spec check` と `release check` の実装を直接呼びます。GitHub のイベントから得たコミットを基準に履歴の検査を行った後で、アプリの `pdd.check` と、実装版ではビルド・テストも実行します。履歴検査内でも生成器の実行などがあるため、検査ジョブに配布権限を渡しません。
- `original → mixed12 → migrating → mixed23 → current` の各段階で、稼働する役割とバイナリを照合します。単発処理の完了と保存状態も別途確認します。途中失敗からの再実行や切り戻しは、移行の進行状況と証明された手順に従います。
