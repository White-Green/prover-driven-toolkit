# pdd-http

## HTTP サーバーを新しく作る

[開発ガイド](../docs/README.md) の [新規プロジェクトの手順](../docs/getting-started.md) に、Lake の設定、`init`、生成、検査、起動の手順があります。
[HTTP 雛形](templates/http) は `GET /health` に 204 を返します。永続化には [SQLite の動作例](../docs/sqlite-quickstart.md) と [実装ガイド](../docs/persistence.md) を参照してください。

## HTTP の仕様を変更する

[仕様と実装の更新手順](../docs/changes.md) では、OpenAPI から生成した契約と実装・証明の変更を順に追えます。
利用できる OpenAPI の範囲は [HTTP プロファイル](PddHttpProfile/README.md) にあります。

## GitHub Actions で仕様と実装を別々に検査する

[CI の設定と workflow 例](../docs/ci.md) にまとめています。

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
