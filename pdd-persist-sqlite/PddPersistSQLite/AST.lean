import SQLiteFormal.Semantics

namespace PddPersistSQLite

/-
The persistence adapter owns the public SQLite vocabulary used by applications.
These aliases keep sqlite-formal as an implementation/formalization dependency
instead of requiring every application to depend on it directly.
-/
abbrev TableName := SQLiteFormal.TableName
abbrev ColumnName := SQLiteFormal.ColumnName
abbrev ParameterName := SQLiteFormal.ParameterName
abbrev TypeAffinity := SQLiteFormal.TypeAffinity
abbrev Value := SQLiteFormal.Value
abbrev UnaryOp := SQLiteFormal.UnaryOp
abbrev BinaryOp := SQLiteFormal.BinaryOp
abbrev QualifiedColumn := SQLiteFormal.QualifiedColumn
abbrev Expr := SQLiteFormal.Expr
abbrev ColumnSchema := SQLiteFormal.ColumnSchema
abbrev ForeignKey := SQLiteFormal.ForeignKey
abbrev TableSchema := SQLiteFormal.TableSchema
abbrev Schema := SQLiteFormal.Schema
abbrev OrderingTerm := SQLiteFormal.OrderingTerm
abbrev SelectStmt := SQLiteFormal.SelectStmt
abbrev InsertStmt := SQLiteFormal.InsertStmt
abbrev UpdateStmt := SQLiteFormal.UpdateStmt
abbrev DeleteStmt := SQLiteFormal.DeleteStmt
abbrev Statement := SQLiteFormal.Statement
abbrev ParameterBinding := SQLiteFormal.ParameterBinding
abbrev BoundStatement := SQLiteFormal.BoundStatement
abbrev TransactionMode := SQLiteFormal.TransactionMode

abbrev Row := SQLiteFormal.Row
abbrev TableState := SQLiteFormal.TableState
abbrev DatabaseState := SQLiteFormal.DatabaseState
abbrev StatementResult := SQLiteFormal.StatementResult
abbrev IsolationLevel := SQLiteFormal.IsolationLevel

end PddPersistSQLite
