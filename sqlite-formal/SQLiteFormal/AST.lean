import Std

namespace SQLiteFormal

abbrev TableName := String
abbrev ColumnName := String
abbrev ParameterName := String

inductive TypeAffinity where
  | integer
  | real
  | text
  | blob
  | numeric
deriving DecidableEq, Repr

instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.toList prec

inductive Value where
  | null
  | integer (value : Int)
  | real (value : Float)
  | text (value : String)
  | blob (value : ByteArray)
deriving Repr

structure Row where
  cells : List (ColumnName × Value)
deriving Repr

def Row.cell? (row : Row) (name : ColumnName) : Option Value :=
  (row.cells.find? fun cell => cell.fst == name).map Prod.snd

inductive UnaryOp where
  | not
  | negate
  | isNull
  | isNotNull
deriving DecidableEq, Repr

inductive BinaryOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | add
  | sub
  | mul
  | div
  | and
  | or
  | like
deriving DecidableEq, Repr

structure QualifiedColumn where
  table : Option TableName := none
  column : ColumnName
deriving DecidableEq, Repr

inductive Expr where
  | value (value : Value)
  | column (column : QualifiedColumn)
  | parameter (name : ParameterName)
  | unary (op : UnaryOp) (expr : Expr)
  | binary (op : BinaryOp) (left right : Expr)
deriving Repr

structure ColumnSchema where
  name : ColumnName
  affinity : TypeAffinity
  notNull : Bool := false
  primaryKey : Bool := false
  unique : Bool := false
  defaultValue : Option Value := none
deriving Repr

structure ForeignKey where
  columns : List ColumnName
  referencedTable : TableName
  referencedColumns : List ColumnName
deriving Repr

structure TableSchema where
  name : TableName
  columns : List ColumnSchema
  foreignKeys : List ForeignKey := []
deriving Repr

structure Schema where
  tables : List TableSchema
deriving Repr

structure OrderingTerm where
  expr : Expr
  ascending : Bool := true
deriving Repr

structure SelectStmt where
  table : TableName
  projection : List ColumnName
  whereExpr : Option Expr := none
  orderBy : List OrderingTerm := []
  limit : Option Nat := none
deriving Repr

structure InsertStmt where
  table : TableName
  values : List (ColumnName × Expr)
deriving Repr

structure UpdateStmt where
  table : TableName
  assignments : List (ColumnName × Expr)
  whereExpr : Option Expr := none
deriving Repr

structure DeleteStmt where
  table : TableName
  whereExpr : Option Expr := none
deriving Repr

inductive Statement where
  /-- Whether the main database contains any user-created schema objects. -/
  | schemaIsEmpty
  | select (stmt : SelectStmt)
  | insert (stmt : InsertStmt)
  | update (stmt : UpdateStmt)
  | delete (stmt : DeleteStmt)
  | createTable (table : TableSchema)
  | dropTable (table : TableName)
  | renameTable (source target : TableName)
deriving Repr

structure ParameterBinding where
  name : ParameterName
  value : Value
deriving Repr

structure BoundStatement where
  statement : Statement
  parameters : List ParameterBinding := []
deriving Repr

inductive TransactionMode where
  | deferred
  | immediate
  | exclusive
deriving DecidableEq, Repr

structure TransactionProgram where
  mode : TransactionMode := .deferred
  statements : List BoundStatement
deriving Repr

end SQLiteFormal
