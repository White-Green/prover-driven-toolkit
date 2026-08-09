import Lake
open Lake DSL

package pdd_persist_sqlite where

require pdd_persist from "../pdd-persist"
require sqlite_formal from "../sqlite-formal"

@[default_target]
lean_lib PddPersistSQLite where
