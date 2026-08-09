import Lake

open Lake DSL

package pdd_toolkit where

require pdd_core from "pdd-core"
require pdd_cli from "pdd-cli"
require pdd_http from "pdd-http"
require crypto_formal from "crypto-formal"
require pdd_crypto from "pdd-crypto"
require pdd_clock from "pdd-clock"
require pdd_persist from "pdd-persist"
require sqlite_formal from "sqlite-formal"
require pdd_persist_sqlite from "pdd-persist-sqlite"
require pdd_persist_filesystem from "pdd-persist-filesystem"

@[default_target]
lean_lib PddToolkit where
