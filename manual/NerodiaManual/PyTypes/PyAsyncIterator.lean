/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
import all Init.Prelude
public import VersoManual
import all Nerodia.Control.PyIO.Basic
import all Nerodia.Data.PyAsyncIterator.Type
import all Nerodia.Data.PyAsyncIterator.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyAsyncIterator" =>
%%%
tag := "PyAsyncIterator"
%%%

{docstring Nerodia.PyAsyncIterator}
{docstring Nerodia.Typing.asyncIterator}
{docstring Nerodia.PyObject.getPyAsyncIterator?}
