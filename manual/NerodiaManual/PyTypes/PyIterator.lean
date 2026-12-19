/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
import all Init.Prelude
public import VersoManual
import all Nerodia.Control.PyIO.Basic
import all Nerodia.Data.PyIterator.Type
import all Nerodia.Data.PyIterator.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyIterator" =>
%%%
tag := "PyIterator"
%%%

{docstring Nerodia.PyIterator}
{docstring Nerodia.Typing.iterator}
{docstring Nerodia.PyObject.getPyIterator?}
{docstring Nerodia.PyIterator.next?}
