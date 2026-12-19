/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/
module
import all Init.Prelude
import all Init.Data.UInt.BasicAux
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Data.PyTuple.Type
import all Nerodia.Data.PyTuple.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyTuple" =>
%%%
tag := "PyTuple"
%%%

{docstring Nerodia.PyTuple}
{docstring Nerodia.Typing.tuple}
{docstring Nerodia.mkPyTuple}

{docstring Nerodia.PyTuple.toArray}
{docstring Nerodia.PyTuple.size}
{docstring Nerodia.PyTuple.usize}
{docstring Nerodia.PyTuple.get}
{docstring Nerodia.PyTuple.uget}
