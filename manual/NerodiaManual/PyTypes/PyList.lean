/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/
module
import all Init.Prelude
import all Init.Data.SInt.Basic
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Control.PyIO.Basic
import all Nerodia.Data.PyList.Type
import all Nerodia.Data.PyList.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyList" =>
%%%
tag := "PyList"
%%%

{docstring Nerodia.PyList}
{docstring Nerodia.Typing.list}
{docstring Nerodia.mkPyList}

{docstring Nerodia.PyList.new}
{docstring Nerodia.PyList.getArray}
{docstring Nerodia.PyList.getSize}
{docstring Nerodia.PyList.getUSize}
{docstring Nerodia.PyList.getListItem}
{docstring Nerodia.PyList.setListItem}
{docstring Nerodia.PyList.append}
{docstring Nerodia.PyList.insert}
{docstring Nerodia.PyList.sort}
{docstring Nerodia.PyList.reverse}
