/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
import all Init.Prelude
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Control.PyIO.Basic
import all Nerodia.Data.PyDict.Type
import all Nerodia.Data.PyDict.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.PyList.Type
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyDict" =>
%%%
tag := "PyDict"
%%%

{docstring Nerodia.PyDict}
{docstring Nerodia.Typing.dict}

{docstring Nerodia.PyDict.new}
{docstring Nerodia.PyDict.getKeys}
{docstring Nerodia.PyDict.getValues}
{docstring Nerodia.PyDict.getItems}
{docstring Nerodia.PyDict.getSize}
{docstring Nerodia.PyDict.getUSize}
{docstring Nerodia.PyDict.getDictItem?}
{docstring Nerodia.PyDict.setDictItem}
{docstring Nerodia.PyDict.delDictItem}
{docstring Nerodia.PyDict.clear}
