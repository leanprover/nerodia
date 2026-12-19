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
import all Nerodia.Data.PyByteArray.Type
import all Nerodia.Data.PyBuffer.Type
import all Nerodia.Data.PyByteArray.Basic
import all Nerodia.Data.Codec.Encoding
import all Nerodia.Data.Codec.Errors
import all Nerodia.Data.PyStr.Type
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyByteArray" =>
%%%
tag := "PyByteArray"
%%%

{docstring Nerodia.PyByteArray}
{docstring Nerodia.Typing.bytearray}
{docstring Nerodia.mkPyByteArray}

{docstring Nerodia.PyByteArray.getByteArray}
{docstring Nerodia.PyByteArray.getSize}
{docstring Nerodia.PyByteArray.getUSize}
{docstring Nerodia.PyByteArray.concat}
{docstring Nerodia.PyByteArray.decode}
{docstring Nerodia.PyByteArray.decodeUTF8}
