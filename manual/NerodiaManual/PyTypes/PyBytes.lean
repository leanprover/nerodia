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
import all Nerodia.Data.PyBytes.Type
import all Nerodia.Data.PyBuffer.Type
import all Nerodia.Data.PyBytes.Basic
import all Nerodia.Data.Codec.Encoding
import all Nerodia.Data.Codec.Errors
import all Nerodia.Data.PyStr.Type
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyBytes" =>
%%%
tag := "PyBytes"
%%%

{docstring Nerodia.PyBytes}
{docstring Nerodia.Typing.bytes}
{docstring Nerodia.mkPyBytes}

{docstring Nerodia.PyBytes.toByteArray}
{docstring Nerodia.PyBytes.size}
{docstring Nerodia.PyBytes.usize}
{docstring Nerodia.PyBytes.get}
{docstring Nerodia.PyBytes.uget}
{docstring Nerodia.PyBytes.decode}
{docstring Nerodia.PyBytes.decodeUTF8}
