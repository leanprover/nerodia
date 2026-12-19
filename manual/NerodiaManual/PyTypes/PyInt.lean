/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/
module
import all Init.Prelude
import all Init.Data.Int.Basic
import all Init.Data.SInt.Basic
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Data.PyInt.Type
import all Nerodia.Data.PyInt.Basic
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyInt" =>
%%%
tag := "PyInt"
%%%

{docstring Nerodia.PyInt}
{docstring Nerodia.Typing.int}
{docstring Nerodia.mkPyInt}
{docstring Nerodia.PyInt.toInt}

{docstring Nerodia.mkPyNat}
{docstring Nerodia.PyInt.toNat?}

{docstring Nerodia.mkPyFin}
{docstring Nerodia.PyInt.toFin?}

{docstring Nerodia.mkPyISize}
{docstring Nerodia.PyInt.toISize?}
{docstring Nerodia.mkPyUSize}
{docstring Nerodia.PyInt.toUSize?}

{docstring Nerodia.mkPyInt64}
{docstring Nerodia.PyInt.toInt64?}
{docstring Nerodia.mkPyUInt64}
{docstring Nerodia.PyInt.toUInt64?}

{docstring Nerodia.mkPyInt32}
{docstring Nerodia.PyInt.toInt32?}
{docstring Nerodia.mkPyUInt32}
{docstring Nerodia.PyInt.toUInt32?}

{docstring Nerodia.mkPyInt16}
{docstring Nerodia.PyInt.toInt16?}
{docstring Nerodia.mkPyUInt16}
{docstring Nerodia.PyInt.toUInt16?}

{docstring Nerodia.mkPyInt8}
{docstring Nerodia.PyInt.toInt8?}
{docstring Nerodia.mkPyUInt8}
{docstring Nerodia.PyInt.toUInt8?}
