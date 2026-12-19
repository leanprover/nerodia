/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/
module
import all Init.Prelude
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Data.PyStr.Type
import all Nerodia.Data.PyStr.Basic
import all Nerodia.Data.Codec.Encoding
import all Nerodia.Data.Codec.Errors
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.PyBytes.Type
import all Nerodia.Data.Typing.Raw

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyStr" =>
%%%
tag := "PyStr"
%%%

{docstring Nerodia.PyStr}
{docstring Nerodia.Typing.str}

{docstring Nerodia.mkPyStr}
{docstring Nerodia.PyStr.toString}

# Decoding from bytes
%%%
tag := "str-decode"
%%%

{docstring Nerodia.PyStr.decode}
{docstring Nerodia.PyStr.decodeUTF8}

# Encoding to bytes
%%%
tag := "str-encode"
%%%

{docstring Nerodia.PyStr.encode}
{docstring Nerodia.PyStr.encodeUTF8}
