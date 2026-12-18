/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyBuffer.Type
import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The mutable Python byte array type, [{lit}`bytearray`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#bytearray
-/
public def Typing.bytearray : Typing :=
  .kind .bytearray
  deriving NonemptyPy

export Typing (bytearray)

@[inherit_doc Typing.bytearray, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.bytearray : TypeExpr :=
  ⟨"bytearray"⟩

public instance : CoeDep Typing bytearray TypeExpr := ⟨.bytearray⟩
public instance : ToTypeExpr bytearray := ⟨bytearray⟩

/-- A Python bytearray object. That is, an instance of {lit}`bytearray`. -/
public abbrev PyByteArray := PyBufferView <| Py bytearray

public instance : ViewPy bytearray PyByteArray := ⟨rfl⟩

public instance : ToPyBuffer PyByteArray where
  toPy o := private Internal.mkPyBuffer o
