/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyBuffer.Type
import Nerodia.Data.Typing.KindHint

namespace Nerodia

open Internal in
/--
The immutable Python byte array type, [{lit}`bytes`][1].

[1]: https://docs.python.org/3/library/stdtypes.html#bytes
-/
public def Typing.bytes : Typing :=
  .kind .bytes
  deriving NonemptyPy

export Typing (bytes)

@[inherit_doc Typing.bytes, inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.bytes : TypeExpr :=
  ⟨"bytes"⟩

public instance : CoeDep Typing bytes TypeExpr := ⟨.bytes⟩
public instance : ToTypeExpr bytes := ⟨bytes⟩

/-- A Python bytes object. That is, an instance of {lit}`bytes`. -/
public abbrev PyBytes := PyBufferView <| Py bytes

public instance : ViewPy bytes PyBytes := ⟨rfl⟩

public instance : ToPyBuffer PyBytes where
  toPy o := private Internal.mkPyBuffer o
