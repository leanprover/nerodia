/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Typing.KindHint

namespace Nerodia

/--
The abstract base class [{lit}`Buffer`][1].

[1]: https://docs.python.org/3/library/collections.abc.html#collections.abc.Buffer
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.buffer : TypeExpr :=
  ⟨"Buffer"⟩

@[inherit_doc TypeExpr.buffer]
public def Typing.buffer : Typing :=
  Internal.typeHint .buffer
  deriving NonemptyPy

export Typing (buffer)

public instance : CoeDep Typing buffer TypeExpr := ⟨.buffer⟩
public instance : ToTypeExpr buffer := ⟨buffer⟩

/--
A weakly typed instance of [{lit}`collections.abc.Buffer`][2].

That is, a Python object which implements the [Buffer Protocol][1].

[1]: https://docs.python.org/3/c-api/buffer.html#bufferobjects
[2]: https://docs.python.org/3/library/collections.abc.html#collections.abc.Buffer
-/
public abbrev PyBuffer := Py buffer

public instance : ViewPy buffer PyBuffer := ⟨rfl⟩

/-- Shorthand for {lean}`ToPy buffer α` -/
public abbrev ToPyBuffer := ToPy buffer

/-- Equips {lean}`α` with the dot notation methods of a {lean}`PyBuffer`. -/
public abbrev PyBufferView (α : Type u) := α

namespace PyBufferView

@[inline] public def toPyBuffer
  [ToPyBuffer α] (self : PyBufferView α)
: PyBuffer := toPy self

@[simp, grind =]
public theorem toPyBuffer_eq_toPy
  [ToPyBuffer α] (self : PyBufferView α)
: self.toPyBuffer = toPy (α := α) self := by rfl

public instance [ToPyBuffer α] :
  CoeOut (PyBufferView α) PyBuffer := ⟨toPyBuffer⟩

end PyBufferView

open Internal in
/-- Casts an object into a buffer. No check that this is valid is performed. -/
@[inline] public def Internal.mkPyBuffer (x : PyObject) : PyBuffer := x.cast buffer
