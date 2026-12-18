/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Typing.KindHint

namespace Nerodia

/--
The abstract base class [{lit}`AsyncIterator`][1].

[1]: https://docs.python.org/3/library/collections.abc.html#collections.abc.AsyncIterator
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.asyncIterator : TypeExpr :=
  ⟨"AsyncIterator"⟩

@[inherit_doc TypeExpr.asyncIterator]
public def Typing.asyncIterator : Typing :=
  Internal.typeHint .asyncIterator
  deriving NonemptyPy

export Typing (asyncIterator)

public instance : CoeDep Typing asyncIterator TypeExpr := ⟨.asyncIterator⟩
public instance : ToTypeExpr asyncIterator := ⟨asyncIterator⟩

/--
A weakly typed instance of [{lit}`collections.abc.AsyncIterator`][2].

That is, a Python object which implements the [Asynchronous Iterator Protocol][1].

[1]: https://docs.python.org/3/c-api/typeobj.html#c.PyAsyncMethods.am_anext
[2]: https://docs.python.org/3/library/collections.abc.html#collections.abc.AsyncIterator
-/
public abbrev PyAsyncIterator := Py asyncIterator

public instance : ViewPy asyncIterator PyAsyncIterator := ⟨rfl⟩

open Internal in
/-- Casts an object into an async iterator. No check that this is valid is performed. -/
@[inline] public def Internal.mkPyAsyncIterator (x : PyObject) : PyAsyncIterator :=
  x.cast asyncIterator
