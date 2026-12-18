/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.Typing.KindHint

namespace Nerodia

/--
The abstract base class [{lit}`Iterator`][1].

[1]: https://docs.python.org/3/library/collections.abc.html#collections.abc.Iterator
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.iterator : TypeExpr :=
  ⟨"Iterator"⟩

@[inherit_doc TypeExpr.iterator]
public def Typing.iterator : Typing :=
  Internal.typeHint .iterator
  deriving NonemptyPy

export Typing (iterator)

public instance : CoeDep Typing iterator TypeExpr := ⟨.iterator⟩
public instance : ToTypeExpr iterator := ⟨iterator⟩

/--
A weakly typed instance of [{lit}`collections.abc.Iterator`][2].

That is, a Python object which implements the [Iterator Protocol][1].

[1]: https://docs.python.org/3/c-api/iter.html
[2]: https://docs.python.org/3/library/collections.abc.html#collections.abc.Iterator
-/
public abbrev PyIterator := Py iterator

public instance : ViewPy iterator PyIterator := ⟨rfl⟩

open Internal in
/-- Casts an object into an iterator. No check that this is valid is performed. -/
@[inline] public def Internal.mkPyIterator (x : PyObject) : PyIterator := x.cast iterator
