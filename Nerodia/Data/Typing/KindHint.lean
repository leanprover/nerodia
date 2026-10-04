/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.Py.Basic

namespace Nerodia.Internal

/-!
# Type Kinds and Hints

This module defines the internal building blocks needed to define
the Nerodia {lean}`Typing` definitions for Python types.
-/

open Internal

/-!
## Weak Types

Typing in Python is mutable. Objects can have their type changed by
reassigning their {lit}`__class__` attribute, and types themselves can have
their inheritance tree change by reassigning {lit}`__bases__`.

As such, most type relations in Python do not hold statically and therefore
cannot be modelled correctly and safely by a pure {lean}`Typing` in Lean.
Nonetheless, statically typing Python objects in Lean is still useful, so
Nerodia provides a mechanism for _weak typing_. Objects are annotated
with erased _type hints_ to indicate the expected type and the
{lean}`Typing` of weak types checks for these type hints.
-/

set_option linter.unusedVariables.funArgs false in
@[inline] unsafe def Nerodia.PyObject.withTypeHintImpl
  (ty : TypeExpr) (self : PyObject)
: PyObject := unsafeCast self

/--
Casts the object to the type indicated by the expression {lean}`ty`.

This weakly types the object, providing no strong guarantees.

This is akin to the Python {lit}`typing.cast(ty, self)`.
-/
@[implemented_by Nerodia.PyObject.withTypeHintImpl]
public def Nerodia.PyObject.withTypeHint
  (ty : TypeExpr) (self : PyObject)
: PyObject := .ofModel {self.toModel with hint := ty}

/-- The typing for objects weakly typed as {lean}`ty`. -/
public def typeHint (ty : TypeExpr) : Typing :=
  .ofFn (·.toModel.hint = ty)

public instance : ToTypeExpr (typeHint ty) := ⟨ty⟩

@[simp, grind .]
public theorem Nerodia.PyObject.withTypeHint_hasTyping_typeHint :
  withTypeHint ty o ⦂ typeHint ty
:= by simp [typeHint, withTypeHint]

public instance : NonemptyPy (typeHint ty) :=
  ⟨.ofPyObject (.withTypeHint ty Classical.ofNonempty) Nerodia.PyObject.withTypeHint_hasTyping_typeHint⟩

@[inherit_doc Nerodia.PyObject.withTypeHint]
public nonrec def Nerodia.Py.cast (o : Py T) (ty : TypeExpr) : Py (typeHint ty) :=
  .ofPyObject (o.toPyObject.withTypeHint ty) Nerodia.PyObject.withTypeHint_hasTyping_typeHint

/-!
## Strong Types

While the Python specification leaves the mutability of an object's type
undefined, the CPython implementation places notable restrictions on this
mutability.  Notably, it prevents reassignment between many builtin types
(e.g., {lit}`str`).

Nerodia leverages this to provide pure type checks (e.g., {lit}`x ⦂ str`) for
such types. Their static types (e.g., {lit}`PyStr`) then hold a proof
of this check. Since many builtin types are also immutable, the data of such
types can be safely accessed in a pure manner (e.g., {lit}`PyStr.toString`).

Still, there are caveats. Foremost, this is not strictly in accordance with the
Python specification, which leaves the mutability of an object's type undefined.
However, CPython's implementation strongly assumes confusion between builtin
types cannot happen (e.g., retyping an {lit}`int` to/from a {lit}`str` would
easily segfault when used). Weighing these considerations, Nerodia chooses to
model builtin types functionally to make reasoning easier and more pure,
accepting the cost of a potential future breakage in the event of an unlikely,
massive CPython refactor.
-/

public def Nerodia.Typing.kind (k : Py.Kind) : Typing :=
  .ofFn (·.toModel.kind = k)

@[simp, grind =]
public theorem Nerodia.PyObject.hasTyping_kind_iff {o : PyObject} :
  o ⦂ .kind k ↔ o.toModel.data.kind = k
:= by simp [Typing.kind]

public noncomputable def Nerodia.PyObject.ofData (data : Py.Data) : PyObject :=
  .ofModel {Classical.ofNonempty (α := Py.Model) with data}

public noncomputable def Nerodia.PyObject.ofKind (k : Py.Kind) : PyObject :=
  .ofData (.ofKind k)

@[simp, grind =]
public theorem Nerodia.PyObject.kind_ofKind :
  (ofKind k).toModel.data.kind = k
:= by simp [ofKind, ofData]

public instance : NonemptyPy (.kind k) :=
  ⟨.ofPyObject (.ofKind k) (by simp)⟩

@[simp, grind =]
public theorem Nerodia.PyObject.kind_withTypeHint :
  (withTypeHint ty o).toModel.data.kind = o.toModel.data.kind
:= by simp [withTypeHint]
