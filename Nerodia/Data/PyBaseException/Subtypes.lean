/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyBaseException.Type
public import Nerodia.Data.Typing.Promotable
import Nerodia.Data.Typing.KindHint

/-!
# {lit}`BaseException` Subtypes

Unlike {lit}`BaseException` itself, it is possible to mutate objects between
many of its subtypes (e.g., an object can be retyped to/from {lit}`Exception`).
As such, instances of these subtypes are weakly typed.
-/

namespace Nerodia

open Typing Internal Nerodia in
instance : NonemptyPy (baseException ∩ typeHint ty) :=
  .intro (.withTypeHint ty (.ofKind .baseException)) <| by
    simp [inter_iff_and, Typing.baseException_eq_kind]

open Internal in
/-- The typing for a {lit}`BaseException` weakly typed as {lean}`ty`. -/
def exceptHint (ty : TypeExpr) : Typing :=
  baseException ∩ typeHint ty
  deriving NonemptyPy, PromotableRtl baseException, PromotableRtl (typeHint ty)

/-! ## Exception -/

/--
The base class of non-exiting Python exceptions, [{lit}`Exception`][1].

[1]: https://docs.python.org/3/library/exceptions.html#Exception
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.exception : TypeExpr :=
  ⟨"Exception"⟩

@[inherit_doc TypeExpr.exception]
public def Typing.exception : Typing :=
  exceptHint .exception
  deriving NonemptyPy

export Typing (exception)

public instance : CoeDep Typing exception TypeExpr := ⟨.exception⟩
public instance : ToTypeExpr exception := ⟨exception⟩

public instance : PromotableB baseException exception :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`Exception`. -/
public abbrev PyException := PyBaseExceptionView <| Py exception

public instance : ViewPy exception PyException := ⟨rfl⟩

/-! ## EOFError -/

/--
The Python end-of-file exception, [{lit}`EOFError`][1].

[1]: https://docs.python.org/3/library/exceptions.html#EOFError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.eofError : TypeExpr :=
  ⟨"EOFError"⟩

@[inherit_doc TypeExpr.eofError]
public def Typing.eofError : Typing :=
  exceptHint .eofError
  deriving NonemptyPy

export Typing (eofError)

public instance : CoeDep Typing eofError TypeExpr := ⟨.eofError⟩
public instance : ToTypeExpr eofError := ⟨eofError⟩

public instance : PromotableB baseException eofError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`EOFError`. -/
public abbrev PyEOFError := PyBaseExceptionView <| Py eofError

public instance : ViewPy eofError PyEOFError := ⟨rfl⟩

/-! ## OSError -/

/--
The Python type of native errors, [{lit}`OSError`][1].

[1]: https://docs.python.org/3/library/exceptions.html#OSError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.osError : TypeExpr :=
  ⟨"OSError"⟩

@[inherit_doc TypeExpr.osError]
public def Typing.osError : Typing :=
  exceptHint .osError
  deriving NonemptyPy

export Typing (osError)

public instance : CoeDep Typing osError TypeExpr := ⟨.osError⟩
public instance : ToTypeExpr osError := ⟨osError⟩

public instance : PromotableB baseException osError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`OSError`. -/
public abbrev PyOSError := PyBaseExceptionView <| Py osError

public instance : ViewPy osError PyOSError := ⟨rfl⟩

/-! ## SystemError -/

/--
The type of internal Python errors, [{lit}`SystemError`][1].

[1]: https://docs.python.org/3/library/exceptions#SystemError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.systemError : TypeExpr :=
  ⟨"SystemError"⟩

@[inherit_doc TypeExpr.systemError]
public def Typing.systemError : Typing :=
  exceptHint .systemError
  deriving NonemptyPy

export Typing (systemError)

public instance : CoeDep Typing systemError TypeExpr := ⟨.systemError⟩
public instance : ToTypeExpr systemError := ⟨systemError⟩

public instance : PromotableB baseException systemError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`SystemError`. -/
public abbrev PySystemError := PyBaseExceptionView <| Py systemError

public instance : ViewPy systemError PySystemError := ⟨rfl⟩

/-! ## TypeError -/

/--
The Python typing exception, [{lit}`TypeError`][1].

[1]: https://docs.python.org/3/library/exceptions#TypeError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.typeError : TypeExpr :=
  ⟨"TypeError"⟩

@[inherit_doc TypeExpr.typeError]
public def Typing.typeError : Typing :=
  exceptHint .typeError
  deriving NonemptyPy

export Typing (typeError)

public instance : CoeDep Typing typeError TypeExpr := ⟨.typeError⟩
public instance : ToTypeExpr typeError := ⟨typeError⟩

public instance : PromotableB baseException typeError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`TypeError`. -/
public abbrev PyTypeError := PyBaseExceptionView <| Py typeError

public instance : ViewPy typeError PyTypeError := ⟨rfl⟩

/-! ## ValueError -/

/--
The Python exception for invalid values, [{lit}`ValueError`][1].

[1]: https://docs.python.org/3/library/exceptions#ValueError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.valueError : TypeExpr :=
  ⟨"ValueError"⟩

@[inherit_doc TypeExpr.valueError]
public def Typing.valueError : Typing :=
  exceptHint .valueError
  deriving NonemptyPy

export Typing (valueError)

public instance : CoeDep Typing valueError TypeExpr := ⟨.valueError⟩
public instance : ToTypeExpr valueError := ⟨valueError⟩

public instance : PromotableB baseException valueError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`ValueError`. -/
public abbrev PyValueError := PyBaseExceptionView <| Py valueError

public instance : ViewPy valueError PyValueError := ⟨rfl⟩

/-! ## RuntimeError -/

/--
The type of generic Python errors, [{lit}`RuntimeError`][1].

[1]: https://docs.python.org/3/library/exceptions#RuntimeError
-/
@[inline, irreducible, expose] -- for Nerodia compiler reduction
public protected def TypeExpr.runtimeError : TypeExpr :=
  ⟨"RuntimeError"⟩

@[inherit_doc TypeExpr.runtimeError]
public def Typing.runtimeError : Typing :=
  exceptHint .runtimeError
  deriving NonemptyPy

export Typing (runtimeError)

public instance : CoeDep Typing runtimeError TypeExpr := ⟨.runtimeError⟩
public instance : ToTypeExpr runtimeError := ⟨runtimeError⟩

public instance : PromotableB baseException runtimeError :=
  ⟨Promotable.infer (U := exceptHint _)⟩

/-- A weakly typed instance of {lit}`RuntimeError`. -/
public abbrev PyRuntimeError := PyBaseExceptionView <| Py runtimeError

public instance : ViewPy runtimeError PyRuntimeError := ⟨rfl⟩
