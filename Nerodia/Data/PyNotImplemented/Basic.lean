/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyNotImplemented.Type
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

namespace Nerodia

open Classical in
/-- Equivalent to the Python {lit}`self is NotImplemented`. -/
@[extern "nerodia_py_object_is_not_implemented"]
def PyObject.isNotImplemented (self : @& PyObject) : Bool :=
  self ⦂ notImplementedType

theorem PyObject.isNotImplemented_iff_hasTyping : isNotImplemented o ↔ o ⦂ notImplementedType := by
  simp [PyObject.isNotImplemented]

open PyObject in
public instance : DecidablePy notImplementedType := private_decl%
  (Internal.decPy isNotImplemented fun _ => isNotImplemented_iff_hasTyping)

open Internal in
/-- Returns a reference to the {lit}`NotImplemented` constant. -/
@[extern "nerodia_py_environment_not_implemented"]
public protected def PyEnvironment.notImplemented (env : @& PyEnvironment) : PyNotImplemented :=
  env.notImplementedCore

open Internal Nerodia in
set_option linter.deprecated false in
/-- Returns the {lit}`NotImplemented` constant of the Python environment. -/
@[extern "nerodia_get_py_not_implemented"]
public def getPyNotImplemented : CPyBaseIO PyNotImplemented :=
  PyBaseIO.toCPyBaseIO do (·.notImplemented) <$> getPyEnvironment
