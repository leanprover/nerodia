/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyEllipsis.Type
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

namespace Nerodia

open Classical in
/-- Equivalent to the Python {lit}`self is Ellipsis`. -/
@[extern "nerodia_py_object_is_ellipsis"]
def PyObject.isEllipsis (self : @& PyObject) : Bool :=
  self ⦂ ellipsisType

theorem PyObject.isEllipsis_iff_hasTyping : isEllipsis o ↔ o ⦂ ellipsisType := by
  simp [PyObject.isEllipsis]

open PyObject in
public instance : DecidablePy ellipsisType := private_decl%
  (Internal.decPy isEllipsis fun _ => isEllipsis_iff_hasTyping)

open Internal in
/-- Returns a reference to the {lit}`Ellipsis` constant. -/
@[extern "nerodia_py_environment_ellipsis"]
public protected def PyEnvironment.ellipsis (env : @& PyEnvironment) : PyEllipsis :=
  env.ellipsisCore

open Internal Nerodia in
set_option linter.deprecated false in
/-- Returns the {lit}`Ellipsis` constant of the Python environment. -/
@[extern "nerodia_get_py_ellipsis"]
public def getPyEllipsis : CPyBaseIO PyEllipsis :=
  PyBaseIO.toCPyBaseIO do (·.ellipsis) <$> getPyEnvironment
