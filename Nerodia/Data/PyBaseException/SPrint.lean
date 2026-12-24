/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module
public import Nerodia.Data.PyBaseException.Type
public import Nerodia.Control.PyIO.Basic
import Nerodia.Data.PyObject.Basic
import Nerodia.Data.PyModule.Basic
import Nerodia.Data.PyStr.Basic
import Nerodia.Data.PyType.Basic
meta import Nerodia.Internal.ViewMethod

/-! # Formatted Exceptions -/

namespace Nerodia

open Internal in
set_option linter.deprecated false in
/--
Formats the exception as a Lean string,
closely mirroring how Python would print it.
-/
@[view_method]
public def PyBaseException.sprint (e : PyBaseException) : PyBaseIO String := do
  -- Aims to mirror `print_exception`
  -- https://github.com/python/cpython/blob/v3.14.5/Python/pythonrun.c#L965
  -- TODO: include traceback & module name
  let ename ← id do
    let some n ← (← e.getType).getQualName.toM?
      | return "<unknown>"
    return n.toString
  let estr ← id do
    let some s ← e.str.toM?
      | return "<exception str() failed>"
    return s.toString
  return if estr.isEmpty then ename else s!"{ename}: {estr}"
