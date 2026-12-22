/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyIterator.Type
public import Nerodia.Data.PyObject.Basic
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

namespace Nerodia

/-- Returns whether {lean}`self` currently supports the iterator protocol. -/
@[extern "nerodia_py_object_check_iterator"]
opaque PyObject.checkIterator (self : @& PyObject) : Internal.CPyCoreIO Bool

/--
Returns {lean}`self` as a {lean}`PyIterator` if it currently supports the
iterator protocol.

**Warning:** It is possible for an object's type to be mutated after this
call such that it is no longer an iterator. Thus, this function comes with no
strong typing guarantees.
-/
@[inline, view_method]
public def PyObject.getPyIterator? (self : PyObject) : PyBaseIO (Option PyIterator) := do
  return if (← self.checkIterator) then some (Internal.mkPyIterator self) else none

namespace PyIterator

/--
Returns the next item of {lean}`self`, {lit}`some none` if it is exhausted,
or {lit}`none` if an exception was raised.

**Safety:** Users must handle a raised exception.
-/
@[extern "nerodia_py_iterator_next"]
opaque nextUnsafe? (self : @& PyIterator) : Internal.CPyCoreIO (Option (Option PyObject))

open Internal in
/--
Returns the next item of {lean}`self`, or {lit}`none` if it is exhausted.

This is similar to the Python expression {lit}`next(self)`, except
exhaustion returns {lit}`none` instead of raising a {lit}`StopIteration`.
-/
@[inline]
public def next? (self : PyIterator) : PyIO (Option PyObject) := .ofPyBaseIOUnsafe do
  self.nextUnsafe?
