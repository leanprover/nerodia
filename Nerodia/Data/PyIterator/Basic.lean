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

/--
Returns whether {lean}`self` currently supports the iterator protocol.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_object_check_iterator"]
opaque PyObject.checkIteratorUnsafe (self : @& PyObject) : BaseIO Bool

/--
Returns {lean}`self` as a {lean}`PyIterator` if it currently supports the
iterator protocol.

**Warning:** It is possible for an object's type to be mutated after this
call such that it is no longer an iterator. Thus, this function comes with no
strong typing guarantees.
-/
@[inline, view_method]
public def PyObject.getPyIterator? (self : PyObject) : PyBaseIO (Option PyIterator) := do
  let ok ← self.checkIteratorUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return if ok then some (Internal.mkPyIterator self) else none

namespace PyIterator

/--
Returns the next item of {lean}`self`, {lit}`some none` if it is exhausted,
or {lit}`none` if an exception was raised.

**Safety:** Users must ensure a Python context exists and handle a raised exception.
-/
@[extern "nerodia_py_iterator_next"]
opaque nextUnsafe? (self : @& PyIterator) : BaseIO (Option (Option PyObject))

open Internal in
/--
Returns the next item of {lean}`self`, or {lit}`none` if it is exhausted.

This is similar to the Python expression {lit}`next(self)`, except
exhaustion returns {lit}`none` instead of raising a {lit}`StopIteration`.
-/
@[inline]
public def next? (self : PyIterator) : PyIO (Option PyObject) := .ofPyBaseIOUnsafe do
  let r? ← self.nextUnsafe?
  Runtime.hold (← getPyThreadCtxUnsafe)
  return r?
