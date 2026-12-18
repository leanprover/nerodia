/-
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone, Claude Code
-/
module
public import Nerodia.Data.PyAsyncIterator.Type
public import Nerodia.Data.PyObject.Basic
public import Nerodia.Control.CPyIO
meta import Nerodia.Internal.ViewMethod

namespace Nerodia

/--
Returns whether {lean}`self` currently supports the asynchronous iterator protocol.

**Safety:** Users must ensure a Python context exists.
-/
@[extern "nerodia_py_object_check_async_iterator"]
opaque PyObject.checkAsyncIteratorUnsafe (self : @& PyObject) : BaseIO Bool

/--
Returns {lean}`self` as a {lean}`PyAsyncIterator` if it currently supports the
asynchronous iterator protocol.

**Warning:** It is possible for an object's type to be mutated after this
call such that it is no longer an async iterator. Thus, this function comes with no
strong typing guarantees.
-/
@[inline, view_method]
public def PyObject.getPyAsyncIterator? (self : PyObject) : PyBaseIO (Option PyAsyncIterator) := do
  let ok ← self.checkAsyncIteratorUnsafe
  Runtime.hold (← Internal.getPyThreadCtxUnsafe)
  return if ok then some (Internal.mkPyAsyncIterator self) else none
