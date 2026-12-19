/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/
module
import all Init.Prelude
public import VersoManual
import all Nerodia.Control.CPyIO.Basic
import all Nerodia.Control.PyIO.Basic
import all Nerodia.Data.Py.Basic
import all Nerodia.Data.Typing.Raw
import all Nerodia.Data.PyObject.Basic
import all Nerodia.Data.PyAsyncIterator.Type
import all Nerodia.Data.PyBaseException.Subtypes
import all Nerodia.Data.PyBytes.Type
import all Nerodia.Data.PyDict.Type
import all Nerodia.Data.PyFloat.Type
import all Nerodia.Data.PyInt.Type
import all Nerodia.Data.PyIterator.Type
import all Nerodia.Data.PyStr.Type
import all Nerodia.Data.PyTuple.Type
import all Nerodia.Data.PyType.Type

open Nerodia
open Verso.Genre Manual

namespace NerodiaManual

#doc (Manual) "PyObject" =>
%%%
tag := "PyObject"
%%%

{docstring Nerodia.PyObject}
{docstring Nerodia.Typing.object}
{docstring Nerodia.PyObject.getType}
{docstring Nerodia.PyObject.repr}

# Conversions

{docstring Nerodia.PyObject.str}
{docstring Nerodia.PyObject.bytes}
{docstring Nerodia.PyObject.float}
{docstring Nerodia.PyObject.int}
{docstring Nerodia.PyObject.index}

# Attributes

{docstring Nerodia.PyObject.getAttr}
{docstring Nerodia.PyObject.getAttrByString}
{docstring Nerodia.PyObject.setAttr}
{docstring Nerodia.PyObject.setAttrByString}

# Containers

{docstring Nerodia.PyObject.len}
{docstring Nerodia.PyObject.ulen}
{docstring Nerodia.PyObject.contains}
{docstring Nerodia.PyObject.getItem}
{docstring Nerodia.PyObject.setItem}
{docstring Nerodia.PyObject.delItem}

# Iterators

{docstring Nerodia.PyObject.iter}
{docstring Nerodia.PyObject.aiter}

# Buffers

{docstring Nerodia.PyObject.getBufferAsByteArray}

# Function Calls

{docstring Nerodia.PyObject.call}
{docstring Nerodia.PyObject.call0}
{docstring Nerodia.PyObject.call1}
