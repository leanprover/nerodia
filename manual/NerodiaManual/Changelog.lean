/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Mac Malone
-/

import VersoManual
import Nerodia

open Nerodia Internal
open PyObject hiding str
open Verso.Genre Manual InlineLean

set_option linter.deprecated false

#doc (Manual) "Changelog" =>
%%%
tag := "changelog"
htmlSplit := .never
%%%

Highlights and breaking API changes for recent Nerodia versions appear here.
Nerodia versioning currently follows Lean's and thus does not follow [semantic
versioning][1]. Instead, a new version of Nerodia is released for each minor
Lean version (i.e., Nerodia 4.X for Lean 4.X.Y), usually once per month.

[1]: https://semver.org/

Nerodia publishes a Git branch for each Lean minor version and a Git tag for
each Lean patch version. The branch is named `release/lean-v4.X` for minor
version X and the tag is named `lean-v4.X.Y` for patch version Y. For example,
Nerodia has a `release/lean-v4.33` branch and `lean-v4.33.0` and `lean-v4.33.1`
tags for the Lean v4.33.X stable releases.

If Nerodia needs to update a release, it will be listed here as a new patch
version, and the corresponding Git branch along with the Git tag for the latest
Lean stable release will be updated to point to it. For example, if a patch
for 4.33 was released and the latest Lean stable is 4.33.1, the
`release/lean-v4.33` branch and `lean-v4.33.1` tag will be updated, but the
`lean-v4.33.0` tag will not.

It is recommended that users {ref "require-nerodia"}[depend] on the
`release/lean-v4.X` branch for the minimum combination of Nerodia and Lean
toolchain they support. Nerodia aims to be generally forward-compatible in
its API, and an old version of Nerodia is often compatible with multiple newer
toolchains.

# Nerodia for Lean 4.38 (in development)
%%%
tag := "lean-v4.38"
shortTitle := "lean-v4.38"
%%%

- Removed API deprecated in Nerodia for Lean 4.37.

# Nerodia for Lean 4.37
%%%
tag := "lean-v4.37"
shortTitle := "lean-v4.37"
%%%

:::leanSection
```lean -show
open PyList
```

- Basic {lean}`PyDict` and {lean}`PyByteArray` API.

- {lean}`PyEllipsis` and {lean}`PyNotImplemented` types and constants.

- {lean}`List`, {lean}`Array`, and {lean}`Vector` {ref "type-conversions"}[type conversions].

- Basic iterator API: {lean}`PyIterator`, {lean}`PyAsyncIterator`, {lean}`PyObject.iter`,
{lean}`PyObject.aiter`, and {lean}`PyIterator.next?`.

- More {lean}`PyList` API: {lean}`new`, {lean}`getListItem`, {lean}`setListItem`,
{lean}`append`, {lean}`insert`, {lean}`sort`, and {lean}`reverse`.

- Pure indexing (e.g., `xs[i]`) for {lean}`PyBytes` and {lean}`PyTuple`.

- {lean}`PyObject.call` using a tuple and dictionary.

- {lean}`PyBytes` and {lean}`PyByteArray` now have their own `decode` and `decodeUTF8`,
which replace those inherited from {lean}`PyBuffer`.

- {lean}`PyStr.decode`, {lean}`PyStr.decodeUTF8`, and {lean}`PyObject.getBufferAsByteArray`
are now generic replacements for the inherited {lean}`PyBuffer` functions, whose inheritance has been
deprecated.

- Removed API deprecated in Nerodia for Lean 4.36.

:::

# Nerodia for Lean 4.36
%%%
tag := "lean-v4.36"
shortTitle := "lean-v4.36"
%%%

- Basic {lean}`PyTuple` and {lean}`PyList` APIs.

- Basic container API for {lean}`PyObject`: {lean}`len`, {lean}`ulen`, {lean}`contains`,
{lean}`getItem`, {lean}`setItem`, and {lean}`delItem`.

- All {lean}`Py` values are now equipped with the dot notation methods of {lean}`PyObject`.

- Deprecated the internal `Constant`. Canonical type constants (e.g., {lean}`str`,
{lean}`object`) are now the exported {lean}`Typing` definitions.

- Deprecated and renamed `PyObject.HasType` to {lean}`PyObject.HasTyping`.

- Removed API deprecated in Nerodia for Lean 4.34.

# Nerodia for Lean 4.35
%%%
tag := "lean-v4.35"
shortTitle := "lean-v4.35"
%%%

- {lean}`PyFloat` and {lean}`Float` {ref "type-conversions"}[type conversions].

# Nerodia for Lean 4.34
%%%
tag := "lean-v4.34"
shortTitle := "lean-v4.34"
%%%

- Introduction of this reference manual.

*Refactors*

- *Breaking change:* {lean}`Py.Raw` has been removed from the public API as part
of a refactor of {lean}`Typing` and the `⦂` relation. It is now internal and most
of its uses should be replaced with {lean}`PyObject`.

- *Breaking change:* {lean}`OfPyArg`, {lean}`MkPyResult`, {lean}`MkCPyResult`,
and {lean}`PyCResultIO` have been removed from the public API and are now internal.
However, the compiler {ref "type-conversions"}[type conversions] they provide
are still part of the public surface and are still stable in this version.

- Deprecated `IsSubtypeOf` in favor of the new {lean}`Promotable` classes.

*Types and Type Conversions*

- {name}`Option` {ref "type-conversions"}[type conversions].

- {lean}`PyBool` and {lean}`Bool` {ref "type-conversions"}[type conversions].

- `ByteArray` produces `bytes` as a result type
  (see {ref "type-conversions"}[type conversions]).

- Python integer support for fixed-width Lean integer types
  ({tech}`IntX`, {tech}`UIntX`).

*API*

- Fleshed out object attributes, adding {lean}`setAttrByString`,
  {lean}`setAttr`, and {lean}`getAttr`.

- Basics for calling 0-arity and 1-arity Python functions
  ({lean}`call0`, {lean}`call1`).

# Nerodia for Lean 4.33
%%%
tag := "lean-v4.33"
shortTitle := "lean-v4.33"
%%%

- Initial release.
