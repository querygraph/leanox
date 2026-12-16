module
public import Registry
public import Lean.LoadDynlib

initialize do
  Lean.loadPlugin "libOuter.so" (some "initialize_Inner")
  let count ← pluginState.get
  recordPlugin s!"outer {count}"
