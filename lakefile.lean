import Lake
open Lake DSL

package aop2026

@[default_target]
lean_lib "AOP" where
  globs := #[`AOP.+]

lean_exe "Day11" where
  srcDir := "AOC/Day03"
  root := `Solutions
