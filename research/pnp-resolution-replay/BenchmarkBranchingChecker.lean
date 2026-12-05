import SatIndexedJoin

open SatLogWidth

def branchingTree (shared privateCount : Nat) (unsat : Bool) : Tree :=
  let common := (List.range shared).map (· + 1)
  let rec build : Nat → Nat → Tree
    | 0, _ => .empty
    | depth + 1, i =>
      let locals := (List.range privateCount).map (fun v => shared + i * privateCount + v + 1)
      let placed : CNF := locals.zipIdx.map fun (v, j) =>
        [((j + i) % shared + 1, true), (v, true)]
      let units : CNF :=
        if i == 1 then [[(1, true)]]
        else if i == 2 && unsat then [[(1, false)]] else []
      .node (common ++ locals) (placed ++ units) (build depth (2*i)) (build depth (2*i+1))
  build 3 1

def medianBranchNs (call : Unit → Bool) : IO Nat := do
  let mut times := []
  for _ in [0:3] do
    let start ← IO.monoNanosNow
    unless call () do
      throw (IO.userError "unexpected SAT or checker result")
    let stop ← IO.monoNanosNow
    times := (stop - start) :: times
  return (times.mergeSort)[1]!

def main : IO Unit := do
  IO.println "separator,bag,nodes,sat,checker_ns,scan_with_checker_ns,trie_with_checker_ns"
  for (s,p) in [(4,1),(6,1),(8,1),(8,3),(10,1),(10,2),(12,1)] do
    for unsat in [false,true] do
      let t := branchingTree s p unsat
      let f := formula t
      let cap := s+p
      let answer := !unsat
      let checker ← medianBranchNs (fun () => checkDecomposition f t cap)
      let scans ← medianBranchNs (fun () => checkedSAT f t cap == some answer)
      let trie ← medianBranchNs (fun () => checkedIndexedSAT f t cap == some answer)
      IO.println s!"{s},{width t},{nodes t},{answer},{checker},{scans},{trie}"
