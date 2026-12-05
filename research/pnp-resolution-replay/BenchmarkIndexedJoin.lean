import SatIndexedJoin

open SatLogWidth

/-- Sliding bags overlap on exactly k variables. Each stage places a clause
    joining its two endpoint variables. The first two bags optionally place
    conflicting units on their shared variable 2. -/
def slidingTree (k : Nat) (unsat : Bool) : Tree :=
  (List.range 12).foldr (fun offset child =>
    let i := offset + 1
    let b := (List.range (k+1)).map (i + ·)
    let extra : CNF :=
      if i == 1 then [[(2, true)]]
      else if i == 2 && unsat then [[(2, false)]] else []
    .node b ([(i, true), (i+k, true)] :: extra) child .empty) .empty

def medianRunNs (run : Unit → Bool) (expected : Bool) : IO Nat := do
  let mut times := []
  for _ in [0:5] do
    let start ← IO.monoNanosNow
    unless run () == expected do
      throw (IO.userError "unexpected SAT or checker result")
    let stop ← IO.monoNanosNow
    times := (stop - start) :: times
  return (times.mergeSort)[2]!

def main : IO Unit := do
  IO.println "separator,bag,nodes,sat,checker_ns,scan_with_checker_ns,trie_with_checker_ns"
  for k in [4,6,8,10,11] do
    for unsat in [false,true] do
      let t := slidingTree k unsat
      let f := formula t
      let cap := k+1
      let answer := !unsat
      let checker ← medianRunNs (fun () => checkDecomposition f t cap) true
      let scan ← medianRunNs (fun () => checkedSAT f t cap == some answer) true
      let trie ← medianRunNs (fun () => checkedIndexedSAT f t cap == some answer) true
      IO.println s!"{k},{width t},{nodes t},{answer},{checker},{scan},{trie}"
