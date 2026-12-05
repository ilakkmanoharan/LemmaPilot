import SatBitMachine

open SatLogWidth SatLogWidth.Encoded SatLogWidth.BitMachine

/-- Every child inherits a subset of its parent bag and receives fresh
    private IDs. Different edges retain different subsets and sizes. -/
def variedTree (bagSize : Nat) (separators : List Nat) (sparse unsat : Bool) : Tree :=
  let rec build : Nat → Nat → List Nat → Tree
    | 0, _, _ => .empty
    | depth+1, i, inherited =>
      let fresh := (List.range (bagSize - inherited.length)).map (fun j => 32*i+j+1)
      let bag := inherited ++ fresh
      let clauses : CNF :=
        if sparse then (bag.zipIdx.filter (fun (_, j) => j % 2 == 0)).map (fun (v, _) => [(v, true)])
        else [bag.map (fun v => (v, true))]
      let conflict : CNF :=
        if unsat && i == 1 then [[(bag.head!, true)]]
        else if unsat && i == 2 then [[(inherited.head!, false)]] else []
      let childInherit := fun j =>
        let width := separators[j % separators.length]!
        if j % 2 == 0 then bag.take width else (bag.drop (bag.length-width))
      .node bag (clauses ++ conflict) (build depth (2*i) (childInherit (2*i)))
        (build depth (2*i+1) (childInherit (2*i+1)))
  build 3 1 []

def tableStats : Tree → Nat × List Nat
  | .empty => (0, [])
  | .node b _ l r =>
    let (lc, ls) := tableStats l
    let (rc, rs) := tableStats r
    let sizes := [l,r].filterMap (fun t => match t with
      | .empty => none
      | .node cb _ _ _ => some (cb.filter (fun v => b.contains v)).length)
    (lc+rc+2^b.length, sizes ++ ls ++ rs)

/-- Measure retained rows using the actual local CNFs, excluding empty leaves. -/
def retainedRows : Tree → Nat
  | .empty => 0
  | .node b f l r => retainedRows l + retainedRows r + (indexedTable (.node b f l r)).length

def scanPacket (bits : Bits) (k : Nat) : Option Bool := do
  let p ← decode bits
  checkedSAT p.cnf p.cert (limitedCap bits p k)

def medianPacketNs (call : Unit → Bool) : IO Nat := do
  let mut times := []
  for _ in [0:3] do
    let start ← IO.monoNanosNow
    unless call () do throw (IO.userError "encoded benchmark returned an unexpected decision")
    let stop ← IO.monoNanosNow
    times := (stop-start) :: times
  return (times.mergeSort)[1]!

def main : IO Unit := do
  IO.println "bag,separator_min,separator_max,sparse,sat,bits,candidates,retained,scan_ns,trie_ns,staged_ns"
  for (w, widths) in [(8,[2,4,6]),(10,[3,6,8]),(12,[2,6,10]),(12,[8,9,11])] do
    for sparse in [false,true] do
      for unsat in [false,true] do
        let t := variedTree w widths sparse unsat
        let payload := encode ⟨w, formula t, t⟩
        let (candidates, separators) := tableStats t
        let retained := retainedRows t
        let answer := some (!unsat)
        let scanTime ← medianPacketNs (fun () => scanPacket payload 3 == answer)
        let trieTime ← medianPacketNs (fun () => run payload 3 == answer)
        let stagedTime ← medianPacketNs (fun () => stagedRun payload 3 == answer)
        IO.println s!"{w},{separators.foldl min w},{separators.foldl max 0},{sparse},{!unsat},{payload.length},{candidates},{retained},{scanTime},{trieTime},{stagedTime}"
