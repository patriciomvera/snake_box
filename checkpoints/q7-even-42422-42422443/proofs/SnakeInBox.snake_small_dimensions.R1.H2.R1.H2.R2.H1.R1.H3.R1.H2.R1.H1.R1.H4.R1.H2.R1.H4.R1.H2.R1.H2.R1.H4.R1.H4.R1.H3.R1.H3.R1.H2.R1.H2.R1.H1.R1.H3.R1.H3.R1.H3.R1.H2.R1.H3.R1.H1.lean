import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit112466
namespace Cert112466
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert112466
namespace Q7.Orbit112466
open Cert112466
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 7600896326860307644468) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 17180680224) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 127558114312296) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 1026920777309929479) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9371873831031705026614) (lf 11879686313) (lf 11879686313)) (node (lf 12396716465226405969936) (lf 140752723771472) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056379)) (node (node (lf 10256632912558071889926) (lf 113258758340686) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 981896877006602316) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587355) (lf 990893083023835156) (lf 17114587355) (lf 17114587355)) (lf 3162395)) (node (node (lf 14966841487) (lf 8412526040109193527340) (lf 14966841487) (lf 14966841487)) (node (lf 17114325175) (lf 1135033558257041510) (lf 17114325175) (lf 17114325175)) (node (lf 66527500755017) (lf 8191291207615796346916) (lf 66527500755017) (lf 66527500755017)) (lf 3490125))) (node (node (node (lf 1335435) (lf 1026915281966759980) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 927840486801653812) (lf 1532075) (lf 1532075)) (node (lf 12249124497688531386436) (lf 140749300523056) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974947) (lf 1044956072983199812) (lf 974947) (lf 974947))) (node (node (lf 13758734477) (lf 981886979388424199) (lf 13758734477) (lf 13758734477)) (node (lf 12282388643) (lf 1135007169977909302) (lf 12282388643) (lf 12282388643)) (node (lf 7986733145) (lf 7231862344203410636812) (lf 7986733145) (lf 7986733145)) (lf 9335178535360133824700)) (node (node (lf 12416393367) (lf 1135026961187028997) (lf 12416393367) (lf 12416393367)) (node (lf 8120639513) (lf 1144026463994839116) (lf 8120639513) (lf 8120639513)) (node (lf 140752388292816) (lf 990883187821690906) (lf 140752388292816) (lf 140752388292816)) (lf 3260711)) (node (node (lf 11476983971) (lf 8043618180232095678508) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 124804099473422) (lf 13624729795) (lf 13624729795)) (node (lf 128108407095464) (lf 7231952435987167510576) (lf 128108407095464) (lf 128108407095464)) (lf 3391835))) (node (node (node (lf 188423) (lf 819754097153851444) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 1035926878395613236) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 107764756799556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056518695862450) (lf 1153049062854688862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1144016568389681157) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 927843785336537146) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 140747018076174) (lf 1794139) (lf 1794139)) (lf 3162371)) (node (node (lf 14698111115) (lf 1135032458745249799) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 113257751642190) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134568226422340206628) (lf 120958627545120) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3473717)) (node (node (lf 125906229502117) (lf 9371873825534146887724) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1022424877485293588) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 140752253747248) (lf 1941707) (lf 1941707)) (lf 3457383))) (node (node (node (lf 1646727) (lf 98965107179572) (lf 1646727) (lf 1646727)) (node (lf 16040468623) (lf 9297996782744185028662) (lf 16040468623) (lf 16040468623)) (node (lf 122609439695047) (lf 140754334236734) (lf 122609439695047) (lf 122609439695047)) (lf 17114783927)) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1035930176930496570) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810637) (lf 1153043559927758862) (lf 1810637) (lf 1810637)) (lf 3244301)) (node (node (lf 14832607373) (lf 139646903238768) (lf 14832607373) (lf 14832607373)) (node (lf 16980091053) (lf 1144034160576168026) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563847118798886) (lf 846777896021721124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440961)) (node (node (lf 1384489) (lf 1135001672419770412) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1022424877887946778) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1153040264211398712) (lf 7315693645) (lf 7315693645)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 837768494254080052) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 124807187562532) (lf 13893214411) (lf 13893214411)) (node (lf 1958119) (lf 990910678028714046) (lf 1958119) (lf 1958119))) (node (node (lf 13624369291) (lf 100063611633671) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 981884782378696758) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 140751984681048) (lf 14027432137) (lf 14027432137)) (lf 25502392442)) (node (node (lf 1253401) (lf 1144027563976278094) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1026932872743518284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248805085) (lf 1153029266679037972) (lf 17248805085) (lf 17248805085)) (lf 3244321)) (node (node (lf 122058542629006) (lf 9371756731943835041836) (lf 122058542629006) (lf 122058542629006)) (node (lf 4228259873) (lf 139646433427568) (lf 4228259873) (lf 4228259873)) (node (lf 66527500738633) (lf 999920074561929252) (lf 66527500738633) (lf 66527500738633)) (lf 3211601))) (node (node (node (lf 1597603) (lf 94565516541959) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 882806688678707256) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1044956073117417542) (lf 2023669) (lf 2023669))) (node (node (lf 9961593089371192508422) (lf 1035930177937129530) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 9372080996614564446262) (lf 1482805) (lf 1482805)) (node (lf 6375923735) (lf 990883186882166796) (lf 6375923735) (lf 6375923735)) (lf 14093884496544902529086)) (node (node (lf 14564139161) (lf 1144034160575987717) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857256) (lf 981897975981359182) (lf 101717040857256) (lf 101717040857256)) (node (lf 843875) (lf 1153029267081691162) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 55528894275619) (lf 9297996777246626889772) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778560579) (lf 1022424877082640398) (lf 6778560579) (lf 6778560579)) (node (lf 892971) (lf 855787295105073200) (lf 892971) (lf 892971)) (lf 3539291))) (node (node (node (lf 1237127) (lf 918833288956182580) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1135006070466281524) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 124808529936464) (lf 44535523106831) (lf 44535523106831)) (lf 2023543)) (node (node (lf 5436219409) (lf 927853682350473292) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 8412697184591615311930) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844702937114) (lf 1153018271159943182) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3416479)) (node (node (lf 14698111115) (lf 126451354222599) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1144027563506466894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 17181409312) (lf 134705812644005) (lf 134705812644005)) (lf 3424567)) (node (node (lf 8412526040113757855876) (lf 9298140892434703007788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 124804636344342) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 120958897029176) (lf 1958059) (lf 1958059)) (lf 3391851))) (node (node (node (lf 1646725) (lf 1144013269854748677) (lf 1646725) (lf 1646725)) (node (lf 1071953479747289230) (lf 8412634131997808754742) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781587041621250719886) (lf 124809335308356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 66527500640313)) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 10403111059) (lf 10403111059)) (node (lf 65424767508519) (lf 1135009369001164858) (lf 65424767508519) (lf 65424767508519)) (node (lf 6376087631) (lf 828743699054985236) (lf 6376087631) (lf 6376087631)) (lf 3211535)) (node (node (lf 120958896783500) (lf 138547525812344) (lf 120958896783500) (lf 120958896783500)) (node (lf 8523341883) (lf 1035953266674679908) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 990893084097576996) (lf 135805189808295) (lf 135805189808295)) (lf 3359043)) (node (node (lf 7046766631) (lf 9372080991117006307372) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 124805710135328) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1153043562746331192) (lf 7315497005) (lf 7315497005)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 8043699249423435006004) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 103365233893414) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913489) (lf 140752253861950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887652990688889487364) (lf 1144014369836744758) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405347) (lf 1026920778115612726) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 17181671523) (lf 14698569875) (lf 14698569875)) (lf 141304224719069)) (node (node (lf 5972893719) (lf 1035947769988956250) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 1035940071998275660) (lf 3825655861) (lf 3825655861)) (node (lf 14832836817) (lf 990883187553255446) (lf 14832836817) (lf 14832836817)) (lf 3424547)) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 175926021586976) (lf 124807724097604) (lf 175926021586976) (lf 175926021586976)) (node (lf 108807456308923179341512744) (lf 990893084231794726) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375445))) (node (node (node (lf 172037) (lf 94566053412871) (lf 172037) (lf 172037)) (node (lf 11068532859376786292772) (lf 9298140896832749518900) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 972878682836893752) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 990910679236673616) (lf 2007219) (lf 2007219))) (node (node (lf 13892706443) (lf 102263641997370) (lf 13892706443) (lf 13892706443)) (node (lf 1387139475112869924) (lf 8486421110491804434490) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1540295949652901910) (lf 1153022669072302092) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 141304358756543)) (node (node (lf 1270046982567772170) (lf 1035953267547095140) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101716906541208) (lf 8486529207877977800782) (lf 101716906541208) (lf 101716906541208)) (node (lf 1892579) (lf 1153049058291286042) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 88253503491431971867082756) (lf 918828889500385324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1044959917650018318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 140750106263600) (lf 811083) (lf 811083)) (lf 3391845))) (node (node (node (lf 335889) (lf 981883683873701940) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 9372080995515052818484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 122058407960670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147447)) (node (node (lf 11879456909) (lf 1026932871938015239) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 9298140900131284402234) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029609626) (lf 7305793436785970806798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 12684845205) (lf 1135033558861054054) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1026940569861783642) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 140751447654432) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440955)) (node (node (lf 88859811120682653817520134) (lf 1026915281094344748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 1022435872735952918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1663147) (lf 990899682509619256) (lf 1663147) (lf 1663147)) (lf 3408241))) (node (node (node (lf 1384601) (lf 837769595174993974) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 9298077847537477845046) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1022435875957178438) (lf 1712209) (lf 1712209)) (lf 1693419987324829752)) (node (node (lf 1220629) (lf 981897977524863054) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9372080998813587701818) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (lf 3195157)) (node (node (lf 12819062935) (lf 139647037456504) (lf 12819062935) (lf 12819062935)) (node (lf 12819325111) (lf 1135032458745348196) (lf 12819325111) (lf 12819325111)) (node (lf 9076843046387410583718) (lf 120958896865316) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227973)) (node (node (lf 3825606697) (lf 8043600170231632674868) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 15235252256) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 140750240579646) (lf 16980484301) (lf 16980484301)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 819749699107340332) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 918833288083767348) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 124807187660848) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 8191291225207982391364) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758472331) (lf 927843783054671879) (lf 13758472331) (lf 13758472331)) (node (lf 12550840499) (lf 1035927977370370102) (lf 12550840499) (lf 12550840499)) (node (lf 22817734676) (lf 6051198665889813790732) (lf 22817734676) (lf 22817734676)) (lf 141304224522429)) (node (node (lf 3825475609) (lf 119854284357639) (lf 3825475609) (lf 3825475609)) (node (lf 8120639543) (lf 112158240014412) (lf 8120639543) (lf 8120639543)) (node (lf 1153043565163249872) (lf 8191183113528157863958) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3309861)) (node (node (lf 87650737709102135901454371) (lf 9297978762848117375020) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11880144576919061954627) (lf 124807187365900) (lf 11880144576919061954627) (lf 11880144576919061954627)) (node (lf 128108541542568) (lf 140750106181670) (lf 128108541542568) (lf 128108541542568)) (lf 3490133))) (node (node (node (lf 1220741) (lf 1144008871808172037) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 1026919679140855860) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 140752723574840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 999920078051590232) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 102263642062906) (lf 2214731791) (lf 2214731791)) (node (lf 101716973740181) (lf 9371864826031473524794) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901657) (lf 1153002877996924942) (lf 8120901657) (lf 8120901657)) (lf 9445881521099197104318)) (node (node (lf 1794203) (lf 125353252028516) (lf 1794203) (lf 1794203)) (node (lf 34638576050203) (lf 9371972923417646891086) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930430971973) (lf 936845484885409824) (lf 59930430971973) (lf 59930430971973)) (lf 3309875)) (node (node (lf 125905692565667) (lf 8412643133699505373228) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 124804502126612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 1153035865627951152) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539301))) (node (node (node (lf 79791760605869320014184452) (lf 98964972896308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243175) (lf 8412553067204515938358) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 17181409403) (lf 114912858300559) (lf 114912858300559)) (lf 974951)) (node (node (lf 1543675923) (lf 112157702848519) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1026922977675739194) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353243) (lf 1153030365788028942) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 14832607387) (lf 1144040758250029158) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 9298194960918998990938) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 140753058463776) (lf 1892455) (lf 1892455)) (lf 3244351)) (node (node (lf 15503515811) (lf 1035922480349102124) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 1022407285701640218) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 990906279579484216) (lf 8389533805) (lf 8389533805)) (lf 3359091))) (node (node (node (lf 1006739467) (lf 927841587856785462) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 8486430115492035936310) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 1022435876628267088) (lf 62127843418185) (lf 62127843418185)) (lf 1007675)) (node (node (lf 12147925139) (lf 1035941173053407310) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 9298086866831360507980) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827023) (lf 1153018271562596372) (lf 1827023) (lf 1827023)) (lf 3211543)) (node (node (lf 14966841499) (lf 1144052852877934716) (lf 14966841499) (lf 14966841499)) (node (lf 17114325179) (lf 9372081021903331885156) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755045) (lf 1153029267752779812) (lf 66527500755045) (lf 66527500755045)) (lf 3227975)) (node (node (lf 11879653543) (lf 819754096281436212) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 124808529051680) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 120960239239248) (lf 7584211047) (lf 7584211047)) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 8043618184630142189620) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 17181728800) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 17181671612) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403029131) (lf 1035927978779656246) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 8412697182392592056374) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 124809335472216) (lf 14027448525) (lf 14027448525)) (lf 2072701)) (node (node (lf 12282175639) (lf 1135020364721520718) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 9298140910026889052236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587343) (lf 1153022669609173012) (lf 17114587343) (lf 17114587343)) (lf 3277083)) (node (node (lf 104463940632718) (lf 8486313016404165951532) (lf 104463940632718) (lf 104463940632718)) (node (lf 2089151) (lf 1144040757646000230) (lf 2089151) (lf 2089151)) (node (lf 66528037642341) (lf 1153035864822644772) (lf 66528037642341) (lf 66528037642341)) (lf 3359055))) (node (node (node (lf 1597579) (lf 1035922481221517356) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 927840487338524724) (lf 1400971) (lf 1400971)) (node (lf 100344827885064449117683724) (lf 103366441852984) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974899) (lf 140752253911108) (lf 974899) (lf 974899))) (node (node (lf 7527046280383705464964) (lf 981886982408585274) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1144014369366868022) (lf 12282388627) (lf 12282388627)) (node (lf 6376071191) (lf 7969732107153134878732) (lf 6376071191) (lf 6376071191)) (lf 2089087)) (node (node (lf 14563877015) (lf 1135026961791287386) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 9372081008709192351820) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140752254075088) (lf 1153018271965249562) (lf 140752254075088) (lf 140752254075088)) (lf 3309863)) (node (node (lf 8338730055520019054755) (lf 8412553061706957799468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1022407284896333838) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 990893084902883376) (lf 909421) (lf 909421)) (lf 3440987))) (node (node (node (lf 319495) (lf 819754097288069172) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 9298194940028278063156) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 124807724630084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549861)) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 927843785873408058) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547588464714) (lf 1153011674090078222) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3195139)) (node (node (lf 14698373275) (lf 1144039658604183652) (lf 14698373275) (lf 14698373275)) (node (lf 11585104749883086422042) (lf 1135020364117442638) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134568224772871192612) (lf 140749836845088) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506485)) (node (node (lf 6641602578041397330052) (lf 8412697176895033917484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302198343) (lf 1022435872601735188) (lf 5302198343) (lf 5302198343)) (node (lf 1941675) (lf 1153043562209460272) (lf 1941675) (lf 1941675)) (lf 3309929))) (node (node (node (lf 1187973) (lf 1135006070465789957) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 9371783759039157452854) (lf 12819161231) (lf 12819161231)) (node (lf 122609439662223) (lf 1022425980218163268) (lf 122609439662223) (lf 122609439662223)) (lf 16577781943)) (node (node (lf 10403094675) (lf 1135019264605519879) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 9298194943326812946490) (lf 34638441930775) (lf 34638441930775)) (node (lf 2072797) (lf 1153049057485979662) (lf 2072797) (lf 2072797)) (lf 3260685)) (node (node (lf 103364428988556) (lf 139646433361927) (lf 103364428988556) (lf 103364428988556)) (node (lf 1135011022429913260) (lf 1135026961187274842) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563297027211302) (lf 7231952429390097743908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473729)) (node (node (lf 2751782949) (lf 1144008871808729132) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 124809334964250) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 999920075904106552) (lf 7315693613) (lf 7315693613)) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 837768494790950964) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1022424878559035428) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8560262132181328658494) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 100064618807350) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 9298140897932261146678) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 140752723837016) (lf 14027432081) (lf 14027432081)) (lf 208915598884972)) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 1026932873280389196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967054545) (lf 999920073488187412) (lf 14967054545) (lf 14967054545)) (lf 3277089)) (node (node (lf 122058542596238) (lf 6863008545114027376684) (lf 122058542596238) (lf 122058542596238)) (node (lf 3825606689) (lf 1144052852273938544) (lf 3825606689) (lf 3825606689)) (node (lf 66527500738601) (lf 140752253648932) (lf 66527500738601) (lf 66527500738601)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 94567060602924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8486484157588052852788) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1022424879901212728) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 140752253927494) (lf 2056437) (lf 2056437))) (node (node (lf 1216014781417381894) (lf 102262098051077) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 31339638579237) (lf 7600977394952135344186) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986733079) (lf 1153018271025725452) (lf 7986733079) (lf 7986733079)) (lf 14093884496544902398014)) (node (node (lf 1269787) (lf 1144034161046044762) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 981897976518230094) (lf 101717040857240) (lf 101717040857240)) (node (lf 811075) (lf 1153035864151556122) (lf 811075) (lf 811075)) (lf 3391789)) (node (node (lf 29140078370853) (lf 9371783753541599313964) (lf 29140078370853) (lf 29140078370853)) (node (lf 5167980613) (lf 1022425976594284558) (lf 5167980613) (lf 5167980613)) (node (lf 909411) (lf 882808892869345328) (lf 909411) (lf 909411)) (lf 3318163))) (node (node (node (lf 1368199) (lf 927840488210939956) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 1144013269855240244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61029271347279) (lf 118759873077336) (lf 61029271347279) (lf 61029271347279)) (lf 8523817079)) (node (node (lf 9731956877) (lf 927853682484691020) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 8486484160886587736122) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 1153022669206519822) (lf 121510733439131) (lf 121510733439131)) (lf 3514795)) (node (node (lf 14698373275) (lf 126452897808486) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 9372081009808703979598) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 120959030247456) (lf 128108474179749) (lf 128108474179749)) (lf 3178809)) (node (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 927851487757353094) (lf 103364160151574) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1859787) (lf 1044938479991849016) (lf 1859787) (lf 1859787)) (lf 3457387))) (node (node (node (lf 1253521) (lf 1144013270325116980) (lf 1253521) (lf 1253521)) (node (lf 1071961176731369614) (lf 8486421108292781178934) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297806) (lf 1022439174357893188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1693419988264484952)) (node (node (lf 12013723795) (lf 1144026463994478599) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 1144016568390123578) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604059) (lf 972858889278324756) (lf 8523604059) (lf 8523604059)) (lf 3244303)) (node (node (lf 990895282450497676) (lf 139646433427461) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8523341879) (lf 9298194966416557129828) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 8560118002699601379364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490115)) (node (node (lf 3288670245) (lf 6863008549512073887796) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 124806381305888) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 1153049060304551992) (lf 16980484325) (lf 16980484325)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 3959775243) (lf 8412634130898297126964) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 1022424878693253158) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913457) (lf 7674737355146901635140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797105876965343236) (lf 1144014369970962486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 1026920778652483638) (lf 3959840803) (lf 3959840803)) (node (lf 119860928987282) (lf 17181728988) (lf 119860928987282) (lf 119860928987282)) (lf 141304224719037)) (node (node (lf 2214797333) (lf 1035947770123173978) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813353) (lf 1035940072535146572) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248788697) (lf 1153018271696814102) (lf 17248788697) (lf 17248788697)) (lf 3178789)) (node (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 175925618933792) (lf 124803965255692) (lf 175925618933792) (lf 175925618933792)) (node (lf 108807751456828358694338600) (lf 8560118003799113007142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391829))) (node (node (node (lf 303109) (lf 94567060668460) (lf 303109) (lf 303109)) (node (lf 11068532859376786292748) (lf 9371927873127721943092) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301325) (lf 120958627897400) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 140752254009424) (lf 2023651) (lf 2023651))) (node (node (lf 1695887) (lf 102262634921989) (lf 1695887) (lf 1695887)) (node (lf 1387139475112869908) (lf 918836586081779770) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1540295950055555094) (lf 140750105968652) (lf 1540295950055555094) (lf 1540295950055555094)) (lf 9445881521099734106334)) (node (node (lf 1269907) (lf 1035953267681312868) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 1026933972255146062) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 140748494503968) (lf 1859779) (lf 1859779)) (lf 3309873)) (node (node (lf 88255274378863047984037892) (lf 918828890037256236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 140752723230734) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 1153025970023153712) (lf 811051) (lf 811051)) (lf 3424613))) (node (node (node (lf 598033) (lf 1026919680013271092) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 7527109351664846848054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 127555966140515) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800679)) (node (node (lf 14026940557) (lf 1035940073407561804) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 9371927876426256826426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224362949183415074970) (lf 7674728318260832927758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211529)) (node (node (lf 14832328853) (lf 1135033558256893959) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021045) (lf 9298185953719744233562) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 120960775290912) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473723)) (node (node (lf 10847144912192706764806) (lf 9298185928430976794668) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1646665) (lf 1022439171270885398) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 1153029269094957112) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441009))) (node (node (node (lf 1646745) (lf 837769590141796359) (lf 1646745) (lf 1646745)) (node (lf 3288703017) (lf 9371864823832450269238) (lf 3288703017) (lf 3288703017)) (node (lf 62127843434573) (lf 124809335324742) (lf 62127843434573) (lf 62127843434573)) (lf 1024123)) (node (node (lf 3556941843) (lf 1026933973664432206) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 8043708269816829296716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114587355) (lf 7674584206371291693076) (lf 17114587355) (lf 17114587355)) (lf 3293461)) (node (node (lf 14966546583) (lf 1144052852273938437) (lf 14966546583) (lf 14966546583)) (node (lf 12819325111) (lf 1144039658134306916) (lf 12819325111) (lf 12819325111)) (node (lf 9076870067985174806694) (lf 140750106165284) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293509)) (node (node (lf 7046832169) (lf 8412535051706494795828) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 124807320944672) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 120959433932868) (lf 16980484269) (lf 16980484269)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 837764097616855084) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 9298077846437966217268) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1022424879364341808) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510795824) (lf 990910678431367236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11611021453) (lf 927843786880041018) (lf 11611021453) (lf 11611021453)) (node (lf 12148170915) (lf 1035927977907241014) (lf 12148170915) (lf 12148170915)) (node (lf 186922882859028) (lf 6789068428839538032652) (lf 186922882859028) (lf 186922882859028)) (lf 9445872513900345131228)) (node (node (lf 5972959257) (lf 119855828041818) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 1135019264605814860) (lf 3825639449) (lf 3825639449)) (node (lf 122060556402896) (lf 1153022669743390742) (lf 122060556402896) (lf 122060556402896)) (lf 3162407)) (node (node (lf 11208532131) (lf 9371765739143089799212) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1022424876948422668) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 1153035864956862502) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063))) (node (node (node (lf 1351813) (lf 1144008872278605868) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 9298185932829023305780) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 140749837393976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859795) (lf 140752254074968) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 1135009369000722437) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995749) (lf 8043708259921224646714) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 1153003977508569102) (lf 8120901705) (lf 8120901705)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 125352379449351) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 1035941171509903438) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930430971941) (lf 140749299908640) (lf 59930430971941) (lf 59930430971941)) (lf 3375413)) (node (node (lf 125906229436579) (lf 927836088755142700) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1022407285298987028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 990910677089189936) (lf 1958125) (lf 1958125)) (lf 3359079))) (node (node (node (lf 1187975) (lf 98965107114036) (lf 1187975) (lf 1187975)) (node (lf 11879637135) (lf 8486340043499488362550) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967751) (lf 17181925564) (lf 131405666967751) (lf 131405666967751)) (lf 7986798647)) (node (node (lf 1812111379) (lf 112159112495180) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9298185936127558189114) (lf 1499191) (lf 1499191)) (node (lf 1810651) (lf 1153035863346249742) (lf 1810651) (lf 1810651)) (lf 3326217)) (node (node (lf 12684796045) (lf 138547391594608) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 9371981937213971415130) (lf 12685058221) (lf 12685058221)) (node (lf 65427989127207) (lf 1153012775078117412) (lf 65427989127207) (lf 65427989127207)) (lf 3350935)) (node (node (lf 127005875298467) (lf 9298194935630231552044) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 1022418280818081818) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 1153035866164822072) (lf 7584194637) (lf 7584194637)) (lf 3391859))) (node (node (node (lf 1812045835) (lf 981884783385329718) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 927841586313281590) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418129) (lf 120960238510160) (lf 62127843418129) (lf 62127843418129)) (lf 2072827)) (node (node (lf 12147957909) (lf 113258624057422) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 9371873843126332932172) (lf 101717107859607) (lf 101717107859607)) (node (lf 2089183) (lf 846777894947979284) (lf 2089183) (lf 2089183)) (lf 3227927)) (node (node (lf 12819030159) (lf 6715425585324827770924) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 126451891175526) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642343) (lf 1153030367264423972) (lf 66528037642343) (lf 66528037642343)) (lf 3375437)) (node (node (lf 12416524455) (lf 9297978767246163886132) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 124809065988128) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 140751448539216) (lf 8523751535) (lf 8523751535)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 8412553066105004310580) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 1022408385884373028) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 140752388063326) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 100064484524086) (lf 10403045515) (lf 10403045515)) (node (lf 97318323159184) (lf 8486484158687564480566) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027448521) (lf 1022439175700070488) (lf 14027448521) (lf 14027448521)) (lf 208915598884972)) (node (node (lf 12282159251) (lf 1135020364117164039) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 9371927886321861476428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967087321) (lf 120958896734228) (lf 14967087321) (lf 14967087321)) (lf 3178785)) (node (node (lf 122056126677134) (lf 810742498443296812) (lf 122056126677134) (lf 122056126677134)) (node (lf 4228325425) (lf 9372081023002843512934) (lf 4228325425) (lf 4228325425)) (node (lf 62129454227529) (lf 990910676283883556) (lf 62129454227529) (lf 62129454227529)) (lf 3408207))) (node (node (node (lf 1335443) (lf 94565516541957) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 9298086853637220974644) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 124807187726392) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811059) (lf 990906280519008326) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 1135007169977974838) (lf 12550824099) (lf 12550824099)) (node (lf 5973270551) (lf 990882087370522636) (lf 5973270551) (lf 5973270551)) (lf 69826975096895)) (node (node (lf 12416393365) (lf 1135026961187028999) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 8412697195586731589710) (lf 101717107974313) (lf 101717107974313)) (node (lf 1859683) (lf 1153022670011826202) (lf 1859683) (lf 1859683)) (lf 3326247)) (node (node (lf 1351717) (lf 837764096207568940) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1022418280012775438) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 8560118009296671146032) (lf 893027) (lf 893027)) (lf 3473755))) (node (node (node (lf 581639) (lf 837768495663366196) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9371981916323250487348) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 108864268427334) (lf 1695823) (lf 1695823)) (lf 16980549813)) (node (node (lf 3288604689) (lf 1144016568389681159) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 9298086856935755857978) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547588464666) (lf 1153012773601722382) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3227907)) (node (node (lf 12550627475) (lf 1144039658738401380) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1144027563506401358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 104466221613088) (lf 130307766132933) (lf 130307766132933)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 981879284283686956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912860231) (lf 124809334915092) (lf 6912860231) (lf 6912860231)) (node (lf 1958115) (lf 855787295641944120) (lf 1958115) (lf 1958115)) (lf 3342697))) (node (node (node (lf 1253509) (lf 1135006071070359604) (lf 1253509) (lf 1253509)) (node (lf 855780697633505422) (lf 7600977392753112088630) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297862) (lf 1022431477776384068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528440295513)) (node (node (lf 12013707411) (lf 1135019265344110668) (lf 12013707411) (lf 12013707411)) (node (lf 65425170178103) (lf 9371981919621785370682) (lf 65425170178103) (lf 65425170178103)) (node (lf 16980353229) (lf 675621310113693716) (lf 16980353229) (lf 16980353229)) (lf 3326221)) (node (node (lf 120956615032972) (lf 139647037456496) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564735) (lf 1144034160576233562) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7674674287159932289060) (lf 131407277777095) (lf 131407277777095)) (lf 3522881)) (node (node (lf 3288670247) (lf 1135001672419835948) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1044959918455324698) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 1044956072177893432) (lf 8389501005) (lf 8389501005)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 9297996781644673400884) (lf 3020251171) (lf 3020251171)) (node (lf 14698520779) (lf 1044959919126413348) (lf 14698520779) (lf 14698520779)) (node (lf 2089199) (lf 1153040264614051902) (lf 2089199) (lf 2089199))) (node (node (lf 1155085) (lf 1135007170581987382) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 9371927874227233570870) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 124809469722718) (lf 941365585509941392) (lf 941365585509941392)) (lf 208915598884972)) (node (node (lf 2214797335) (lf 1026940570734198874) (lf 2214797335) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 9298185946023162839116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248805081) (lf 140752253517844) (lf 17248805081) (lf 17248805081)) (lf 3326241)) (node (node (lf 999903581216882830) (lf 7600878308063751618604) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 175926021652528) (lf 1144052852273938552) (lf 175926021652528) (lf 175926021652528)) (node (lf 66528037642313) (lf 6789194543922755797030) (lf 66528037642313) (lf 66528037642313)) (lf 3260753))) (node (node (node (lf 1089541) (lf 94566053412869) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 981883682330198068) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 972878681226281016) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 1153043563685855302) (lf 2007267) (lf 2007267))) (node (node (lf 1187983) (lf 102263507779642) (lf 1187983) (lf 1187983)) (node (lf 29140480991253) (lf 8043699252721969889338) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540295950055702598) (lf 7231952416195958210572) (lf 1540295950055702598) (lf 1540295950055702598)) (lf 14093884496544365527102)) (node (node (lf 50031738707987) (lf 1144034160575987719) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 9298140911126400680014) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 811043) (lf 1153040262198132762) (lf 811043) (lf 811043)) (lf 3440941)) (node (node (lf 55528894308389) (lf 7600977387255553949740) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778593349) (lf 1022431474152505358) (lf 6778593349) (lf 6778593349)) (node (lf 909387) (lf 120958896963632) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 1630343) (lf 927840488345157684) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1135006070466347060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 124809066807384) (lf 52232238784527) (lf 52232238784527)) (lf 8121147495)) (node (node (lf 11879456911) (lf 981896877879017548) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 981886980865081402) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675210) (lf 140750105985038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 120409073868947) (lf 126452763656294) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 8486529214475047567450) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 140750239547424) (lf 134705543946405) (lf 134705543946405)) (lf 3359035)) (node (node (lf 10846928731713944436742) (lf 8486529189186280128556) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 1022424877619511318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 140750106329144) (lf 1859755) (lf 1859755)) (lf 3285391))) (node (node (node (lf 1384593) (lf 1144013269854748679) (lf 1384593) (lf 1384593)) (node (lf 1071961176731336846) (lf 918834387058524214) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125265038) (lf 1044959921273897028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1693419988264484920)) (node (node (lf 14161207443) (lf 1144026464598868044) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1135009369001230394) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 140747420729364) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 120958896734348) (lf 139646903238776) (lf 120958896734348) (lf 120958896734348)) (node (lf 69823216705591) (lf 9371981942711529554020) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 1153022670682914852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178821)) (node (node (lf 3825541157) (lf 7527091336166825705524) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 124806918242336) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 972881985733853246) (lf 15906676941) (lf 15906676941)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 810742499852582956) (lf 1597573) (lf 1597573)) (node (lf 10994520700901422022666) (lf 8486421107193269551156) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893197963) (lf 1044959919260631078) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 8191246189211708604484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 918836587491065914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92484965266054652776169490) (lf 9298185933928534933558) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973254165) (lf 140752387334238) (lf 5973254165) (lf 5973254165)) (lf 141304224653533)) (node (node (lf 3825410069) (lf 119854284357637) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 9298194953222417596492) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248788689) (lf 7305739397988488773654) (lf 17248788689) (lf 17248788689)) (lf 3195173)) (node (node (lf 3422871587) (lf 819749697698054188) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 828739303894351884) (lf 1597507) (lf 1597507)) (node (lf 128108608659625) (lf 855787294433984550) (lf 128108608659625) (lf 128108608659625)) (lf 3424597))) (node (node (node (lf 565253) (lf 1135001673023848492) (lf 565253) (lf 565253)) (node (lf 11068532857727317475340) (lf 8486529193584326639668) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 120958628094008) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1153043564356943952) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 102263507845178) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 918836586618650682) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 990910674673270796) (lf 1777753) (lf 1777753)) (lf 9445881521099734106302)) (node (node (lf 1269899) (lf 125353251962980) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 1026933972792016974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859747) (lf 120957419438112) (lf 1859747) (lf 1859747)) (lf 3162419)) (node (node (lf 88255274414891845003001860) (lf 9298077842039919706156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 140754333843470) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007659) (lf 1153029268558086192) (lf 1007659) (lf 1007659)) (lf 3457381))) (node (node (node (lf 335897) (lf 1035926879268028468) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 7600896327959819272246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 17181409379) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1040503)) (node (node (lf 14027202705) (lf 1035940073541779532) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 8486529196882861523002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 8191237152325639897102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227913)) (node (node (lf 12684845197) (lf 1135033558995271782) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 9371972930014716657754) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 140751984590880) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506491)) (node (node (lf 12282306727) (lf 9371972904725949218860) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 1044959918186889238) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7969885253729721565240) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 1646761) (lf 837769595309211702) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 8043708257722201391158) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434569) (lf 1022439174492110918) (lf 62127843434569) (lf 62127843434569)) (lf 1040507)) (node (node (lf 3556974613) (lf 1026933973798649934) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 8486430127586663841868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 990882087907393556) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 12819062927) (lf 1144052852743716988) (lf 12819062927) (lf 12819062927)) (node (lf 140200551866551) (lf 1135032458745413732) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908841) (lf 990899681167441956) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 7046897705) (lf 8486322028001467220020) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 124807723647008) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 140750643232836) (lf 15906480301) (lf 15906480301)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 927836090298646572) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 9371864822732938641460) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 140749300326448) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488242360368) (lf 8560262135479863541828) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758505101) (lf 981886979388424197) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 9298194941127789690934) (lf 12148170899) (lf 12148170899)) (node (lf 22817570836) (lf 6124994649384040972300) (lf 22817570836) (lf 22817570836)) (lf 9445872513900345000124)) (node (node (lf 5973155865) (lf 119855693889626) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 1144026463994773580) (lf 8120639541) (lf 8120639541)) (node (lf 140752388325592) (lf 140750106050582) (lf 140752388325592) (lf 140752388325592)) (lf 3211559)) (node (node (lf 11476967587) (lf 7527109346167288709164) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 124809334849548) (lf 13624713411) (lf 13624713411)) (node (lf 1049465172316979368) (lf 140752253665318) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424599))) (node (node (node (lf 1613957) (lf 1144008871808172039) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 9371972909123995729972) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 104466221916222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 140752388325470) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 1135009369605242938) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 8412643141396086767674) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901657) (lf 792711602964267022) (lf 8120901657) (lf 8120901657)) (lf 17249067261)) (node (node (lf 14698111123) (lf 125353386246244) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 1035941172046774350) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 103366441500704) (lf 57731139018789) (lf 57731139018789)) (lf 3391797)) (node (node (lf 99517413531813) (lf 927836089292013612) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 103364025933844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941731) (lf 1153040263674527792) (lf 1941731) (lf 1941731)) (lf 3408231))) (node (node (node (lf 1253511) (lf 98964972961844) (lf 1253511) (lf 1253511)) (node (lf 16040468647) (lf 837769593765707830) (lf 16040468647) (lf 16040468647)) (node (lf 114912858267791) (lf 1022424880303865918) (lf 114912858267791) (lf 114912858267791)) (lf 974903)) (node (node (lf 1812127763) (lf 112158239719431) (lf 1812127763) (lf 1812127763)) (node (lf 31339772796967) (lf 9371972912422530613306) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1153040261392826382) (lf 16980353243) (lf 16980353243)) (lf 3178765)) (node (node (lf 14832279693) (lf 138547525812336) (lf 14832279693) (lf 14832279693)) (node (lf 139100905971885) (lf 119854821408858) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 6789194542823244169252) (lf 57731273252903) (lf 57731273252903)) (lf 3375425)) (node (node (lf 15503646887) (lf 9371981911925203976236) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 103364428587034) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 990910677626060856) (lf 7584194605) (lf 7584194605)) (lf 3424627))) (node (node (node (lf 2885787659) (lf 1026920777309929477) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 927841586850152502) (lf 7583703057) (lf 7583703057)) (node (lf 12396576851988690042896) (lf 124809335406672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2089211)) (node (node (lf 810731505810817156) (lf 113258758275150) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617327796375) (lf 8412697194487219961932) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612367) (lf 7674674278363839266836) (lf 140202699612367) (lf 140202699612367)) (lf 3277079)) (node (node (lf 14966513807) (lf 6862999537914772619308) (lf 14966513807) (lf 14966513807)) (node (lf 1564855) (lf 1135033558256975974) (lf 1564855) (lf 1564855)) (node (lf 62129454243913) (lf 7969930278730879074340) (lf 62129454243913) (lf 62129454243913)) (lf 3440973)) (node (node (lf 15637749927) (lf 9371765743541136310324) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 15235514400) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 120960776110168) (lf 7584211023) (lf 7584211023)) (lf 3416479))))) (node (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 8486340042399976734772) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 103365099675684) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 140753059151976) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 100064484589622) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 981884781841825846) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1044959922616074328) (lf 14027448465) (lf 14027448465)) (lf 208915598884972)) (node (node (lf 819738705199775878) (lf 1135020364855738446) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 8486529206778466173004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087313) (lf 140750106034196) (lf 14967087313) (lf 14967087313)) (lf 3211553)) (node (node (lf 122058542629014) (lf 810742498980167724) (lf 122058542629014) (lf 122058542629014)) (node (lf 4228325409) (lf 138546787582064) (lf 4228325409) (lf 4228325409)) (node (lf 62129454227497) (lf 8191327236412815376420) (lf 62129454227497) (lf 62129454227497)) (lf 3457359))) (node (node (node (lf 1597587) (lf 94566926385196) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 9371873829932193398836) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 855785090914435128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1666398940256026674) (lf 1153035867104346182) (lf 1666398940256026674) (lf 1666398940256026674))) (node (node (lf 1215980696489771014) (lf 1035930177802911802) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550824083) (lf 1144014369366933558) (lf 12550824083) (lf 12550824083)) (node (lf 7986733127) (lf 8191093036038052151308) (lf 7986733127) (lf 7986733127)) (lf 14093884496544902529118)) (node (node (lf 14563877013) (lf 1135026961925505114) (lf 14563877013) (lf 14563877013)) (node (lf 833265998702641304) (lf 8486484171881704013902) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 140750106083354) (lf 827491) (lf 827491)) (lf 3162411)) (node (node (lf 29140078338083) (lf 837764096744439852) (lf 29140078338083) (lf 29140078338083)) (node (lf 5167947843) (lf 103363623280654) (lf 5167947843) (lf 5167947843)) (node (lf 893003) (lf 1153022671488221232) (lf 893003) (lf 893003)) (lf 3490139))) (node (node (node (lf 1171591) (lf 837768495797583924) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 98964100481076) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 114361826566224) (lf 52232238784583) (lf 52232238784583)) (lf 16443547829)) (node (node (lf 5436088337) (lf 1144016568994218042) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 9371873833230728282170) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547386998810) (lf 7674638246268285353998) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3260675)) (node (node (lf 14698111123) (lf 126452763590758) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1135020364117508174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644037) (lf 14765490208) (lf 134705812644037) (lf 134705812644037)) (lf 3408183)) (node (node (lf 8412526037914533249156) (lf 981879284820557868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 140752723279892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 882808893406216248) (lf 1958091) (lf 1958091)) (lf 3359083))) (node (node (node (lf 1384581) (lf 1135006070465789959) (lf 1384581) (lf 1384581)) (node (lf 1071961176731369638) (lf 8043699250522946633782) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191291231262545068174) (lf 1022435875822960708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528440295481)) (node (node (lf 14161191059) (lf 1144026463994478597) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 102262635364410) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 6789077440436839301140) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 120958896783508) (lf 138547391594616) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228341815) (lf 9372081016405773746266) (lf 4228341815) (lf 4228341815)) (node (lf 128108608413863) (lf 7969822192339821985828) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 3825541159) (lf 1144008871808794668) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 124805575901216) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 140752253812792) (lf 8389500973) (lf 8389500973)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 9371783757939645825076) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 140752723410980) (lf 13758980235) (lf 13758980235)) (node (lf 1958095) (lf 999920076306759742) (lf 1958095) (lf 1958095))) (node (node (lf 42334217707533) (lf 1135007170716205110) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 127558584336488) (lf 14698569923) (lf 14698569923)) (lf 25502392428)) (node (node (lf 3825410071) (lf 1026940570868416602) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371972922318135263308) (lf 1515577) (lf 1515577)) (node (lf 17248805073) (lf 828744798566613014) (lf 17248805073) (lf 17248805073)) (lf 3359011)) (node (node (lf 158331889188880) (lf 8043600165833586163756) (lf 158331889188880) (lf 158331889188880)) (node (lf 175926021652512) (lf 16845865059) (lf 175926021652512) (lf 175926021652512)) (node (lf 66528037642281) (lf 8560081975002093977638) (lf 66528037642281) (lf 66528037642281)) (lf 3342673))) (node (node (node (lf 106501) (lf 94566926450732) (lf 106501) (lf 106501)) (node (lf 11068262641749675245580) (lf 981883682867068980) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323589) (lf 1022435875017654328) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 1153049061244076102) (lf 2007251) (lf 2007251))) (node (node (lf 1171595) (lf 102262098051079) (lf 1171595) (lf 1171595)) (node (lf 31339638464533) (lf 8412634134196832010298) (lf 31339638464533) (lf 31339638464533)) (node (lf 1540295950055702550) (lf 990893082486964236) (lf 1540295950055702550) (lf 1540295950055702550)) (lf 115457101795695841518534718)) (node (node (lf 50031738707979) (lf 1144034161180262490) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040758936) (lf 9371927887421373104206) (lf 101717040758936) (lf 101717040758936)) (node (lf 1876195) (lf 140752253567002) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778626117) (lf 124809334865934) (lf 6778626117) (lf 6778626117)) (node (lf 909355) (lf 1044938479454978096) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 335879) (lf 981883683739484212) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 1144013269855305780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 14765490275) (lf 52232104501263) (lf 52232104501263)) (lf 991351)) (node (node (lf 14026940559) (lf 1026932874152804428) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 981886981401952314) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 1153025967741452302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 10403094669) (lf 126452897874022) (lf 10403094669) (lf 10403094669)) (node (lf 103916399665325) (lf 1026940569324912730) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 140750776483872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391803)) (node (node (lf 10847144904496058220550) (lf 1026915280557473836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035937878814244998) (lf 1022425977131155478) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056395) (lf 1153025970560024632) (lf 2056395) (lf 2056395)) (lf 3375473))) (node (node (node (lf 1646737) (lf 1144013270459334708) (lf 1646737) (lf 1646737)) (node (lf 1071961176328683662) (lf 918834387595395126) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 140752723673156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693419988264353848)) (node (node (lf 7748434236364146507923) (lf 981897977390645326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 1144016568390189114) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523604047) (lf 6789140490831622602772) (lf 8523604047) (lf 8523604047)) (lf 3293455)) (node (node (lf 10403111055) (lf 139646433427463) (lf 10403111055) (lf 10403111055)) (node (lf 1432213954964701238) (lf 125352379547748) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 8781695141208057757862) (lf 855787294299766820) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195205)) (node (node (lf 7046766629) (lf 7600878312461798129716) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 12617277472) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 120959031279678) (lf 15906676909) (lf 15906676909)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 810742499986800684) (lf 1138823) (lf 1138823)) (node (lf 1417387) (lf 918833287546896436) (lf 1417387) (lf 1417387)) (node (lf 14698504387) (lf 103365904982064) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 8560181070686570725444) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797121270329483268) (lf 927843786745823290) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282405043) (lf 9371972910223507357750) (lf 12282405043) (lf 12282405043)) (node (lf 22817734724) (lf 140753059471464) (lf 22817734724) (lf 22817734724)) (lf 141304224653501)) (node (node (lf 5972893717) (lf 119855693824090) (lf 5972893717) (lf 5972893717)) (node (lf 3825655833) (lf 9371981929517390020684) (lf 3825655833) (lf 3825655833)) (node (lf 17248755921) (lf 7969822184643240591382) (lf 17248755921) (lf 17248755921)) (lf 3227941)) (node (node (lf 3422904355) (lf 819749698234925100) (lf 3422904355) (lf 3422904355)) (node (lf 4765294659) (lf 103363489062924) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542600) (lf 120958896881702) (lf 128108541542600) (lf 128108541542600)) (lf 3473749))) (node (node (node (lf 1155205) (lf 1135001673158066220) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786243596) (lf 1026919678603984948) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 140749837197368) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1153049061915164752) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 102262634921991) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 9298077849736501100602) (lf 101716973740197) (lf 101716973740197)) (node (lf 991321) (lf 140752253452300) (lf 991321) (lf 991321)) (lf 9445881521099733975230)) (node (node (lf 1532059) (lf 125353386180708) (lf 1532059) (lf 1532059)) (node (lf 34638576115739) (lf 9298185947122674466894) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 103365904564256) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 99517413499043) (lf 9371864818334892130348) (lf 99517413499043) (lf 99517413499043)) (node (lf 918844288368394372) (lf 1022401787740766228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 614443) (lf 1153030368069730352) (lf 614443) (lf 614443)) (lf 3506533))) (node (node (node (lf 598057) (lf 1035926879402246196) (lf 598057) (lf 598057)) (node (lf 11879669903) (lf 8043618185729653817398) (lf 11879669903) (lf 11879669903)) (node (lf 114912858300615) (lf 17181728956) (lf 114912858300615) (lf 114912858300615)) (lf 8523800631)) (node (node (lf 1204243) (lf 112159112429644) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1026922977138868282) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853197) (lf 1153029266276384782) (lf 14832853197) (lf 14832853197)) (lf 3260681)) (node (node (lf 14832328845) (lf 1144040758115811430) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021037) (lf 1035947768579670106) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 17181671456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522875)) (node (node (lf 12282290339) (lf 1035922479812231212) (lf 12282290339) (lf 12282290339)) (node (lf 5436416071) (lf 124804904779802) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 8191246182614638837816) (lf 7584194661) (lf 7584194661)) (lf 3482023))) (node (node (node (lf 7379454317793767374980) (lf 918834388467810358) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 8412643139197063512118) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434513) (lf 1044959921408114758) (lf 62127843434513) (lf 62127843434513)) (lf 1007707)) (node (node (lf 10182836929063844724740) (lf 1035941172919189582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 927853680941187148) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587343) (lf 8191093040436098662420) (lf 17114587343) (lf 17114587343)) (lf 3162391)) (node (node (lf 14966546575) (lf 1144052852273938439) (lf 14966546575) (lf 14966546575)) (node (lf 1564859) (lf 1144039658134372452) (lf 1564859) (lf 1564859)) (node (lf 62129454243941) (lf 8191237164420267802660) (lf 62129454243941) (lf 62129454243941)) (lf 3162439)) (node (node (lf 11342766245) (lf 819754095744565300) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 124807857881120) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 140750777450566) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 981879285827190828) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 8043708256622689763380) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 140752723509296) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 999920076709412932) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552868493) (lf 981886982274367546) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 100063612108854) (lf 12550856883) (lf 12550856883)) (node (lf 6376071239) (lf 6789140486433576091660) (lf 6376071239) (lf 6376071239)) (lf 9445872513899808129212)) (node (node (lf 10268893333) (lf 119855828107354) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 1135019264605880396) (lf 8120639529) (lf 8120639529)) (node (lf 140752388325584) (lf 140752253534230) (lf 140752388325584) (lf 140752388325584)) (lf 3227943)) (node (node (lf 12013838499) (lf 7600896322462261133356) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 140752723214348) (lf 14161584323) (lf 14161584323)) (node (lf 128108541313192) (lf 846777896827027504) (lf 128108541313192) (lf 128108541313192)) (lf 3359067))) (node (node (node (lf 122887) (lf 1144008872412823596) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 1035926877858742324) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 124807321976894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1728691) (lf 140753059414120) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1135009369000722439) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 8486430117691059191866) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564262040) (lf 936826793187606542) (lf 14564262040) (lf 14564262040)) (lf 17249059068)) (node (node (lf 12550627467) (lf 1135032459349426276) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 9371981930616901648462) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134568226422340206660) (lf 972878680487821344) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3424565)) (node (node (lf 125906229469349) (lf 9298086849239174463532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649892996) (lf 124807187431444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2056429) (lf 1044956071641022512) (lf 2056429) (lf 2056429)) (lf 3424615))) (node (node (node (lf 1384583) (lf 98964099989511) (lf 1384583) (lf 1384583)) (node (lf 12819243151) (lf 837769594302578742) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967695) (lf 140750239850558) (lf 131405666967695) (lf 131405666967695)) (lf 17114783975)) (node (node (lf 3422773267) (lf 1135019264605519877) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796951) (lf 1035930176393625658) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353229) (lf 140752253468686) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 14832607381) (lf 139646433361925) (lf 14832607381) (lf 14832607381)) (node (lf 16980091061) (lf 1135026961187209306) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 8560081973902582349860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408193)) (node (node (lf 8486322021408760414342) (lf 94566053969964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 124807187480602) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 8191327247407931654200) (lf 8389501029) (lf 8389501029)) (lf 3473779))) (node (node (node (lf 1812062219) (lf 1026920779524898870) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 9298086854736732602422) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226540187664) (lf 1044959922079203408) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056411)) (node (node (lf 1237015) (lf 113258624122958) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 981896876469731404) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070927) (lf 7969822183543728963604) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 14966841495) (lf 8043591158634331406380) (lf 14966841495) (lf 14966841495)) (node (lf 17114325175) (lf 1144040757645934694) (lf 17114325175) (lf 17114325175)) (node (lf 62129454243881) (lf 990906278237306916) (lf 62129454243881) (lf 62129454243881)) (lf 3457357)) (node (node (lf 11879653541) (lf 7527109350565335220276) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 127558583386144) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 140751985410136) (lf 8523735143) (lf 8523735143)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p28270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ad67a18a4d04421a047a28eb50a5e14c431e8a3914820d342ef83651df93ad633a8f49145e022434082211d6a130a7a4cf43149a088433a86811e923c4440386cf0ff21a227a5c5cb0c76134a7a4c5f70c06174c2098a229e8f0f142af4f4584420224340886110ba04ec0a1813f145e3b7c7288eb587fa100c75a85d29e870d647a0c13704423cfe340837706913cf62cc8f3b840a0cc279cc5f70bfe3cde13781dd14813cd62788a229e67102421c4f3187ea01da0a6c6811c920d2c72582a5054e0532735c18f02621c14380c7f50e011b5e36b80589c931a042e88225044e39223e4c7c90ffa1e12346c68d1cd53cb62b3859c9e43040c03b4e7f8d9e1ca2346cf2d149a1a34517867701123c84270879f14321b3c2f28e7e9e5f17ec3534f2d89c639aa76dc7cb0b7139ae73580891c791a360a186810d1a1064741c4db09a11a367418a4d0d1a103450c85e51db61b3c793c7f90d1d3b6e403868d0b8e21744308eeb0d023c9c1a683651d06293473580891e56293c35986351db51a3642e88611dd61a04793834d06ca3a0c52686731cd6022426884d509ae18d42478a190bca1a343fc86cf100e3cac52786b30c1618145118a4107a20f147164f2b8ce619543554f278d0217441128e469dd71a0431f82a5054e3bac26a4e6b9cd628bc792c3771d931a0426d814309a2133c2e8863f06991fee36487fa9d071a0426c84d1099e17043178ec89cdf11cc30d4e6b9e4a3a0c09586811cde086c1aa834b0c621afc2718e6a9cdf3c945278e6f1e4e2862794c7f90d9e1e7c7284f27880219dc0448a470bf63c4473a84c29cdf19dc741812b1e4a293c4c38f271cde17c435f4f2781121a0429785310b9a18f451c8a410696178c32985ff06b21a9c7638a4c9cdf261c7928a4f1d0604ac33b8f271cde29342f38ec71e2139be270868106b21a843188e6e9e4f1a042fb86031446102411085d29e4b3a0c791c12b1e031a041108f009e43138450c8f1f88023942781c2211e053c76059846a9e371a0c35f4eff826e3bfa78cc68104420de430683450c6e1aea789c5f501420942741cf13149a291c2ec867701123a0a78bc8090f3d3c5633b84c49e2719dc04486bd149e291c2fd8f1110161b243d084c49e230224787c6550d4d3c3633a86ac9e17180c3564f098ff61ff43af4f078cae1aaa782c5a70d093c0e09b86811e030dec1a6863708293bfe340829f06e60d1a754c68106f61aea739c68106ee0d32044c2211ce6022452784e70d020dec35d86371d5139ce0448a4f09ce1a042e3860b144613a4517814b06f639cc1a644158d020dec30686ba81131a041bb8ea910c2217415282a7082a02242088a2f09da288a20ac63f09ce1a042758eff09aa28ba208c415082200aa77fc4eb029628ba77ec6750d0a3adc77dc6750ca617fc35445638a52158a77cc5e50d1d022620b841909ce1a04430885d011200ac2488eda9def0de435a4ef586fe1ad2779ce570d4d1e9e36787c70b711b2e36587a69de31794777c4ed0cea1a143fc86cf0f3e39b2776c7fd0f41053620c8eea811302240a68eeb882e00aa774c40f081600aa773c6a71ceb39d43d04ee584ee1862771c5770ac13b863df880c9dbf14cc29a802a9dbb17c43438a4c9db7136c2674ed98caa13bc353477f8fae1dfa76bc4df0be21a7a76ac6191da71fec3fe87d09da339343e74ecf90121f3a766c5f51d2d3b2e33a8ec69d930d643504ec79d02201a762c5fb1d8719d43544ec184ee186a75fc68106ee08847544ebd8a5e190c2f585509d7714bc2f78e969d7302841274eb79d4a201a75ac60f14451efe3f687be86570cac2dc4eb38b721e943eb87ca9d6302841294eaf851e0cf2353c6750d4d3ab623886169d5704a41984ea9826e0d32741ce8309893a9e3cf8ea590121fe2751c0e101f91b5e3e686d69d430e6c1e642d9807607dc0cd81c6859f0b3c31882d881cf1fdc38340e581ce03943204e9f85320d1274ec297060d39163318e449d3700e409280769d1f159c1f78e8e9d33066c0e2446188c20e841e54e978d02086c2e94e958812174a746c2171d19092601b8249086a028a747c04b1d1d3a4e02581fb00ed3a4610b85f5081a174a747c1df00520f3a746c60904d13a2e02683ef00ed35666ac8e898c2a3542121c24305091c563fb87149d0f07dc025819b03bd1dde3fa87769d0b122403b4e838f3e3a063678e7f8ff21a3273ec3f900ed39ee73d868d0ff21b3c3a687d9067a16cc3134e7b8b4a16a4313833d1cf31f743f687508293183c2374147828e05240154e7790121d3273ac6c9101539ce31f84d49c8f391c26a4e71816609aa730c5270bc639822a7c52f0a9d39be1bb83469cdb19d420184c28ecb204c1c886cd8d9a1d92735c5f30d4139a61d9802a9cc719d4734474f8cea398c36787f91cbe1d3c364880b1cd31ab42d186869ccf202c732c7fd0e9d398e33a874d100e0cfc31186aa9cc306bc2a14e5f868216a43434e5d87ea167a72dc6750f3e1e8436786c90ff2202c34285a30d4d396610d83489caf16e4405832b8ffa1f22194c32b00e20ca272ac28f0685394e18e866e9ca319dc2614e4f8eba393640488068d17179c3454e4b89a618fc1a54e4989a6391e247849100553916298860903ba15ca721c6610d75166603580710509165e2cb80750b31) (ReplayFast.packedGroup 6 0x19ec34d4f7f8ce63dfa7b6c03b1ed91b06360800c9f0f0f3c29983a30c813e162e685cb01163b7a041c16d02ce020c0514f838bfe158222bc45707420f327c0c5e3035e08c27bfc6770cea2d9a7bec5270a522daa7bdc129064d3db602f801b038d1d5e3ab87671ed93a063398e809eb739343d74e7f8ce63d6a3a6ce7f0e993c9e2ef8f269ef3177c343c6730d0d3dde3a0872f8fae1cba7bac36b10313dce6b98d07055e37327b8c4031ca130265df8c09055e3092380c70102611a263398688898b13ac2624f5b8d0e3a967528f5a8f0f1f5c3c34e819d021d327b5c1af1ed53dbe14582b09edb204c77d4f6b8bc6149c14483110a823da615887b58f6a1f5c3a04f67841e1e0a7b2c7b30fda1cb27b1c28906220bc273cce790c4d30560f18c148dbf1b7c02c4f6180b21b7c04b4f5f9cee1d727aec7d70f693d5e27c8520815700fc0554f558bfe157a36ac7e50daa0162386c78f031e1d6c3864ec788fe3b1c02c4ecb80b23b2c0d84f538f661fb43ff4f51824201da37bc7f50ded1f6e3fe87db0c4d3c160c78f050df51bc63fb86f09e97016404886df9dba1b4a073c0e70dbd3ce6023804b04d13cde1b38aa89e6b0a2c14789fa8e931fb43a447dd8fda1f74313473d8ffa1cf2788c7050dcf1fd43734f058fca1c2277bc4eb09de2cb2779c36906d629823c4c7891dbb1fdc36f4ecf80b206cc765c7150da53b1e36a87e50f151c5e3f28716928b250c4a280769d6b033c03b4e4f9c9e0e32757c12900ed3a0e10783409cb3043c08e84ae9cab3c147284df987460f2a694c67f0c16104c35d86350999201e33f84d1099e171c78847cb9e96134c2e98491091e08743e4c21900551f1e09b879f86aa39623cec2a7054a3ba2352c67d0c1a3bda2dcc7570ece1ea2044c0890d1a282a261c7ed0f3902262618a4d0be228643528a2f0b720ffc51184f1011116e62618a4d0be6261c10785eb1472149c2f88a19148e19e42ea879f144617f423985b90f8e20243d7877b0f9e186c1d78543045a108a3cfc6a5145e130c52685f3130e083c2f58a390a4e291c33c85d50112139c27e8a4f0bf61e7a044c4c3149a17c450c85eb14720ebc3528a2f098629342f885eb011217042df885d09ba133424783bd1c451a962618a4d0be2286420085f3130e083c2f58a390a4e291c33c85d50f96293c3e486a5144617f423985b90c2e3b3c3e346a58baa19e42618a4d148e17ac51c85270be6261c10785f1143210043e58a4f0a061a923e4c6a509ce130c52685f1143210042f98987041e17ac51c8527148e19e42ea85bd0b7615d42bb8a410cbe15ac1e087c909ee288a3e4c5fd08e616e43e484508d4b130c52685f1143210042f98987041e17ac51c8527148e19e404485d50b7e16ec3e58a4f0d661a9432f875314821f5c2fc8eda8f9717ec275879f8caa3bca352c4c3149a17cc4c3820f0cf202242df85bb0d721acc1b286610d491aa606a80768d0b1d9c3ab44c389861a1427d8a4e8d0b130c2738a470cf217542fd86551d8e1a9a261c7cb149e1a143fc8809100e130c3548a2f0f3e188c1b48f508f3f291c2fd8f528d53291c34ac5fb099713ac78744c38d2a261c52387cb149e17d450c86850ff22024403879f0ffe1fb43ee85fb0bde19e404484cb145e100427584c2899728e42938a190cf2217424783bd0caa0ebc35486271c460cdc2658d288f831f5c3e047cb811216fc2dd86b30cc227e414786490d720d94356c6791cf51a5633c85d51d021d3434a8a2f0d5a293c40387cb09fe3d5c76c8a228f971a5451785c10b7e04e474146cf8cf20db475746ad841e140472a8eb513f11a563a6820f0cf202242df85bb0d2a293c27d86b91d6a0d94352ceaf13f11a5610786790b861a541b2836d13f21a943018f390166288a352c7c706ca201c3dd85d50b8616ec3568a190bda28e452385270b72100c51180b31e1e09bc35281cb03ba3b8c52046ad8baa170c2dd84011de216e4511852901663cda34ac20f0e9a19e419e8623100e13ac3554089948e1b3c52780890d2a13ac51740898d9e293c2fd8089141619d43e583690d591f2e3678a4f0cea175440388090ff21f2c76e8a188f97203c3eb87cb0d9e293c2fd8695145e022450586750baa10047658a4d0bd617cc51c89870a4e083c2dc46959eaa291c2f585f10d2e1a5451c8a19075e17042df885d1be60ef41df848f07e213346fc84731e693d567aa8a4c9eb7201c3a68f598cea1aa4311833c9eaf180c79a4f558d9e293c0448a0b0d0a3d542fd8a469ea719d47a94f558ff2202440386cf149e022450586750caa3d4e1b486a89ea319e42e085bf09aa04ac342833f1e9f39dc3fc4f4d8c323d2613882669cab0a3c33c85c10b7e16ec72a833d02560d9426a8f118c6a1aea75ac5bf0b763ad2367c68d141616fc2dd86bd149a1a143ff87f90fda20243ee874d09f61b3c3c189f91d6b0e0472147838cf20d9c75746cf8b660e0c33c85bf0b761aec721864913f20a3c31346858cf21754342468d8112293c27d868c8d9320243c140898112288c3018eb50f421b244058f1081133ad43d086c910161e7c36787f91e86293411080891e22398c1b2836b13f202cc79c4eb58cea022475a8f110b5a3d242618a2e9e933ad47888603144613fc3464eb59d6a17547a18ecb14993d1632985ff0d4d)) (q (ReplayFast.packedGroup 6 0xcf2825c0dd020134e605d80b91a71412603f80a8997b031c05e8cbc99e300c401a803319e1411e1f18c7ea08b0b6c19747f787d21fda821c795101941060c881b0a07f08fc0e2503d8a660f3a259c3c1096540ce14f9032a0771cfc15950398442402a81bc37904421a9431b834ca01f1784807503585160cfa819c371206308841a6502f8a4e1f72816c401084d40ae32586aaa00b0a7c1b89004a0530774186502786220a241795005844240121a2c21b06aa0d12731c8111006398a812c5c90699408e14f8640a04306942a0501f87f6168280ec1af0a81406e14487dc8f9b198430687cca03319343ee5017842e09aa80ac6470c81404e10b85d2a02306bc1584ffb8bca3fea807c3af0a8540360e082d69fbb0d4414c8fdca0170d4474f5009863219ba7cec6471f39401e3438eb70d5540161a681590689400e32b86511711400625b84969fff17947834ffd838215427fdc5e713613fe6294865b0fb93fde3ca866e9feb1c9c3fc4ff38daa1baa7f8c28f067d3fbe3a286269fdb15d42a84feb8b561a9a7f4c3c900553eb61aa8fac9fcf07042f785569fcb169c343414d828605327f1c5f306c21a827f0c60f0ba53f7e3ca87509fbb08841a54fdb8d9620443554fd984363a7a758c40d1d613f5e32f86050d653f562fa80a1087d396e3f28e5b1ca2202c7ea47678ece1e2a7eac5ad0d4d3f4e2ba83c10ad53f4675b86869f9f18242b54fcd833e070a7e5c39b07953f263438f4f067d3ee61d7849708421dfc3cb4fa38c9e3e8c25b8e5107821e8c7dc856a9f8f12dc7254f8f89be3e3a7e2c3fb0ad53f0e7768e508a33138c28c4fc1896e12b27dfc5eb0c861a6a7dec7df0cd63eee3cd87e69f731e542ba866a9f6f1f6c4054fb5861e0b4239bc6cb0e6d3e4e2f58f929c970ebc7254fb38ff61fa27d8c2090b353ebe2bc866c9f5b086c1a54fab8412167a7d4c35106950c9e10283269f4f1b4c7d2c72303993e8e25b8e51095a130c3d14fa18af2391e2f08e469c97392c78f4f9f8906137c28f4f9d83820b427cdc80b1f333bb478f4f9783ea079c3ea47e59dda1fec3f24f958d861ba27c9c6430a9d3e461ac84e30d393e3e2f8869a9f1b170434d4f8b8c1a1ae27c4c53f1f07125c7b0c7990f6d3d562098e6c9e8f179478f8f079d4e1a1a77ac41309b2133276dc7870f493ac626b84cc9d07182c27b86b29cdb136c2664e5f83fe072272ac2070b35392e24b878f0f45391e1d7853e9013081c2cf47fd898612b2233c5c708cd1fde1cd83ce8feb1b0436347ed896e19aa3f5c02f1ec11f2e33f87ca8fcb19cc72a47e38cfe391a3f0c6731cbd1f7e32c8f468fb31a0472547d789da39b23eac5291f051f3633e8ef48f8b14a47aa44c58cea13123e1c6791d051eee2fa8eb08f6319d4783424381a2090a1a0c679068114fe293853e81ef00c407b455f8a52157a0d9c033036506d601981b4836300cc0d843b1806a0ec204ac02f012902460178090812700bc0494097805e025a080c0410201029e01f80a6815300fc05441cf8086073a0e8c04303a1073602181cc83a7010c0e943c7808a0f1a355c6750d55158629485608e571ff439547938ffa1e4a3d6c7fd0f611c9e40487268e23202438846d990121b623cdc8090f751e36404879a801b1f3400647218f9a1c82371c7cd0dc51bb63e686ec8ef31f343c646c58fca1b123b8c7e50ee11c7e3f2871e8df71f9437d47678fca1de23a2c7670e891cc63b3873087331eb41cc47998f5a1e623c0c7ad0f011ece3eb8eda8f571f5c3ea41998fda06623cac7ed0fd51cfe3f6873e8f1f1fb43ca47758fda1eca3adc75b0ee91dbe3ad87c48ed71d6c3c746db8f561b6a3b4c7ab0f851cce3d587328e471eac39147198f561c62361c7f70d851ce63fb876e8e1f1fd438742158fea0852360c7f50d811c6e3fa871a8c4f1f8c31347378fc2189a39ac7df0c4d1c9e3ec862687331dac1cc47118ed20e6214ac73705291c3e39a82948db71ce414a42158e4e08520ccc71103311b66387819880b31b6c02c46d38db20162368c6d300b11b1e3688058801b1b1c00646c58d8a0032361c6c300193c2e1d785e1084e023412981a50a853b8e2fc85291dc51e8640587fd0f4213226fcc6751e150cf633c833c867f19e419f43438cf20d0a357c6750d5d132633b84c8898f19dc26345418a4e15022a1c5270a85115e02684569a5301346fc479f8d021e7a3e3c6810f8d13f627e8d289d4700e47514ea1809a3a8276bc67b1dad3b663018ed89d3f1a0474f4461809a118274cc1f71d313a3e0fe8e8e8493034c12441df8096077a1e7c04d079d0f4602683d0879b01341e643cb809a0f2a35bc67d0d6d1ad633e86b48d7319f435c46b38cfa1aca35dc67d0d75390e33e8e42838b00ec0e244d18cfe1342267c67f099d0d36340834c89ab19fc26a44cd8cfe1332269c67f09a51a7633d869c834714d40d145738a6215ca083c049020d028e01b80a281fb00e407e45518a5e15422aac52f0aa915c629885708adf14c42b7456d8a6215b22b5c5310ad5070e01d81c2839300ec0e441c78076071a1dcc03d07710ede01e83b6877b00f41de43bb807a0eea1dfc03d077d0d163408344868f1a041a343498d020d221a5c68106951a2e339868a8aa714bc2a945578a5e155a350c67b0d411a7e33d869e8d37) (ReplayFast.packedGroup 6 0x1eb63d687bc983330641c58c24a297021476f4bad81722eb28a4c61517f1451e3bb83c6812f107c0618096a28b042c06c8100a26f097c5d44c7f8a6231fc1d78b19162715dc5894c7f8b0615e41d78b10982b14bc2988a35147215ec51b4c0da26e31b41ee8c7e980b301460a8c0c9787046c0898bc2a2870bec0ef5141807600dc129513f817e44f603d8090a27714bc29a90649f133e245204c0583de07a46025139806a00cc605513787ca0f846324ecb83223b2a840c6f1210144d621b83bca26700c401a8bc0a2630b1461c512f87da333a851c77f08494256036806b066140f6039807506613ff62eb90a29f1315dc5234f5f817e01ec04880e781ce063a61cc52f0a6a30e2796ce770e752ede5ed8bd9055e2eda671c5e1075e3e22645cc6f092a322a66bc52f0a660eea667c5312079332e732833c990b0c3c1c64c758e361b1a61cc201038d300e6018c390716307a5e9cc75190a12945e94cc586c2330e32186a09973182c2818e42976b0d9c7b38f5f07212ece2fd864b1d8524ee3238ffc81db01040768cba8a9b16ec2e1826a8a8f17bc2a7442d8246041a076c043198a011466c80ed085a0bec66585470c8e1fdc66e893b07de0fa4671854d19ad24ee3238043198a011466c885f19ae2ecc671854d9276330c24a82cd1971151e0228cd90a8e1fdc66e45479d4632e40228cd9092a335c1f48ea3197203b40228cd90736217c2a3854d19c52ece0fe8f2c927719a429e893a90bf0e6c1dd442d808a33645d98cdd085a01cc1f4810719ae038424a8cb8885b2ecc66e804519b2010c6628e8f19c6217c083811f1972125466b8cdf07363f2c1db84f9085a148242fc0ed004e038465c854d0c8e0eec24a8cd68a9b03b40218cc5212a332c334885f092a0abc66b8cc30a9a0eea5d9c0450fee3362076c04519b203b43fbc1230ad30fb425f40ed9982010c66287f701da0bfc17d8ccf070e332a076c04519b22ecc5da8043198a15a40768ccb07160e1c6648259199d44b6664838b199544ae3838f578de203da076c121212a041c14e80ed0c811fde66e8043198a011466c8bb517661fdc66b8f571d0e3a3c661855519c614f425b893a9eaf012418082fd0c823e1c1d183eb1eae0f42894c1fb03bd449e65c82af19953a8e08f8ea2a24b066c0e151238aae080c2a751218bda0ecc2ab511f8bea094a0c6c049008e06323f1c14b09ab13543f1511d881a135c26847e382961f8c1a644d58c7e13523f1c5d1044a089c3f1511b825613227fbc36b0f620c647fb880ca2330dd47215117875e436a88ac4ed1cb5444e32b8ec2a15342a43f351118fce19ba887c4c90d96204476c510d9fa21a9a3efc5290fbd442e3458ed31dc93ece3438fb30cd54426144865d0e4d3ef62fe85290af63ef23cdc79b0ff13bae40087ab0c2d135626a84191dd5441e2bd866aa20b160c33550238d02408a881c68510263b0a859c5e3063a06bc859510186d63b0a87fc5770bf23b9287ed0af0cd543ee3358fbb0abd43e676190f78b5e0cf287ac66d21e71e543e950f184ee08c2877c31d1edd3b962ee8ee4a1db16cc19d87daa1d71d043cb82b10cd2125a874c7b30e69439e8218ec2a1cb13dc7eb50e3863a0a2c3ed87e90cd9438683082891fdd437e7ae87a4a1bb436421350db8a7e108486cc7810f6d1ace27986b2a1af080c0e450d587ea0efa869c2890e4d43462fd836920d9433e1e28ed909de203c3c38450a19b3c1c7b850cb86320d9c7b390c99ebe0e32863c2970c8143160d28556a18709dc1c650c1841e0cf285fc57504e21862851c5fb0c96160c8518ec29e67120c7994fb5901e20347ae87950a8219b40d28fb4a14b09c485250bd8c6e0b42855d0ab101d42ee0e085ef049942e60d286190a8242de3d687d0a0ab415440650b58b0642ce2a090af0cd942c62c1853ea15f1eb43f450ad9eba4082855c7ab0c3142a672686a6a14f3b4435350a5834a09327fec5ef1ff9428e7688616a143041c075c0ed01d6190284fc4090c1e404a84ec60904cd15162a286c68887110c2e0843a8e1b031c386847ca1370a94112834aa13315740e750978e12063a84ac12103f60bec1964e9587760edc2f68e948a8b1bdc080442f8a8a10bc1dc50938b86174421f4ecf858a03f2236c6470aad119e233846c8e67181435d427f8da61ccc13f471383d2010c01981911d9e073c38d87130d8e16140d95085a10a1c4a004c10100120732848c5bb0b8e10fa35cc3830d71404e2fa90129f170e0c7c5508f8eba0e3a767c0330afa15dc7674ed58bb23b52846c3db0da9422e2ec8686a113198c30481dd0ad9421e2f9830b8c8a1a82181c30b0c6e0c0a842c71b039d4176065905c833f067c0e350838a961682840c0f70006024283fc7170dc2024283ec54b077541ee22e83caa0f30edc24183caa0ef06d483ac1d120e71c6c38946f38e321bca838c07920e11ba676e86e8a0e302a43748edd01253d667268e771eb141be3af875d1cca39347ac506d8cf241ac3d98753101e3d62835c6210c4a41a67618e670679419e20984ff09a941960ff81c69dab3b54343506384020712830c28906220ac2798c03d1e61417e1f180c71d8d417604080a2a0b7102482cc4e11fa9415e3c987e8a0ab1e54336449389261902829c5a31d85414639387e6a09f0a3c356504d8c46))) (q (q (ReplayFast.packedGroup 6 0x2d22920cb5b09d22cfa91fc4e3198548f62cf8550a2470edc891859f0a9d48ee90b807507ea070c2a8523984420d2609b8348a46f17247214fbb8c9a17e42bd85611f7619b291ac4f31d9148ce2ee8232a463110c21f803d1dd143ce77290f30f91487e2fc857b243e48b2917c6770fb548b63e4866d24570c744fd522987ea2022781c4fb1e05489e2fc8aa5133215ec2ee84b70c324896879866a9d0f0cbc16a41bf837e3a1c133826f24470334142522195422a947de8a9ca43f43cc772521d826e484a26ac14b09ea135290dc1a50aa9486627c80b3031139a60dd8e68a42f155c89181c2a42b04dc8195213853e0dcc1a64f1d8c1e3c72908c36b222539ce1108e729f87132c2758fc31015483e772920d8f4e1f3a8d9c4df236542b62c185d721562ecc138880f215a0932905c20924130fbc2d050bd8c5242f2903c1dd0cc642241828575061e19b274fc2211d3d481605081689a53087c0eb81a288c3422472283ef1a5211842694fc99ef21fe473b8e4d0bbe3f241a086230b5e3b0a901c5df0a8148062c187c8a3ff13d48fec4db23f7123c0a384cf09a2124420c802a891f123c20b84cca3f3103405085f508811f2632887c8a3ef00ec033803900ca0cbc16751f5836e068a8f9c63b0ba547c609b8e8585323eb2245c48b1d0947be2c191eda0aa2eca8f5c2090b4142ae2fd85d71766160c85551e9835e430479690eea3cf175c8f0874d218147962fd827722ad478e18883671b8947860d7820f21e139f610b85f90aee3b8c2a08619039606941388e7d04cd477e304908903ba15d47a651dd8d0e1fe473b83690cae1e0c2d78fd0853b1fe42d7829ca3b7391484491d987de0f2a82dc48320b541962fa911f20ca09428ebd0f50c3147562f18583239e42bc80e51d3a0862eca8e8c73110093f467e88ec2a1830a2c86051cf862a194433647cb8bb21f2a8c4c3e923110ae609282b89fef192c7fb507987d641e282fc11b20bd3e1e0268f868d9f195c367421d86b608728d3c3e7234d3b4e2ec8ed2a39b192c886515b896e456a876c10d031d433e30190ce8b6b16d4876506b8b5641aa889c5fb2225464e1b09192846f045411b445f817a117a04ac0c10129449605e9124a02b14bc80a514f824a453a84cc1e921313ebe3268fae8e2314ac38841998a5a066236cc52d0db10e662958398828317b40a051c181a247028d4c203235110be1fc842e88b70fbc22d51a386be468a8c8c3532321420e10190829ef708247bd41df83fa077a820c1e3208142c62eb90b0998b17ac6624ecf824a3b3a3efc6010fbd40fe0ff903e9a7302f469c4cbd819232f27cbc6531f2d3fee2ec8ffa9deb13c477a47d58ca61f523e2c6530f89090e102824281db00fc076485f87d2217a65cc3811971472e1f98cd68e67197c3994fe78c8e3f9a7e5c3e91f95115e1f584569d430fa47504e9980763a62881c60f016609ba367c36d22061b3a3cecee90f3a04ec1a547cb9fa2444a3e4c3190cd910ae809842b049d05062728cc4827b0284297840d0f9611042e9813d02820ecc3e451c986c21a7a14ece770679087632381c10f76448410e821900560a7407c82d68b7316e41a151c79cea1aba834c5a30b5241a28e2c6630ae53abe1028eaea38718242b751c183fe08fc14251bf83fe070a8dec3f92377081c2d042f18fb61d1c17851b985f6041a8dbc3e301921b1a8dac3f7097d46ce2f886a0a363010408886d4a35f07a429e81b3832206ca8d6c5c108d546ae3078468a353152c0e351a783ea047436a446f8b9217442374e7d8b761724126443181a610c22b2c2071cf9116e2b2845b079945ee38a917aa34b17942008420a347139418551a19f5a3a5c09f813b1dbd467e1ff84209da709dc3458e959da6186a136ce95076d099613685c904c9467629485f90f4d466e5538e451705466627c8b48a32f298c7228ae4a32b2ddc661c5eb1985464e1a285f30c621a828c8ce9f0c8a463e2e186a09d2b424c74a443b887610fc2f6885ea31b20048c5cf5d0a853ef632c84b71f7946267e5839b1d29461e76e9162886310c405151858daa1bac0534fa580f202dc04946ff9f4a1bfa8c1c1910399460601a83dd0dad45fe2229048a2fb0fb403b445f80fe117a073c0e7012545ee383818ea0f70fac83d517987e210c41db51778836024a8bac6d704ab1c2c0c7424b8496170c12a5173804e0f2a8b8c6630b39077e2b381dea25744ac0c7516f87ea0eea2a3c1c30a8e071a8b6c3f3097d45ae09483fb097d45a603c80a6a02b0a5c80a516787360fa41db51658186107c049516380f6024a8b0c20900ed457e03c80b7015142361f683ca8d6f198435b42c7808a4232008c011003201da007c00f002e01da15bc2c7056e1902840cedd21010b261ce83b8857303f415c82c90c814576303856ca24b1134054507d87ea41f20fbc1f72249117e22480a888b3116422f85d28c17182c35d515b8c9e19bc3f3878d096145661b4820f1eb1455e32b836b0622393c761508786ba421a12bc25704c2174a11bc0db055e03da04ac22d012908be11785a9046d420e1fa90828a93152416c515580e201d41dd802701f93c1608680dd1e0a04028a9c1e3032206d28a8c20904021542231c3e908c63f2a8a7c2c9066139f606a8e7ca29b01fc0534c3f870e30fa5eac4a517a9) (ReplayFast.packedGroup 6 0x478c19483191e920bc435f8f3f1efa1a446e451d59356283c8ea8adca3c73d2417886bf1e7e19141af8f7ca17b17dc2fe8ac709f23eee059928c98630c6493c838d15ba1d842a8879518613df68d98f7d256248fc4db92a713a93df68d98ab9254e3d3691f8adc9e930bc435f83611e920ca417892490d7e138c6e44f4985e2382e94586be986315d43e44b718be6138c66286a10c5215b490485728e27143461842f19e7e1af427d82f10e260d8c5b88aed06fe29341948aa50706478a5b8ce0b06fe0d8c1948f490c1a0e0c39986bb0c922dc452191e315393d264d48a610ca2487c57183830e651c4e27d8713170e0dfc4f2827715da083c2ee8aa506ce3d9c3a98e770e5e1d74118838d034a0c3c30683830d7618a431b90bd05aa054407c80fb020e061a389c4fb0e26382e5748e0b06fe2a82705c9e10e8f0c643288f670ea21e54935471389f60dfc27d87130c1a0e0c39986bb0c922dc44ed82770e8d2dc65b8899904ee489a5b8c57b0a5219e47a6474793b6432c54e4713935229841c1873315c617e42bd90f285e313ec35e8f3f0e8e2dc4389837f05e1309e32c87dc85e329341458679065248ac55283670c1a085c1c187330d76309c5c086491ff20bc43b081cb1e920e32389cf3f0d7a1d1c5b884fb0e260dfc524828b063a19e41948aa106ce194495f838d04e2183410b838304ce309c0e582f08e2713ec1bf8f3f0d7a1d1c5b88679045213ec9158f350c1a0e0c39986bb0c92382c5218a9d0b6b1c4c3a885b50f05382e294857b20a248b25b8c4fb15da2ba4506831d042e0e0c3998ae31f76072c7de910315891d1e27d86bd0e8e2dc41bf8b870cf213ec33e8aa5051e183410b83830e661aec5c0842b0c9214a42fc8b750bae15dc7fc87db0fa61ef430c92370ac12dc633c84fb0d7a19f4306821706fe0e0c39986bb0c9210ac7be8e0b16e22a845be85791e9b0a3c82887c89c17382c1b38a9d24422a542fc8f4d14fe0e14059928d254629c2215cfe7127648a42154e0b8b2e382c54a8b6b24b20c647dd81cb2205382e2c19287244212dc53f8e0b0166145c0c587f708cd3d362fc85830bae3ebc7dd87ef03961eac7a652c183960c3c18252af8272201a2e4c4e101424ad42e451f5853647d23a3c4fb0d7a19f45768ae90e8e183410b8383255e1aec399863315c6404c2048fbd15891d1e1c08cb90e662b147de8ae28e270d9c95f838d04fa0a2c96045b586ce4afc1c6827d2586194414586790b6616d431390e10e8e1fa43a28712a5870a2c1b392bf1fe20e343a8827d25831cfc3a4879521de1c4e15980f50e254afe328828b0cf21d843af87dd1cca16cc3c152bd892a19c2389c6510f921c4c7b152bb87e60eda95cc21d0739405610e9014a56f0d6c902c4e124094ad61ad80fb252549665b59259166d424620184c68b9317d42e49091223e45040de848a8c1713dc30551f5843247d2959c5c10ba2094a403c4f309b6201a946c40925194aa61cf92a88857085c1ce85f5042e14bc7f381c108554abe957839d8a5e17bc7f3839d25514ac613b90caa55f2bb45748a61156e4a9c56d52ad843e07640d152ab807600dc12552a7875e480485790b086ff18341bf8e42a50f149c33c828f250d107620e861aa02b3f9c49d9015073e4a9a954cfe712764a9e1fa83b6a54b120c204843ea01b191c80652a3875e4a12950c37720714a7e078815f0566375439d501b8ca2406a94ec0d101454a6e2f487b2a53306dc1294f3f9e063cfa94bc3790f8d4a5614f8344a5271384050816c9fb30d3c7ec529188061322737c5fd1cdd4a3e2bd8618a45748ac5268311154948ae18c922aa51b120c23552758b062e02818c37920613cfe09b8f3ea4730ebc93a92889e7f4a3491c821b1e7d4a361aa92389e173d743bf8f0aa517138c84350b58bae42d2944c401098d464e27183772325457e03c80910dd2457a943c65120a24802942c5d70b0642c4940d0b70c3149fe39387aea4eb437c2a1525588123c7291cd2551e862e2c91c928116f227a493f9274a50718242b952819e8627a45c5925516f248e493f835114a10e761ce85d2a4ff09dc2eb9253035e2e1493f901d0aea499c8448aa8a4cf0c448309267071949fe9298b85035e09dc2eb87b90eea1cc43a287d31f02418410585af15520dc48ef527d873a0ef293dc205065d49de2eb8583075e100493b853ea4f30c64900838d0d9a1fca93bd0df098d463e8c7834aa4ab495491f86bea4eb3a7c528527382da03440414e698bda153c73485509d3f0ddc74f527180b21dac23e526f8aa215541f4839b0bda0eda936c64f24d712dc33752698aea06942a852678e7a1d7a932d249149e0c44553523986ca497491c5263824e03f2926c5832499498632784b7186219bc289925f9baa1f9a7e2c4bf0ad23f1292ecf0324a948de0e58f48a42704dc27d92372425496e74c8267244709bc0ff9222a4b33ef45ba52578aee2e1292ac3590d7d494e2eb857721fe42dc80e525183ba4272927c207050940a63319028a3e7292c4f18b7316fe15e48594ddfa3e613326eacc3518661c9a68bcddf1a2e12a46ea524d8af62db2925c60903b2068c86b856c9bbb377468084951ba130c632784b70cde30c46169050a4930c7418c89fca48f0124023818aa0af415c335524581aa0a12921cb6509d2)) (q (ReplayFast.packedGroup 6 0x32a441d8793136d20ee3488a45063a30c43218793107530c618e87931ba11fd635f869105160c743fa89b7243e1cdc9138ca906ca2c3c3218cb524c11fd635f8691063a176c6188ca90fea190c41d873706ca32d46d18e5d237e00ec00d8dd8996b40f479e91511bca36fc0e18fab043e494241dc83f1076376479e8cb48feb0a2c18e86791ba2083c39b92270fea0d945aa8b3909f2372a654c6970bd6420a618c28b0aea36ec810820f0c8617ac2a8854f034a0e94118872f21d5291618e8dbb0f271cdc395c36518611a461b08cc52042420a249c213195e02742da82f1143a176c2ca886f10d619e435f867b0f26262410786910e56289c4048a33080232a451e86430926291429485f9241d124e29786631c8a459c1e49217004a0a842494ca98bb6478c86e927701e2023409581649013183c20984f123f6087c6ef472b943a176c2ca85fd216e0ffc9078619147a14a43e88643148a1cac722823122ce43123fac5db0bfa0ffc90786190c4243d2348ca1d0d2e17ac51e92a3075e17e4522869121111e4e50e85f306c233143508a3d0c5e42dc5138ef523811d0e8bd81b48ce3198c2b845958aea15ec8448a4488773bb4732827b898e16dc1a0421385e21afc21d85f1083609f413d827704e232bc04e85b522aa26246dd831d0426190c66185950fd21e4c39e90ef034a155c1d290008b2b20e441e82db0ce219b425d84bd0c9a1b1c3f589dd0e3642240ee859503a63644654833102aa048469a8d211e0a3442109c31d1b761afc2f88e311e66270484182131396103421c84410a1e055488e4213851627542fe85d70a4e20e441e86790806202415987410e761d0c7ae87b31e2e1e6485882110426131c24c83ad075204b425e87f4901338c44ea8dbb107220f407880f501e648a43f78faf1012415c4ee52298bae149c33c8f5d0f6642c41088213075a0ea43fa51558be20d8466280a11e26092c2e8821908824a4c8aa81c6a43f15d42bd9089162d482e2fe90bca3ab3ef452250958b6e0d0a7b6c3af216110ee13b8271195e02742da82f10d7e3db44c489b71b760c74145843b0d261a5c6e88cb524c1388692f866c9ba336ec4ea8e31075e37448ea8e20996b2624145883f207a42548a88e9b1bca06940e182b100421cec3a280a31cee1fcc0b2866d025632d26f2c5510aae37947d55083863a420c6e451d5a0ae165a8e0ca1d147a47545194f6d85e21afc2f9827106c2085c128809b195e331412682d90d4218c431485b525563db41be83049edb0b647b686310c5240f4100807702420df41864caf85e21afc2718cae9c171c6c0e64dad83ba0c121dbc46d074a0eda657c2f10b6a32bc70586bf06be36b26f2d1671c8937666d18de52452166472e85650a9637626d6c2970c8a330c8e082d1204236b40ff8e01050a01bc2d051c199864084841d0570b2e380282bd08924163912810c57521124932657c2f10d7e32bc7a6c5f1234538c61d289d510be42c47228f5d13ba1fbc7d74caf85e21afc2718cae9b7715d42bd908913b932d6311864d067e0d0c4ee836504164942657c27705e2382c35f835f087530d6718841f196920266e88671092a340224dc3a501e2127221dc9b71986487c4ea43b78aa20b542ba80f109350ed632787ec813b16d417886bf0cf63cfc46188c7204226ac13b8f4d0d261a5c34c9057141e0c749138add076e36ec6d1859924920274841923f1bc9027646188c7135609dc6d1859924920ed41d98c35186614bc2ee85511ad215d42b2820710123cc491486091c8a0274115826d08762b1c1fe85fd241d0ede55c8dbb1b4639740ff91c1237e0a14657802900de03541db8dd99bb2107c6e84dbb9e7a45441988129096e36ea924c5570a9e47042b28442a47f15ec8448ae49cbb15442ab820722ce391472e522d82720592914ccaf1b463794068924e8e6317742a087b90eea1cc43e98231244316bc30c50dda54616b41d790dd2161415e17886bf06be3d3224dd05709353d361788f3f204226ac35f9221141e0c747a692278bba06bc2c190b50a82188c7b4522185e23cfc35f864523662ae42718cc315ba487e1d790b10f6e1e64800502185e21afc1b09020a3c70ebc85891979ec2127285ec4730c2d408617886bf0be616d416d8f3f20422b4c26c8cc30d422b743178ef5158e42dc55c840d1d62143c21c8fcb1f7a465a85bc5fd0b06175c1d78473216242dc30b50219e7e0bc435f85f309c6331456e85d70b06475455c905b014242f456385fd250a18641d287d308821dd481092b2a3ab175c20083af24ee42c409587b70f021e64213849d011a03c40b550bd84e23d2610b8f128e270df490c45b585e23cfc7a485b514c61c4c85e50f389ea435e09c911ca17b0ca492490bca19313d488e50bd93fa0a2c9304dcba41204ac2dcc5b9251130c627a813924111cde86490c08e271afc1af899b0e26137c8d98cc30c8a2a5c924832913fa06bc2c18dcb21ae3582389c4e314e6330c54b8583075e3804348d0d51be516d67a482f10d7e0c648f183290d221a4c34b86990e264ac42da89888e27194418c82f11e7e26ac50791d504ee0a2461883650e261cdc85e90f30aea15440d290610e8a1fcc935473795724824095813915a619dc9448c330e6d48260c381891d463df682e81649863499c0d28c308d23) (ReplayFast.packedGroup 6 0x93c12e81a284a717f430c414182320f9438641358a52309a04ecf3f05e20274577872b149e0a2c5c48493171a137c33c87311a8e05044f3820f04a60d9409a826d21922d9209ac20f0bba0a2c4b68971025604d409983430ea61cbc8f0823116ee069432191211a5200aa136c9e70bba17c490c8b490bfa100c1368b770c8632a48ed8b830a521964874426d8bba149c65a920e84a7279c10785dd149e17c433d90c123ce1d4c5bb872f0f5614bc3218231246632a40d2808d0aa2155c2ba83f50c32187c2fb85fd08e209b45a441418be2050482d80a106c2085c5bb8b4904a6175c65a85fd21711cc626f827104ee45544f3472b85e202745c484931e9a2e32249cf3f05e2027457787310926293c1458b210bb625b44b8867b09c635046a38c7b1b222ddc2f58cc51012279c5a4820f0bfa11cc30d87d11cca1cac19e4d918a6e32d47238c310f5e16bc2fc85fd1cee2e0c5a4833d0cc6077482b8ef506ca18fc1824c7b813a0bc45908a4f1a82351c79f8aef09c60a2c33c8b651b222ddc66289e7041e16e40958c7b21821d541be86cb2412139c78f4c7b9e7e0bc404e8aef1642293c14589e7041e16e409584010bb619e41b2920909ce143c8cc8f1f0bfa11cc3d28c7b0f65364629383af196a391c3d787b71e2e1c9c3cc8f1f0942125a6a3c4e31e7e0bc404e8aef149e0a2c9328aa706ce0e3439b87610ebe279c39f8e6506c20acc65780f10256059a6a0c4e31e7e0bc404e8aef0516176c4b689710cf609c413b89e70be633141b08217049a09445bb81a5011a0ebc2a187af0f6e1ee43ba8e770f021d143e9902d20c20ac45b28aa7070a202465a833d169216bc85e4d29854234a269ac41309e21342690c47108413406239919e948b104c78e473185e229143984c859ec2150a618c5db2502391a39ec49d205a03c404681628e631cf479f82f1013a2bbc249864506be4654843896d1642330c1d789e70e620d9c5538c31196a49cc72380f1232d1cc62938b2116e22a9c14b8cb51c8e1cc43dc81a50d9a32141684cb58aea15dc8448b82986336ac8b390d5233615dc6d74b718cf20a3c7b3865d1cf118461d785270802176c7ae877f0f66391c30884208e7b0bc439e8a4589c61afa39ec277013a0bc4249908713cd16560eb91fe84270df4814409d8b2a124c2f88f3f05e2027457591a314960c741098c3115461cf42ba8a4513c61cdc1b28d1113c6083c14585f10e5a1d447c0834316e604ac3218ca92432476c5a2926d196a2dfa522c5f12346137c0a091550142085c1b090650b2e0a040eb860916e11cf618e85f12346340484481410142085c1b08b7f16e6094c7d781a50fd21cf487742138be2468c26f827122aa278c10984df0be2468c138915513c634042ba8d3515460c744b0896506ca0e242f88d471a821a4c81e91eb19522912109c31d04264302680c9e31a420d9c551908916fe19348f986431a0134868f490c116e61d44321873f1a42154269acf671fbe1f222cac59509c6124a657c3671fe130ce0c48187015a3c8241dc3af0bc214fc3fad0d92059165679f82f1013a2bac2ca84930fea292c6188aa3163a30cc1b08cc516e60ebc41d4c3398622a8c6578b1c8feb421c4f190cb0fea2a8a618c31d06ce4afc1c645959e7e0bc404e8aeb0b2a292c2498c33163a09c46188caf93c632bc5b986430bd62c744f18caf16e634042ba864f05160c743368e210fd240f439e8de51a4306948774d01851619e4844855116fe0694294864d1fde43ba657c5e9035e0ebc87787b50a8530c62f98361198a2dcc1d785e1042e30c4126853f034a1ee43a290ee98670a2c18e867915460ca48018c330ea23d9c65789e2986730cc3ee4caf95464afc18e8367071e0314801895f12c632ba665c13909ea133a657c28b045232ba65ac7ef0f821f7a657cdd51c42372494f87e703e6340433780f5097609fa2cac2f1013a165424987f5a10e0d7c58e89e3198617a45b983af0fea30c62ba857921122dfa41dcb731be6459c86a8e451c0215e45bf47f58a7e3d7441d47638c021e9a3a3c471096a146a2dac35b0c8e3f9c49d81c1201a3e748a883f50496026c74d45959e7e0bc404e8aeb0926421c551874713c5124e17886be842734443a8409d85e21afc2718caf013a16d4178821309261afc2f887f50b2a0c741458c310c8632a465a876306ca332c688820f0ea21f4c1a18ee5025617e42fe921923b62cfa665c31d051632d43b18365195234843a88ccb0b520d0c09592191382476c7de89dc99971f4c9108cca9a430c746884ccb8ea21f4c1a18619025617f490c89c08ec70e343b1875f0b52332a65ac5751b7615442ee81a50f2530c6145831d204230c439b922706ca32d4688c79524d932d610787510fa60d0c772812b0bfa486459c4c31a04238c44ea8f330bae27042fe8619250a1f4c39f8795257a0aca2cac6bf0fea17c42ca8989041e30c441d4ca980520ecc90b4c318bba1cbc3d582331dca187c04685fd08e210fc2048a26948b3cf48a883311f5649440908223043e40a4151c2a3005520ee3f783b48feb0d84662905b042e40843dd81a5210628f451385d70a8217f49404793841e08c47bb90ee8d2348947724493842632bc04e85b505e21a442494763871a1d8c3af87ab1cca43dc30c4691863a1afc34887f5148a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ebc2ba893b15ad0bae45688b10d0e3de42f28ad7043a2aca14dc4010849002e04e800b1e060bac27983830e662b842fc829b134e3b4c279860d0d7618d47588ab508e62b0c26d84fc85373c0c17584f30e660a6c1bf8a5e85d73c0c2ec8673159e1a1c40087ff0ff21f0478b8383076e2b842fc847714be0a6c32d8ff9134e3b4c23884fb0912158c17582dd073912261e083c5158602cc23344778cc2182c5618cb51ee10ede32f87330c16139c7b88ac28537176434388010f821ffc33e867315c217e432d8ff90512282c306821708562b642bb8ee3246e3b52136c2770b6e16b420392331dca186c04983e50dbd04f61bf89f8810f1e2423e400b813a002c613830f063a0c64136829b08ee13cc758911d0c5e18d431d8491027a0dfc33e887510e227ac4c5868b0ffe1e541da85750b0615ec52c8a5b0bda39a42a786051f9e021c8c4413d89e63ac431f862f09ae123c2fa840d09ae47e482c803d0912193c25b813d0776211c0e083b688ef295c17ac4fb06fd0a6e2ec847704da0bd418e831905361542202c5f90af619342b0429b85360bd627982f485370de47ec929513e109b618c831d0bb2101434388010ffe3d743ca86b109e61b6c6a3837f09e621d443889eb04da136c8fd829b03764ab2358c5d9080a0c3c18e83190d0e1ffc3ca8a0314ae0a5c330870f0d620c1436d81dd15951c3e1bf8a5688ef200434344058bb21014343880108ee0c642a8c4fb0aa11b6e2bd83b48aa31eac23d83790e660dfc542447b8bf215ec772837f131d1016202847789e60de476444058bb21a1c40087ab0f820c7423b83791fb211ec508850909ee287c2028e6e88f73f643998a2a88ef086c2ec85f90af619342b08619039609c4306837904cd105630686ba873b1a2c78490c285eb050c88e429185e60bd4148804318ea073a14ac47b017e186c2d6842483733c440c740df8e0a063a005c09d0bb21a1c40087ff0ff21cbc3d5878f1e2e06e420d85511b22002c1ce8c27063e0c8406f84e709ee3dc4728889908ee267a06fc321063e0c742ec86870ffe1e3c6c888050d9a1fe478b879510021eac3e0872f0ce621cc20a827708ee131c14a8d470e660d941c880e7246616bc2d98ed31dca031c2c6866701be1b1a073c07b017e039a23bc2770b6e16b420192331da63b94061858d24e110561bf898a873b002c2a881b9083602742ec86870ff23c5c613839d1e46139c35885090a1a39442d684051daa19a470483871aa510161c2838b1a950e762ec86870ff23c5c3ff878f10021eac39784c71e2a16dc2d684050806139c57a860d22320e7413b92331da63b9406185830b1a19a423e8d41092d0e7663d899284fb17b42a7400b8aa206e404e839d184e13ec68888730016184c2ec86870ff220043e087ab0ffe1e5414a887306420c7c18e878f1b22106c33985830b1a19a433384970932036c13e85d908ee186c2fe841488ef11dc20a427d80b21b4c3ad86db0761002e190831f0bb21a1c3fc87ff0452106c3c7827d0016184e2ec82158d0e1ffc0cbc7950769037e39387a701be065c387400b9b22176433985830b1a19a430986c700b2125c3ad83b10a56001c0058405042a1e9a36dc52b00161b6c3934c27984e0272439c37f10e5368e06d81132255364601880350939351e1bf8a5a882b10541bf840914a935063c58771076134462ec86870ff23c5c26385ad1e2a2bd41fe87ff0f2a0ed42738414873b154404e85d90d0e1fe478b87ff0f2a20043e0821b073a04ac7428295184e0c7468884e70d6213dc7b8834d053e27ba688cd4113ea31ee302865f1d51309e2ec86870e4334443ff42958ce614a42fc857b0c9a15842d88727032a0c7418f80df039a1c8414a439d837217d404e85d90d0e1fe478b84c71e2a0ff4273860d073a3a5a57ac5d90d0e1ffc3ca88010f8215ec326855f093e19aa20ac583082916c62bd864d0cd91546613809c882b183433e8415202614c42978ad4882b1834766839d8c6610520dcc09d0bb21a1c3ff879503720e742a88c270b622bd46a38c7b13fd351e2ec86870ff23c5c78f8cb589ce0dfa57ac5d90d0e1ffc3ca8cb48b63027457a85b106eb0dd490945b18bb216c43434af5825602742ec8af50d0d350614f8375204a446257ac7f91e2e3c7c2738f008aa3176434388050d9a1fe478b88010f564a242638f150b5a100c27387310b6219842a889ff133a2aac18e860b06ca430a2d8c7ff0f2a31ec4f6455186ea1984399860b135a350457a439d8372176434387f91e2e0e7461385b10aa2176434387f91e2e20043d58a5313163c7c27383830e66296c2fc8d418af63b922d8c12b053240c21cec5d90d0e1fe478b92891e2a139c398839d06fe294a1cec3511e3106e62ec86870ff23c5c3ff879503720e742d88c270aa232d64f58c7b863a49b2613c5d90d0e1cc63ff872b8f2a124a2d8c12b06f21e7a1cec5d90d0e1fe478b87ff0ce64a242638f150b62139c1bf839d13fe406c529439d86aa3c620dcc5d90d0e1fe478b87ff0f2a20047ae867d06b6183410b839d037204ac742849304da15461bf84e709ee3c7c7b88aaa89270c6493642f187061aea136ca531eda29620dcd2891e2a139c78c837f155e4804529413d881a19fc27085f5014247e47ea850f09123ac48fd848f077618fc10c81b9027a) (ReplayFast.packedGroup 6 0x130c3ca84ad1fa60ed2788c28b1fea1a1a784c5d70f650a8e0e1923b24790a8615082a28e9f0da43a74f0189ba421a77ad1590e513a5e25b8d54996b180c65a45e98bd23a5a773c3f108c93b8e732862506553b060a184dd069617442694ea9807600e416b4e978c060ffc8364e859cee430273ecf9b0d5539ee1a98efe9cd704dc1bb879e9cd304ac9444e5d8bf638c2724cee71e3d11b62f7846c9c872ecc7ad8f6c9c6310047e14e2189d63f1a705c0b304c90d9e14783670ca231d43f484929a1b343471d84951c45382625b8ff69c030a3c313414b829639ca6f6c6031d85189e33a86269bcb41a48ee4ddf8bba3b0263ac6791cca31d26ecc4eb1cb537562758fdb098937463ca92069b970df49034dbf828640ca6ddc5fb0bb23f426d7c5fb1da936ae73a8f709aa70da432586750516189a6a5c7511a95189e6a386270fba1a146a5c80d21f1351e2d9906a9a8348bc4054d119bfe37d424a8d06996b179c7e847638a52100c3b1469f8be213941ac869e98f7050c7244c758c4a1f6a613c4af24da03fc61341b786b60a6410d91a10f7606dc3ce4c2d87e20efa613c30f1d392dee4e7857913ad2bd63278726950b27d42ca4a6ba4da30b44fa4a2b86b23bfa50fc31d244d27d63f389938ca2434a44cc3c101fe0c3c8ad48898c9e41441da46ad87e60efa348c5f90af619343484557807a00ec2ab437b86f640e2178c60d05e116563289008860b13d4758418d89b613d426786350c7e1ab41be818d0b2a0c12441c7ff0f1e125a43ac1431fb908562f2821490e70df4928454f8a52406224dc4b7076a153c24b446d838211b424d900c897b048479d44bb897612f2423c0db00f602fc7354807a4da2d9225ec4bd22e902767538f7880170274341800b0d7d1e263398367051e197473d470f86a23bfa1d5c3ab0e1d1d0e1be91de8e7b13e427e473381e20592398c6070ad51c3e23c84208dbf19cc09a46dd8a1e4162230d1db08c2123a312c5b30c4a0cf236dc6c10db91aee0d28271049d1ac625087dc8cc30f9433046ad806e00e40b2467d87ca45d2330c0c3010e024a2b0c2991f51153e2ba83a50a9d11f61f2847c868b0a7c1b8834489fb120c92a447b86220e72215c377243110560639174866b0ebc39e42eb871a0e441f281f5037f031c08c9174827b4a84519400b813a002c09e81bf06ce0bac17a8a9e85d713ec1b386730d121ffc3fc8f17066a0bac1b292ae866b0dfc1b2873315321834294864d0fba0cdc944909114da3eec53d42eb86fe2a1a0dfc4fb037e0dfc1c18415153d09f67a7868a837f13ec0df426d87064aba0dfc37f0d121ffc3ca878f05d618341c187330d762a6431486370c921ab414584b724da0ed44fb849709320c3c2ba8579074a03c454882d51276153c2e181be827b0274005827d027a0d9c27d85d90d0e1fe43ff837f06ca1ccc78b85d90ce62a6c30686bb0c6a04d419a8337233a0ff41368a891d621334537851507fe291453e426da1224a2453e8fbb14dd04f627d837f09f60e0c09e8415255e2a2209ec7330bb21a1c40087ab0ff2201436687ff0f1e1f043978f5d0cfa19cc6c8841511122a6c30685f90d761924356828b027a10ac4cb820f04ee0e7491982311da646741c881ed0232030c200826c88572a6c215835b1cfa2a4a20ac28f0d5a192420a433986220aca190c3850c3109f617a827c863f012c0268572832b065470591b684fb002c04e8383064213ec18f8733082a176434387ff0f2a1fe424985610f1e19cc314833904f90cee2fc928e863f0c7c27d85d90d0e1ffc3ca849310021eac399833b08f62a1219dc7330bb21a1c3ff87950ff239dc249880702561f0c36d8992863f13ec20a84fb0e66176434387ff0f2a124c3c786290c921ab418f827d86ea12dc1da84970aea15ec1d28a8f04fa29aa18fc5d90d0e1fe478b87ff0f2a124c339928908020c7c19d919d13250c861c1809d001613f4190456189f6158227ec4fb0e6613f2305c3851da913f61b385d90d0e1ffc3ca878f06ea12dc93683b5092e0c742bd83a509fa3f9c54743399e2e4a242008f1f02560ce490c919d09d229e2190c383013a176434387ff0f2a0c84398860b0a1a13cc25b926d1bda0c741ad89f08c17176434387310ffe1e542b0c733255e1b6c54243218706027400584fb248e0c84306873305d6176434387ff0f2a19f435d86490d5a0a2c1ba84fd06b610ac6f784e114d113f636d89f486eb160c1da432185d6176434387f91e2e20047ae8f6d2512100430687330bb219f433986bb0c921ab4145833b233a27d44418a8f042e4ae218fc5d90d0e1fe473b90c110023d747b685d90d0e201436687f91cee20043d5872f0efe083c13b839d067a0e441188295063e0c84149874285d71944827400b813a002c1758ae706ea4a5c4ef868b0ff23c5c3ff837b09fa48d45ae44fd8ce613f432f87330c16139c7b88b4089fb2a7c5bd8ff9051240e452342eb8016027478182eb134a13f452e8561159a0e0495745618cc2269434587f91e2e0e043058ac10aa313a47b844fd8e621a2a1dbc49314b90bae33e838309f61ccc56f83b714ba198472182eb14120c74244c7210d110bae45688b1202a0d6c1758ad70b9220042bc8ab31eba391a1dbc5290ce60edc504901b08ef1ffc34443b786320bac3ff87950f92)) (q (ReplayFast.packedGroup 6 0xb3626a8f9306f6191c3178b4d10161fec77c868b19962bf44e1821706b61eec1669292969b192c3178efb1d861aac5a6860309ce3d545984b258e7a2af226ac64b06f6191c26a8ae51bb22d3226ac4d520720dec32389b98c964454317836919962b2226ac5ff0c96191c73684d506d22af226ac64711e623d41bd8fd909aa26e459285e709d64432736c4f90e7a191c1bd8f9320723e743178e6d15fa3be48a8880107821f0481d8b4e9f3b104c1b48ac89f27192c6ec837a9c1f0da47618ded9d6e1a226c5cac91bda268a613c64d0bb215ec7d9479b8bb210143cd8686961b18a42618795184d2b8e30184ed0d4d131627591c70989136620184d886f7191c3228b7515c62de4005837b09f62b6c35b8d8a95c7191c3228b7515c60ddc1be8b0c9b170d9c54a4b0d952a0d9c56d4ae38c8e19145ba8d8b0c8e1914571870f15b52b8e322864716ea192c3178369161a2b8c8698b3709f213ac7074b0d89c2136c5868b5309d639f26c5ca9506ce40e456d4ae58c5e332a571cccb16a52b86557836714d12b7e32590551e5d2b5654b836715b92b2e351800a957f15ec2bb8b74845708ac2134ab19f3a3cba503cdc11cbe362a454cf1f21be403a453c3ed079d1fc61fc916089bf0c74336449b89362ac426f90f31595137e571849b15622b8425b864f09be3d345038e53063a1f9c72687f1114e2afc7cf8f930015229e76c84e9001641646f447f189f613e45728ed9157d126e24d8ae089b3180c7e1449b95c612dc3f884d91596125c1d78ad50bd6190c24d87e91dda3c7c27384eb15ca1af47c544d9896e193c20d8ae3114e22a427a84d9091e2b7c7f78ad50bd6190c891806f00e647fc09c830b198a008401280a301fa059252dc41322a11fc657187911c9a1fc456584f509b213342478ae51db22afc20981488fe31e643f887911e2e12dc78f855109d62afc5728cb90b2a296a8f1c2771cdd2b8e8f18ae2a3d704e483351e3a3c6002c8f190f915c91ade1c086b6a3c719548f18dd91595478e8798ab11df21fe472684db1db22afc20984f5091e05260598f1d029212141e751e18c961a9a827c2890fb53e4e24184df0a3612d4570864b15be3e4c3d1880d0fae2ecc1b2904e9f271e3c3ca8497220a19ac1d28f9315a9440632b9100a09f413c39e8abea3930ed482184ca9d97078c76540098df61c7c00451c187e600f402380cd1d5d46de6de8cf9092a36d28d1c73f0f2a418493491cea3430e246e7511181a20a12870c00b1f1d12ee8d0800b23460b6c194831906ce12ec61b8673063212dc9368a850fd2283c3fd83550d16262225dc00b23460b6c194836715e229441aa84bb13d130ee25a8495222112ee4bb89730632194461d8c3721c22a140d58de702c213846588d431646023c25d51a385b60ca418c800b1b99468616d83290632002c2718de698f70d2c26e8c7aa33f00343818130a33b132409585609fc308847f0512ba4063d4c7bc508589d23d1a13ec27d1ecd407620087b29d83078c8424e9186b23b023b1c6770ec537b633f8e90995317b46544ccb89b6332a522c6551bd9158e329856289ff13fc52247d98bc64072266c6bd09990d2e26e835902860d2c318912b0fb142be0218544a02b15d42bc856b16fd3da62f1901d035e3da2359c5e30af240748578fae899b13cc26c84cd0d36405431485c70d65133627985bb0b821acc31a84cc9f1b138c09c84f51f19466e2f991c8a33311c421f51978b4a1a1a890c07322410a560628294a32b15ec2bc8a36a1bb0d7c86e518989c63efa86ec4e321b945ee02280410961456e2f58556a2ab1d3419e515181660522895c5c10d414486035848ca23317e430b4f938aea3e4a888c42108e2148287ec139030943e627d8f8a9cdf176c73750f78256481287ac39b07711cae395880ca1d717ec30b50bf8bb626d27edc6031fb53cfe3f487e70ff6393479f50bb927642fc85d50e98b8e110286ec6450d39436633c820f0bba1eca86ac7951a95051e1e481469f373e6c35750d3a10636ae2768daaa187183c86150cb8d0a204c3aa86cb09d61abc864c5ad099143162e88268a10b064484281b4a18702cc13450b99f7e28da700c36d0ca2380285bc6031441420e30184ed0d5d3e3626784d10c5e3e326f2c28f06da3792835c21704d1416612081290a39090628e91b50a3d08e611c82410ba5414e0719262a09f2ac455f92890e8f04ac90c440f8cd61d1c30b40998132103c21f503b8af61f12818c11f020d40968348fd0a02b405434d50219d6e3de27e9cfd30b4a16ac7e84fef875e3fba7fac5271fea3de280cd03b0ffd405631784cc9edb3db45d95013841e1b3a806cef920133adc76c500393264442800c1391a691f2e2fd87ca9fe3085c85d4fef8b0643f48584fe584420d261ac83489fb70ffc94d4d4198be35027e9c6730fb61f7440587ff1e7d3f1e2bd855e9e5f192c7974fbb9cea132a7b2cf651f011cc633187309f570a2c10781af06863cb679682b49f53198c78a4f9d8b06175c325880f101a3db47ae879505571504155866c86170d7c1854f6d8a4e192c33a8fb69ec339dc3d74f5b8166062a3fec7fd10193d3e3ff878f09313cfe82986869e77393473b90f88fab15e43ea45638bfe158a799ceed0ff63c8e7f284c69e433c543ff4f199f96110278ac64f096e) (ReplayFast.packedGroup 6 0x3be20cbc7d5032e13ac1b4878c9b97474c882478d856e1e340a385df0faa38043258f791fa21ffc2ff85fb0f2a2d5c6e58a868f1b37643c64e2186fa158a704c57921f51e3632282b70faa3804545863106d20df43c68b5911331724722889920511f5632287d51bb24a845684dd989d6065a3eac19709d60adc0a392a11ef21ffc3ca87d50926295a3eac37d056e192c3ca87d51b96126a6e8c5df0b063de46d6c5fb0c9620043ff87f90f561e5472686190cda0e145d94d959ea63be265ac36b1969103e3f7840e8f1b36b477d470f8b0642f21bcc235018208c20cbc2b70c960de438786a70c06398c72d8d950c5e0c140cb873d14e91c3e0a3902106f30adc70482b7028e19140cb84b71b562a820cbc2b7032e0da4815880d0c960df45864197856e051c1bc870f093615e47a2819710190de615b864b0f1a0de48154dcb8c62372a3c6c2b70c9618c41b292071c8a1f9c1e0878d1f812b8e73a8ae29b2b18c46e8814b056e365473181470c8a37645388e21151537663878dd19b2a0adc0a3864515ca374455b8e2115a1374657282b71b2a398c325864506d237641be8dd09bb329c473e8a8a9ba30adc32586ab101a1e546ca86450c6237649038b151cfa2d626cac1471ef2398c6e88e49028e0adc6ca864b0c5e1ffc3fc87951c9a3d1435386ab09360d948f586030c9618c49038a549ba3374415b864b028e177c72090069ba3051c15b8d950bbe398c32586311bca396c24d8aad14ae3be480387ff06ca37426cac64b1b29398e70482b69c9318c40a54a799c0229e2720c365207137968108f449bb33d146d6c80d0fab1e543df82b7028e18c431487d525823eba586c2b7096e2c326cacf790ff239346ca4dab8c963cbc82191049b2b0da43554d8b86d61ec26b7c3690f8532e61b48df898770da45924b819d6e3c325b7cf79028d08ae3bf83ff04563f6a5b4c5b704552d363fd8f78968f39443658e62964b3c3435585af209929de3dd8a888a0309c413542f18a020bc24dcc3af09391fd62768df88c570ebc3fa900e856f2b9431589b9056e2d742fd814714ee3de43fc8e4d15fb195476149b986ca2b9431582b706d226e2570c3691f9129de31586450c5e332c5b149c38b2e39024dcd039159d18ae15b86450c5626e45c385fb0caa13ac724873d163d26e615b87bb8caa3762315c645056e18ac1b487bb168e13b46d58df88f77051c15b83690bbe47747778efd14fa13fc59e462b856e19d40a385270c8a18ac5c38b4715da175c2fe84ed08061eec407880b0f663bb4105919c8f770adc3228df91e8a0dac5c084ff154918ae2ef8eef1ef22d043fc86178bf63934265456b8bf63c322b0c5770fbd11ae06a848c858715dc72342b7828e191415b8b890d7e2e342eb8f7910021eac23589e7058615845c185772231158615b8b890c8a1afc5c692a115de11ac4f382c3042e051c7bc87f91cee20043d585d70c8e18a430484ff154e1e0c2d7861b0c2e09c42ba856b10be0d6c7898df5075e2c8227fc64708c911ae32282b7171a051c5c492a115de3de440087ab0c8e09f487f8aa7170611961be90570b910b0e3228b8d028e3de43fc8f170ffe1e3c400877f05862d242398b2106b60dee2708e02858711c40a385d70c5a18ac27f8b65213e2c841d78f1f0802127424b84e718750ade31484fb05e102c630381db08d611940588fe8828f051c32382b716ee158454987bb0ff23c5c1bf84e71972140459a8f7116a10ade3238147056e2b642b0870f15250ade323814706d20dec2b08a9306fa0adc6f68efa856f051c32382a90c5e18b4315862916d217240ee82c3056e36547608d6e8ac318a42b089b90d46002c35249b98c8e051c1bd8b7706d61f2c5b74875825639ca3b1c6571bc91586323814706f61e2456c41b78bea06da0a3d2a1028d0b361bb900a828f0b343048629028e139c79087ba828f0b3430485610c960dec323862d028e1d8c77c868b10ea0da434385a313723b0a43ac875155d26e62b082cd028e192c1bcc63106f2203243acafd1b151d8e32586310ffe0de63ca8dca828f1584325837b0c8e051c3b1860306f21fe472689b91d850de62b0864b06f6191c0a38763222a0b34304862f0c5a3be43458ae11b163ac41bc47cd89de3c54406414786f615841668647028e1ffc77c873d15c1051e25b86290c120c7c325862f0f2a3c542ca866b09d621fc2ba8a830ada15ac83381d9028d158616685610f9a002c7eb47cd89f615823b1cabd06ce29da35ac6290d6a1a1c2d38fa28d6b18a479045618c8e1ad456a83770ac11ad61be85608c1b3ffc94445c98c6218a46d64563a0521fdc7224561859a182481c82cd0c8e2b542b086312051158632384b715aa0b3431886290206002c7e28dff058636b20dbc5c9036d135602280430ac50de61b38a82859b0b3426a837900161f321bcc2cd0016191c5b6837916e6165c2bd856113aa0d6c703456186f61a2c3fc8f170bce191c317903915ba083c6658b550ec62ce439e92191cd22c3a26ac379059a191c26a903915a9135616686290c1a002c35a4379859a0dec323837906fa0e0c56a437986e20de454b8b6d0632088443a856116aa04ac79987e90b622dca166c2cd06ee0d9432384d51df6270c4054afd9cb613b459249c38ff61eee344837a89ab126c1b3837d151d))) (q (q (ReplayFast.packedGroup 6 0x14cc25184a918ce229c63142e985f60b6c8a28bcc85c3010c0f486d085bb010c0208c1305f62f32045c08b02322fd2045cfa3011639540f380430a5e14d41158c8b207e08a45cd802f0da21b1c76e871b039a0014048422b8086302c89c81911f4d022e72a822b0072079c02185cb0b9a14bc29a82e705c22f3462e804901c23b7c0bd817101162fd45d48be1207e046416e914d22723fca16ec0b9226d08ae5fa830f0e960c8c17482dd1782302c1578191022a44cc0f381cb00862e442928fa318de395436886d50d8e3b2c38a878b0e3608a479981cf1d3a178c636855d0aee318c66783eb07da3194633905f0902002c11587349cab14bc29883d31d0239546364e8187a60f6c6678c628e9718f43168e8105a644ea191cbc1022a44cc0f381cb0086302c0c882af039a1c7438d87150e963ccc1918fa31be61b1c2c48c6c9f473e8c60d8bf5070e02e489b8c5c9f4703145fa4f9d822603da61fcc8b045202423b2c7651df5309661f8c2493af17ec2ff89d69f2b15e42bb833e9f270adc43540e3807214d4299808501c600aa7c5c5d90bbe2dca7b1c4bb149d3a7674e924e98f33d8c1f383e518f13d8e8238c869ec3106c1de4f55a31a3de2799cc0b22a6304a790c5310a6a44a2789c2052489303e64b8c6f0a7a303a733cb731cce292a784ca7316420d9c55c4eeb8fb23d848604e7587f639d26d6c2091b5939d610384fe991714bc29a8e7498932e64621841f18912f1e6458bc69d832e4c5f5822d17cd3ae61f88cd69d6b18cc31e86390a6218b41f58f869d5b495c5bc4c1f981e307c1168b9e9d3b14bc298806f00da166a743c5f922150b7e298853305bd3a0e2bb8c309d0314bc29a823d1ceb07fc0e24e6d97fe45245f54e67835e278a724c20f05160e2c1c391551f0138d6145820f035e3e047bb82b09c5b172c29785bd0a660fc4704c43f077937f6074914a9be714bc29885969b5b0fe427f4d9587ee3ad26a5c5d91ddd34162dd91ac99c340643434cdb8bca15ec7758ef89877336c2278e26971338d4716844919c1197e30191e08c0b181432f831e970f017403084be96df17646d68686885b0fb48b9842c96bb195c1b58f62969b23f447d802a96832d045a684e71d912d361bb8b4081533e540544b4189b609b45759001163313bc5604b0d82862b9e26d8d34953f0e246f84a9985ce0742523c04d22f9277e2f986a0938737cc68284951bf91a961b490c0867f0cfc5c4862389f60f360058f8a86971954865433f867e2e1c1a587bb16b90cfe19f812b0d4a2b9c1b483cd101639943118f4d148e43044ef86b986c24812311c3cd10163bb41a58b5d163210ee2758f1e879b0d2c1e68b5c867f1a94573836906962d7419f868510260f3627583cc867f0da41a0833f0b5e188c761843b10151a9690a86a51e062e22352c377153e3d0c9508a470d460dac18886bf0652373a1a5c4db09ea1ae45c4813909a2133c88e8d350b8217443178b1916823b6440587fb1df22e1c350836113be0d7c1a58a4715ce0da435246b98d46002c4e185c709e61ae24e1c4f310eb04e4268478d811a1cca387c73f1a951ade32a86268d4b4304323ce67148919162938f088b6b3a041a144ff8a6214bc2ce429b8bca0a6a1d0c20f06d239fa1b6c36d22250d3636588110f521a1461d42a58ae615b41d091d8844b0a94112834c879b195435543819c9a3c5c27590c909950c1634b8fed0c310a768349025053a1a1a178c187010a062a15bc09d007600e416a4197813a019c01d803900ca3a1a0a3c5ef0b69027604e84fb0702051c15b82f1013a065c0058fd7060a1c3a1c0c09d032e0f3404e838105e2051c2738b0d0ffe3de2178c09d032e13ec17883cd80161ada178c6290c8a0adc0cb809d0f1a13ec17881470c8e002c3528fd70d6a0f342c1836709fe2a2c2748a7e8f1b002c74143cd896e126c1e68ac48e1f193c25b83b5220a16542bc8a9885e3027431482f08d6b2a841b38ae88c0317d475c44ff9fae270a1e6c64f078a180470443758bfa1c3a16fc3ef079905d621c8161087902c66ca8e46813b02740cb82b7028e191431883b501621fa43fd82df02ea0dd455483671d7e2bc21bac147056e02741da8305969a1fa216fcf79164505d60a38645056e065c04e83b50fd21fec0ba864f096e2dbc27f873d170a2d2c2fc83c51c1105d67bc8b8a816302740a382b7096e338a04ece49028e0adc2bc8197013a02c43c68b168163392404e878d06e902760a382b70af2160c2ba819716fe39b40a382b70b06065c1828b610c6202c45a2809d10ea424204ec147013a3922058c2b7028e160c0cb86290af22dfc3039015078215d432784b70ada1024724830516c2120c4b289610ce618c43178f790d6a3fd43ff84e70f1e130c3ca928d093212c493680f101fe0c3c16f8aa301623a740ba80ee9cdb2bac1b39089154539a63278fc0860b18bc1824e6395e20d9c5544e498c8a051c15b81970b062e2a3c6c1470f1a0ada3e2c12323690dd60a382b7032e1f143228b231ef21ffc3ca837516392c3615b864f16191f160cb800b09f63f5a3d6cfa10f5a1f12720c3af0c9617ec2c190b125461ebc7ae8e4d0fde3b0c1c2866c9b97192c6e5419795ca065a3e2c5790f8937667568f1c8f1b12dc3c6488395a2380454547d586d23f423c6c3af1106) (ReplayFast.packedGroup 6 0xa5c75446f3842e17cc8a0418b89ce011c024837d0315117602580470ba2171c13740879f4a112404343eb819e0faa1f4c3e921e905160a282a71ce50fae1f5845d091908de37982368daf15dc86d463d8bc2445a1dec3bd1c32112470a43bd889e1134709432380e60e945e342e999062f1424a807280a7064402980510e461c643b481d122a60c542c941018dfe040216fc3d70dad022e1ed86d680e7022c8e580728583461c368407380e6022c297853309c20ef20e2c2091e6103be29785310b0615ec4994073811614bc299916f01163ae40394099823604345e8408586d2479a039c0850116148c66b807301de16f4198830b012b2b2c35f4085811603bc04c8095010903be03a8cd68133172c29785350a6607147ea83bc810b021419180ef18f2022c04c8bb1174a2e8c0fa803322ea011416f8baa8133021404c80ef823604646174099813202141918c790116172c29785bd0a660b04077814f1c110b0627f808481df00fc5f28bdb17b207d40199174813302141918c790116172c29785bd0a6a0ba45e1843f1faa335c0308075038a2ebc01f84ff0c7a2f8c07785bd01160ba404c803d1dbe035c2e5843f010a0c8c0aa82c11eae2efa31ecc0902aa2eda27fc1b922990c8e0638bac85831b446028c2504b23062077c03100662eea04ac2c1012a05f428d4095808e022c01e85bd05d2026476f863d0c5a14d42978cd700ea172c7ea81c505aa38b431d80ef02aa302404a8c8e8583022c04285cb0a5e16f429983bd087e056c61281810a35038e6438bd518ed02562988c1509fe3e542c18a3e810b0c8c045852f0a662e848b78eb917fe1d2c5f381ef0066011c01e85310a6a2fe41f2808523962fec1608beb0f16032404a871723622f240708edf01023b0407181fb2285038e5f4904105523a8a04ac0e317ae1b845fe852f0a6644d41de8b93083601ec04a42c197f214bc29982c101862e445c942c18e962f9c12d8be9010a472c5fd80e317fe2fe41f281ef0066011c01e85350a660b045c980810056035c0708bc90222229a160cbe900862f5c5ff8bf907ca2f9c0f780330a5e14cc03d82c10da23b748bb83bc8583472c5fd811d02222fb45e48ea305822fc2042cbff17f20f945dc8b9b1726030c3f58085022a045c5f691c117f502163a58be704b62fa40218bff03de00cc01e852f0a661b4476e808517ae3d848b1408584b62fa402385350a6602146fe802b1792035c453d0af05da097c5f947eb97f22e6c5c980c317722ffc1f2874b17ce07bc0198047007a17342de8e6d1d82093c41488a71bfa2f24085852f0a663d843f548a790522e4c5dc8bd7227a1b8436a8117114d2e6e299852f17230ef421b8bfc914f472c5fd478b97da2ffc334878a8e972ffc3a58bed03ea3ae45fc83e50a5e14d429991cb17f60474334878b207e322c5c98229077a217c061841b17ee01143f5478b9cda0cfa3a5cbff1d722fe429785350a66080461c9131038a0aa415f8bb923962fec08b874b226a00c411483e50b9a16f45c9825101864204170825b17d11d2e2e58fd505d11bf61048e9a89ff14c47c48c148647022c1918531088a3a845fb844909fd0c8e045832309fd1bbe39186ee89ff3ae45fc432381162ff405e852f0a660ef420d843720e22e4a174c52f0a660ef216fc52f10bd0b765e982dd093e128c5e742dd98e212a45e8424380be018427f422b89360f14561408b811631a2071c04701c5022e0458bc102be310a0bac0b92299030603d80c10121022e5fa817518560e1c1c58c5d183609640458c1282eb05d46348159188505d65fa8be104562e6c0ba83231dba44fc11486fd1e26306a115cbe101b6090c0ba83230de22fd408980f7055230e46058c0d045607bc6d68c6c8487010c16e8f21182508ae621822b0486306a115c03117ea044c062917482eb00c416f8c130086319c1158c1b03ca2fd40898c65114e0ba436a86eb04fe08a437e8c431736172c2de817502aa41745f0914d17511bf62978535045208b48318c0a84572fd41158ba90dfa2e6c03c832305be304c633804305d23b740188113187e302c0f191748dfb08ac5d482df1826319c02182e9006214bc29a903f1816078c621815517c201fc5fa81132309149606d8f9c84570b7c6098c670a4a0ba45fa81131816078c12f8c5d04560b6c1768bcd0ddb048493d4525808e08141918edd0a5e14d401d8c39038a40fc15482291736420489e810b17c237f45e642df85d2319416f80c9017a306c12d8ba885d30f4c5c842df85be3c8417d8bcd02160b7416d80310dae1bf48a242df8a5e14d417486fd0dda149460d825b175245a40558b9b088a112481f8c6318160b7c0f78c6c8a4b14bc0f58c0b0e960b62191c6f906460ba61748f20864700c460980430f162f340858525181a1b441918c67999e3192191c78b179a0c8c1fb83eb18d6319a667c0c717e90c8e3c58bcd0c6618f431c85310c5a0c8c6338f8718d7129463143238f162f34191850b18d53036298853307a62e446d68c6d07b60f3c6314b918a5e14c4606478b97221e2c60d4c6f816e45a25c8cb9118ba17142e6827102f609a2606cfb118192e461b285c50b9a1e2c13348a78a5e14c430a859718d91e2e090927b18260b6c38e8525039a06446058c390e970afc621452583d237cc63643238a62)) (q (ReplayFast.packedGroup 6 0xda48f3833e832f065c46d8f4d10b9065e0cb84ad10920b3c7a08844859f004c325806500c600e401b806700d238041b4884100221aac4058e650f8604ac272816a832f004c325806500c6019c034819710920d4c44a8e0106d221dc00882970d560adc406830f0f2a19b47d782ce832f065c7a683591089065e2f18527041e065c0098e010be2192c33a806500c600dc01e806700d221041b484e500221aac220880f07fa10243d986031095065e00986f3032e0adc187859c8de7380414382970de51d5e0098e010b3a065c14386f386d23db4442459d80260da4033806500c601a400880130c961aac8f7880d0f2a19b47d7853f8aea1226844894686ff1da40a488cf06fe3d34429437f8ed224e4009867500ca00e401e80670552354c18e8331114a0d646118dc719f63bfc24a8a8510fd0b3e2ba908911a5062e01d84e31ae105260a4818b0ed20b3c49c8f4306fd0b3e0c58013006e00ec29f8887059e20bc10b833f0de617cc127835d0bf609c48ab885c859f14fc0c583af00ce0194197803b007a0b3c244885d035e358a167c03900760b3a29fc3af00ce01940c5832f0026018c2ce853f04520a1418c8037007600f46b18cad045a36822cece41110914fe1b392a7115a09ac41342cf86be0b3a0c5c06700ca018c03480110ed2004c0c58757112228ac427859d00ce0194031806900223c7c3d1878f0f4a3d74009864b0cea149c1d785e111523e8429f89b90fba15d41568854909f213c6a9889e90ab422442a48918ed224e442e891d115206bc435c717105d16764528d5310a5062e3ab806700ca018c034801109ea13743b4806500ce0cc401c803b007a36246858e1f1bc60ebc15788528293259c25b806700ca018c03481490022259c009818b12463c7c36588111e5e256a0c5c06700ca018c03481490022136c25f8039006e00f471c8e1b1a1a143c61a414992ce004c325867500ca00e401b803d00ce22341e5878b10ca0cb40a4818b195a326c5ca84952005062e4b383cb0f1605240338065065a00e401e80690316259c1e5878b0292019c032832d10ca22342ce80130cea21ac448841f0072225c67e85151a05225e24a8a6a9123259c33a803d1852371c4c983550eba20d4116862290d700f428985111ba6107c6ed459d92ce019401c803b007a019c2ce83cb0f160cb40a4886b19de358c24a841f1ace35a42888d648b3b0194031806700d20044448806700ca018c0348011007600f444b859d007200ec44c8cf5092a361244cc03b007a35d244bc06700ca018c0348011007600f444b8d770a1235e244bc897007200ec20f88990a0e35f424a8cf2913300e401d8d87092a33da44bc03b007a14142888d77083e3602448c039006e00ec01e8c991942329c24a8ca30a0a3292435c065006e00ec033832d0292327a3d6c35911691e2e14c81968dff254441188550dbf06bc89546d784420774881462386d60c641c6459d9aea362420f850b1afd155e20f8fa4895b1bfc8fb4489802a21741888886802b0c6418e88408027004c311896d002a155c2ce82a9095a0c3c1af848912e91676005806700ca018c03480130c460054008896d10d60cc418e859b807200f46818dd31bd212546f385051bc1155e00580130c46005437f886b12da01940338331063a373226bc11919fd12b643582971f2511be18e8ddc882702cc2379102879f0f1425643cb911a0d9c45e437f86fe0d9c452876911790dfe43f876911190d5e14b82b684d70d5c379418b897e3772009c013026e002c81b4149911a219418a896680270194033896d00263bfc8028351001621ac198831d1bcd004e448896d002612ea00ac89112da0d9c461401392da22440cb83670532230a008c18b00ee0044009801509ce0dfc0a488e909d613bc46688c914b609ac1e74149831601dc009801509ce0dfc0a491db07961eb42cd841309ae155c27788f70aee23ea2abc9610aee255a26bc5571212255c49583c509ae38a22abc4e709de435c4774413928a13bc479414986fa062c03b801509ce02cc204814884d71684844414b9eca1f62009c18b00ee00441be801509ce004c2778b91007600f42cf859d0aa617b44644013807600f4273837f11d217b42ab855312da167c318837d113100461be818b00ee0054273800f002209ac36b80130166104c0a4c14903ba229a009c0150796476c20d84e706fe004c4848957078a12344b0847309b63892009c7690026005427788f712062d343c58ef90ffe1b7c143814b06d2225a36bc4e706fe1b5c3d6892b09de23ba3d6c4eb09d2242236bc76909ce0dfc36b89750b3a42242ba896d0c26258236bc0b30ed20df427384eb1246167484481dd0aea099448b82711b5d167600a803b007a05242e0859f0aa509ae1be818b00ee0054273837f17260f3c36b87ad0b3a183c059846f04d609c4275890d122217fc74189168f5b139c0c58077172600541e78a5b0b3b139c1bf818b00ee2e4c36b84ef11e60ebc47b803d0f5a127c25f88ff0b3a15e470e47ad8f5a23fa36bc015079e00e401b895712861b5c49584db24591b5e2f083af09ce100427489090166119c23886d712c12e4e1be8015172307748ed80b3114f440c132821705091fae1d78e608f17176477e47698c86456a3abc35f0dfd1d2e3ab90c08e2f0d8437946ff813a) (ReplayFast.packedGroup 6 0x9bc111821f054200ac0828212912307fc168488d841e17ec13b8ef524650bc617882a0910f06bc7248e351ede0e24742873a839b05d437781cc8bdb19dc80e42278bda1a042e98ecd044e32a4015434786ca0d1a442c5ff099521fe1f8848c90ef448428d477d805e00d420085db0ef921c61b590d288470dac52243ff87fe176c239842290d71f7c7708ed890cb43148d540e581ca498a42ec28b006600c479686a490a7138c662477d884e214c3be4859856a3ddc11a41c1838235c242acd910f2e1dfc01780350bca40b2429c78f1b2100460088d94909f0044523414d802205320dbc011036d212e0088c7a8fc700443f142a180220a82424c01123f921160088c32891700442454809802220223cec0110f390876008821c90830044757456580221592041c011010520d60088f8488230044208482f80223ba2413c0111d25208e0088e8a805700440154077802201da410ccb3045a35ca40dc9f5239d2066293904e902b2e0484546a980220fdc35442958bb60a5216fc04505bd1fc633b87dc86eb175c1ba47c98b522da23d6c5fb2391131632a84c4852311cc148478b8d023f82152c5c7054918ae2f0862a8daf178491c40f7821603da1b8c3710dad1da60f1918285a3027416842d7813a0b5a169c09d05a51d5e04e8fb48e4319cc7fa4717843e492a0c6c13903191bfe2ee90f08c2319dc30846f38c9647b234cc64b23dd182e63f80728b3f0e6c83c459d8bb634022cdc1b9224903de06c80f6873f0e7c8b745498a92159c7c34549813a152216fc0c705bd154e6a483871b9914fe1ac8cc289ff16ec2e08468895b3af466281c2891317ac18543cb8236046433743bd9e3e437c72342d5813a0b521bfc09d1d450d7600887f0858300bc1604357817213fa1a7c12722d90cbe037806d0b3d0b8e00885990ac90b3e1ee83e51c2d0ade2778daa85230ffc2fe84508297083c0a58f69070a3baa135c289062a40420e3c1c71a9a0e146a141c7871646820cbc7550d0a1b2c4028f22831717cc1258251033a071a0a4c01100923d42055c0bd089202aa034c2e32289019e78384c680cb0c746f54063877a334c66a844719a100f6144902e80773adc8454013875e004a01cc36b04ee393c90840379c9e3c32016c5fb0c3100562fd8ee480271a2c7a98e6080230054009814903160194031806700d200e4008802d1bca1fe47268f2f0a7e004c0a4818b00ce0194031806900720044325802d0ff2393435583650ffe1e5400a8de50a4e00dc11486830cea19b418787dd050e481c15b86fe807300540a480370026062c32580390d161ffc3fc87951c9a22142fd85831766182c336403983160c640c5801502921c847bc402d82921a2c01b4015806e08a400981490316192c34186a300ca018c01c803d00ce01a434587ff0ff21e54726801500223cbc7a2902b091215d4336866b070a12d435f8285236d00560098149031600dc34588050d9a1ffc3ca87490bce192c0168015110a0c641b587c90b2a188c77e838f07ce046c0f982750b220a443b7804100b100560338065065e004c0a4818b006e1a2c3fc8e4d04521a0c35180630bf609dc90886bf050a45646d388710f16005201bc1490316004c01b803b16de15d42bd882321122064058c36b0f9500ee4138037802605240c586830d46019401e806700d21afc0cb80370bea17bc46b89350b420ebc0588579128e422419788850632374a01bc19700261a8c0a486830d7e085c0c5864b0cea019403180370076019c034824f04e209ac49a85a11ef21fe44028e4d0d9a188c442801121123d144a3426b80ca00e401d803d00ce154c7f385750662216418e8d030cda30dc6b682ad20a1065e10b80130292062c325806500c600dc01d803d00ce01a42fd85d9032e093c138908b1fa2473440080110f5618642ba85830aa60dac43f4197802605240c5806700d217d42f785a11ba2004c0a4818b119e3be45b787f90af639344989211211221fa0c5c33f002605240c5882f0d161fe4726806500c6019c03485fb221648442ba8887211200447a2894c8317052419f85d90d0e052419f85d9002617ec10b806500c6019c03488010ff21eac7269211110e00447a2856b129a0d948ef41498316065c43581490316065c1a782cf0ed20d5c135882106ba062c413435d863a004c325806500c6019c0348ab123de00447ba4357832e05240c5834f059e0d5c38b881a86af354c00942cf8ed2004c01b803b10a6205442482170bea093c135885904e20b3c422434f832e1da40c58013095a0d4c1ae881b104238043ab8819061e0d5a0cbc18b0292004c01b803b007a259c4708835042e447c2fa824f12b609c40cb88651fce0d3c49f88bd059f0da4855419780261a8c0c58835006e085c0a488e10bea00ec12786bf12b617ec138896700ca018c033806905520c748ab83310b360044446418b8026062c4b3814911c201940318039006e019c0348197117a0f2c1b480112056202c73287c3025613840b241978316065c43283510959065e009818b12ce1a8c0328039007a019c154831d06621afc6818dd3186e0c74009864b0cea00ec24a8e53150a1fa444687db200a0ab46b4418b82920dfc0c5806700ca065c1548331035e00ec167831d1ac10b3e01d831d1ada1a646b4418b832e06bc009818b0f5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cda1f4d27d07d1157e1b58a568427198c10944b38c9a0c7e2fc857b080a157c0e583c10825084e18f821284f739142599028832f0da40cb87e11d4e09ea5dbc9fb1c0229325d8c3c51cd12eb67008998967b2d241b38a80837706ec6944a7994f22cf2155c7950bae160c155902e815b18240564bab88063acc2a844b381fe12ca20cc5830fb1105e20c841708ba00aa5d4c4e706ca3b225d2cdff1a3a128c7024ba38af63b525d0c65d17370a3c3ee4923811a428a401c6cb1006422a21ec685100a422a178c5531be102ee92382f0800702ec00142d992460b646b581eb1b490b660f982d885a701cc1d2843c847f0a5c169402191de08fc01091be928f35144a38d3c953f2a7c6d84b958b061d5a5c9c403221d06760fb819d22052e461f88440971318bc4ef4b81956e2c7c7008a7096db192c854866c96d717ec7dd84c896d3149c33c828b24fe39825a3c28b18e90a8633c82a0874317642fd83a096571fec3454b139c76347c2528e2a8f43100c3d09082837302e40dc9048960f0cfc575836715452afe5568e0114cd0c0e1be8302950b192c1b4828b21aa394a441cb6311062d9a535c319063a27ba52dce631719021e20f80868fcb2d1c3f285ad10163c32523c047009a119a0edc1db00550bc6178830690e3195c4384a358cea194c7db8f44815b02b480b49f58d121fe478b87d6857707fc15d49578bae475a374cfa50dd231ba474c07f0b350b660f781f511d20b646ae45878b0e0ec2221c9570885166e063859a902b17ec40a408787ae021a0dbc35b036d202626d8808930309c44c044d78226135a1a9c8c906a510762ed841c924707c449141b383c606ca19ac5e106690c163218304908b0df442242c1817e0b02043c0c3010d27562fc8cda901319fc404479d8ba21e724e9c36120b9233631688cc93a33d3c34742698b76170c13445cf838e173a4abcfbf07e6255c35649cf93560d9c4cd49818b8e174479c492b925626024e6d24309d613bc59549a39d8a3b44016428185060a0403b4993a14e186a4c8c5d70bba22924c0cb13161525b61fb896c9047208c61d8b8892eb02f40648cc8886310c4452496d819e12324b3c1ed03ce356a4b0c5d91d2a422a4adc1130232340a380c70506c60ccc3804957888617c47df843f08160eea4a8c95102cd09462fa825092a305940508362920716ec87448fb920623ea00fd0dd2336007c07e494d99da0e2c68145cb9ab234ea15dc2bb1f99043e2f8843e8007043c00140eb81d6408c08344398b7a172c21c4947870a34da4a2c0e12061000e173800280df01d44a2406b80de01ac25f494580e212fa4a1c12311e5081e10388c2859344bc164492b8b0615ec583490d921a24aa49fc31114f924e6293852916d924d613b8987063225ea498d1950b0628d2320c5d90bba42fa2a3cabf24ea2daa0cfc547033e1902495c91119ca043c6744255818e0104086918104a90b3e063818f0e121c2c36a82df059d240e062890291f723ec481490d8226243247dc0c911f5190629a8640924707b40fa8d5e923b04fc0154917809607e403b44d7823a135a488c1150226042c68748c3808e230a1edc9111c6e0f6c713491187ca0f5c717490d823204346734909808e032c03b49039a7232f4663461f83fe081416a400f87e2003a30ec61f0b4618722e7cda71a760e1c6d9400f81a6003a2dfc5bf0b9e10fa18fc609063d23fe6ed838b1aa123ee05d8cbe81831b8406048f7824246e2218c5830aee276200fc01f0145003e00784308117011404548f381d2041a21ec5bd0b9610f215ec09d057a1902477c23f253923a647488ef03e607946c948ef91d236340f48da491d3079c0fa81f11b1d238672291db1f9600a490b48db9c6632dc20f8e2291af33242248db690472e24226844719b120864108db08e9b081c4114451841e3d9c3a686fe87870f0c22848199032202a2e2c09d0a62198c863435d841e39fa008c047002106760ce81c2858f07d40188115058d047608b811b023a33a2164c5cb0b8a11a212ec0cf008e04a41ae423981aa0fe4246419b8336097402583f50a963a6411c882f0591234e3398f108c2b433c30a886a919f39641c784af821a046c25748cd8b7a1a6a464c28b051e27f2461c0cd00ed22f62fd90b6916b1024303846883fb012c0fe807687d30fa477383be890f17ec32a8f9a890b121c24280768f6b40443da8e60915b348c69586151a611536059854c86a7298c1448a0e8533027414c8353231d2296456889f13aa27444528e0106fa2642452c8a5115b22f44d148a5915a274c452889f13aa274432588b4917b485445248b59c1e0da42ff8fd31e7e27341439206915b22b41ac835f1346260444f89d51aa62742456c8a509c637bc44f89d506d228ac4d148a786d6195c7e948a5939e274444f89d513221cae32b836b0e563b1244fcacb21f122663078e70912f0a2c19e414b8516052a2a0c7750f2a150433681a5061e0b4218ac3150ca219ba44ac58310351ece1d78f83201d10762fd820f04ee0da48ac888d20da1f3c20e46b785161ada208c30f05a9075e1be85d10822075c88142a1851640ba109c1dd042504062ed87ab083a1eca004c4dd1fc5001614b82d08007079400486eb014e000c002810084df02dc0dc8c6e844702cc0c242138c0e47141e480b306fa) (ReplayFast.packedGroup 6 0xa6e25284a31bad0a562f285df1611085625c8184832b04dc21540c186d2157a05dc89f09b613842718f7f017603040ca8b6716be2c0c56885fb0bb60a541b4841d13920df410b86551d8a203c406880b1eba1eac3c78b4723be08545188b59050e0d6c23682c316a50a5626d84e3110508565a38a3106b642ec8178b52832b030405d84e109c606545c58b1b15d208541b486551772434c16982131685085627180bb032a03041644195818202ec27084e3032a08542fd837d1cba2adc1b484c509b204ac90c8af8842b065406080bb09c62bc4005837d171a067c3278e971c1a32241c38dff24da05643f48d2d066e48ba0cac0c10176138c2708a5b17023bcc5e040c18176136c27180c116ce06548028a8a832b2d7c09b8e6b1fba27248f28a30818302ec27180c1200a2e2c09b8aa110e210ac5a140c1a00a04dc05d84db09c61384060842b032a29c44388af8832b3bdc78f86cb10221a52060c13715523f7425d8b8c8177136c27080bb01822d8457f85e5032a2b343b183690d1e2a1c77e87f916ae393473b8213179a2c920cac4db09c22bfc09b8ef90ff239340ca9005150d0656880860308562ca2060c0bb09b61384060829b042a06542fd86551c1d065684587f91c9a0b6c55688a1113a3b6455d8213093606545674215960a002c84587ff0f2a20043d5877f125224b45b2864f042a3a5c2c6858f05290a6e80280c18176136c0608a3521161fe4726811506d20db45d98a88822b484452b40c189b6138406081150162299a08acef90ff2393409b837724323b649088a74818304dc5828ef910021eac1bb8e6b2432272c8f18b2e8177138406080bb0f762c742f2840100ce04ac8428713168902ee3dd80c109c20a6c84587f91e2e0df408a80bb16410a6e06084db09c2138c298837d1e8e1834095921903121afc4e6852108e20fac4ea8e4524810a5614a83cb22e902ee2ec86870ff23c5c3ff87950986154425b864f24da184c57d8c27061e15d458b87310cc60f041e484b101fe02ea08ac4e709f23dc457d40c189c61afc06081150f762c1a08ac0c1066604dc14d833f1e823f74215815f02c20ca44fa811514d6152214dc1371fba2f52060c4e10b7a1eec2ec8f0910aa3d1c77c860d09ce20043fc85210efe1cbc3d58e7708e20a6c8d283a5075e0e9c2e6812d01822a5c29a832906a649944fe8de1092a338229ac09d1fce14d44e740c180f60d9c7b3878312de16bc108861b0d8a03022e6cf091df21ffc3ca8aef0926298a2dec333026e3d047ee842b02be058419481150a9249946a5893e8a93340c6928cb1108e350a29ac277041e18741188575243514ce27490cc8a63139c7a3452f8276247228ac21311c114361b486b6857b12dc55a407380e60af225cc073214103ae03980ea833701cc0cd40e580e60392113c073044d1166039878a887301cc84f435d80e6116212bc07304ad0ae603982b8864701cc2e942e989da2b8c7b842dd818e49c2169c5fb0bfe2df2164c6b5067d0afe5368e0115650aee5b08a871c022b320cad08b0ffe1e5440087ab0bb219cc613879b13aa0cec2d8854f0972079c0ca424f8c9a17e47e34243a112126a11ecac308e62ad20cfc4b7171904462758b6a815b0a0c05640b7816e457a077c23d0575007e271801e81c70fbc2a440998bce0d72039c09901c62334039850f0a2e3ad4088407381c603bc04c88cd0a1a01cc1d284390a6214bc31685970b7a1a8463e8c8d191e067c20f8b9d13a62ebc164844d0c1614bc2988b31166a15ec59940ef8132038c31685bd0d42026403983a5087214c4297859718fa323c077819f083e056c5ce419f8a6214bc4958b091f2a2c42088c099191a320c24f8c7281c7025407140ef81320ba2071cc9301330264026804901c62e1c16e40e389c20264121804d009214bc282811101c603bc305893c8223090c02680490a5e14c449b894b1f2a038a07cc0d507ee210204cc09901f214540af8c5681f3026428885150645026607c82d30132144c039852f0a62044473a8c9719022e7c305841f057d044607c80990a26315c60185310a5e067a07cc0990a26058462b4099849e057c08881530a6a14cc04c80f9005602bc41a424f89c60254191419f8b2e067c127411182c2057408842bf92562c22127c5cd0b7a093c03983a50a5e2f620cfc073074a18cc31d86390a5e18b410082bf033d04460398c4d092a2efa04ccea3013201cc1d28bf118922e640738bde813302645fd811117912196307886497b3303c60f88a4939f273c4f3476787ae0f1c3b3847e97032e045914bd78c96439c3374a35946a2b4a045c1e901152f5619f84bb154511ae922807508d52f4e01880351a1127c62269048927f2f4c535893e89af27c4517411589ae047408a4b3d967a2b1a08acd3f022a04646754bd394d6288a5e8c1af0bc608d25e7c64b063a0a2c1b48f3b211d0f3e32c83ce93e3280c1b389f0979b13ac2778b288c2b100c30a4827861a0c1c81e88268b8f171c4f88319145d2f161bb8bc4978f197401e41db8cc61cc48ae83c903b5171e18e85c6978b13d47644bc38b0622925e0c5fb177128d65b283671519171e51783111511105e2948a348377171c2e8837d0376496c1be8d29082d2eee868861b011a0ff48cc41bb86fa06ec20b4bb98caa13ac7cd47e19de6)) (q (ReplayFast.packedGroup 6 0x1a220cbc197011228bc5658a4f081a2864778876314461c4c4fc419782562b2c0448a2f032e293a044c00b087e29342668a190bca1164430808914162c343f18a2306ca15aa044c43f149a133450c85e510c202241b48809144615ae301852f8caa3f42266c40d001511662798a4f08b2103450c445989e6293c2788a231db2202c3fd843f1df2293221fc8611096282c26e833f099a293c2068a19083a261c5728fe2881b1a8c27086bf087e0d1c4c38a2f081a0d845c4443f8d4613840448861067e1afc2c38347141628bc1ac814c868f15ac4c384e101121af419f8a4f0b0e282c1ac808909c2261c2c38a0b0bf646cc66186290c5e18c41a3852f1446102422c43479472022427089870b0e282c2fd85dd04ee21849528a23080613b41a387ab21fe186c52084710e2e1e7421f45878bf6177413b820f22b222343e78bba8ad713842c383610ad6277a2c3ca4d20b6288c4fa800a8ad7416c511840310c20a9c50586930d7a293c1b484ed1bf2202c77690f70991103620686dd1d6114be33d8a390cea023404488610142261c4468a0b1d2228bc20184ed068e1eac32290ff0416290438b86090f3a0c8a1a3c7a5101e13242b5812b068d12ae0038e5f1a650e7e0f881f50c310b062fd836905823b92088c401022101ce2a5839f00e5128e07081068903012465d804d19b212945c38cdc87670b9c129c10d20950586022803507aa45d2060c11b07ce45d205bc0c11469001e6e08d3b09c6001c68980b702de348c1298cf90226036c1d98161195602fc03d8f5f1b46063c11482a90e010ece0038d13016e05ec54f4253800e344c05b817b02be2a7a05bccc904a6348c1d980b71b72118e28880ba816f057465580071a263a8c0af807f017614146e1859b089a046405b852f1b4d0ece66482531a4602e42708cf90226063c38286e720920ecc6dc844d11ae370c8b38505236d0ece22285070a22370c8db844f0c75094e0038d1302b20eca04bc11311d1001e6e080071b7214446de85070946370a003c0071b82057465580071a76031c086818f0e0e3b7404b9165012636d420d91671b6e094c2548dc284a7370428284a51b79025e6e0807b02a6348a003cd3b018e37040868c21183a33e42318cab031e1c14383870b0dee3b7437887390ef2451407b865d0512413c39387d10f2202ec25a849707ba107c12a9165012e1c3424080070bba161c129446399f234ec0638dc1184230742318dbd0a0a370c33e90ed1b461c142548f050dce12ac6db828907da1c9c3c8849704aa07841898da702522424320467d8cfa3702231cd3b08e2370425a852108c619f60ab8d2288c712d406390ed0e0a1b9c25291b708c636da320c9f11991118e2318fcb199225d48bf463b9f9636da297c2c510410ece0b88a9e85370a6c68b42a787660d5409b909a82770a9c09d8fac876702841aa821b20ca0d543ce8ebb014213844818169076614ba31ccf6313f918ce2f390cc8c5b031c33e461d81761472305c57b0aee2b6214ec60b0c960da430e831d05163cec14e873b0eba2724877838d0bea028410b86ba8c3b28c41b485491459182e1b485f109ca182c66280a106c2354c5148a2d215a3ff423890928c17354c4bf45d38c961a947ef84de8b9b02ec28d42318bce1a2c8e882308b831004308820b1e150b0620e82c085ab057c16a45bd8bba09dc161c72f0f560b0a229c0b9018e114a2afc5f91745134e35e90f8870309dc26989ad1db2202c3fd80390701134e13b80390c8226d432a85fb0f7626bc3ea8b0d13390e0684589b4857b0c7449a42b789c614fa0edc731009a076a01ccf4300720af41af82b70caa0e0426985cd1e02137418584890b8217542de855f0d5516f64d8820f161220344058e650b79173626982bd06be0adc32a8aff09d61aac406880b1cca138c1858489210e175458489b1041e16f619e82870a820cfa269c2bd056e134c945865515fe26c427586ab101a202c7328f6714da138c1858489067e16ec58485791f522c42269c2bd056e3c0426e830b091216ec2e084d30abf139c43a44d39362195458486ab101a202c73287c30256134c31a833f1f2a3c54588438180720e0415e82b72516138c244855f178626ca2afc6551d8a204c366880b1cca2034261880f0f561cbc13b82c1071a2374334917a8703195415b8ec5101a1e5440787ab00720af400a928b076a26ca15ec2b7057a285c1c08a18858317ec2ee820f111a09dc3e186ff071a186c1c881ed07ca046416043818caa3b1440687951c0227b41da85750af6422450a42bd856e1ada01cc2b7156a0e044ff831d0072126c2ff82bd17ad0e0655a84e309120af45578dcb156500e615b8ab509c62acc18e86f30d3215d45579089198a294c01c899c856f3d0c15b835f06c20da44ce89ff06d6294c32a8380833b06740fb81ff1c150e0655a8ab3063a17ec2ee827723ae0c862ba857b04850ade1b48f43056e04ac09c8aad09d60e043e784e319862ad45598aaf0b0617ec2eb832115bd0ade1b48f4306ca138c6618ab5156648645578aab057a0ada2a4c64b1b7508564b69121042914d609c8ae68a630da458244b1a0321a2a236c6ef18dd10ae504836713ed0f2632a84cb09d61ff21d3ca37150a2b5a1b6c5750486297219bca13083a28f2169c31d17ad0b0e37f81a50609) (ReplayFast.packedGroup 6 0x5c2b24049802e3cc2023c017105d00ae00b802a8037005c03b40198bf6264a00bc0170032142c287801a8033006402380490309012e2f885868033013427a804d002e141c095801900b613e409b88f111460da4323804a80b7005c02685070a1e13e40bc81370032016c00c83691c21016e26c889a809b04ac00c9247027204dc1b2804d114613142fd88b0809b491c09c812b00b6138c1b28019009a249c3b1837d10f5016e923836500b61a144098019009a247c5d9891a80b7491c1b2805b0097006402590350f86214440f908706b6249c57087631b2e243c13481c080b70064026c6551ba9006600590f9003100766cc82e71b99006600b805d0032007402f8061009a138c86e8fbf10de03f41dd8971066246d4237404d802e0134285801b8a0e006a026c979002e01340238049090217040c2892f02561834476848309c2242c715844f1c7900b62f0843e803701340248b12802f00b427b801b00b60134025804700be13fc00b81c3050a146c00382770702219440e8ef104ca207a0e1c02d09ee13fc00d8017038613c2132c4f50b81070e26d81c3009a011c476892f1e8e139c23388231215070e26d8683009a012c13281c3238615d45b784ac84cb17ec26d86531c1e099473588a284cb17647778e5b009a011c273846711360ddc92341c3809a011c46a89131e8e3bc4273846711f1005e00d801704ca138c26d897911ca249c174827103850ba6026804b008e3a344328955120e194c1744265802e006c0238481009a012c2ac919b11ca176c0e182711d1a21941328955120e0d9477d8473101e389c3d584692415070e2fd804d008e070c48388231cde139c3e78e4d22023d144478e4512a9070e52381c308ba139c4938365090d005e00d805b002e007402f8061050a028c28d800704ee0e0441b84e31f7e0ee446d45598a36466c4bc451b80b6017c142883f0a1309dc00344ff89c200b4278cb870a45070e2788a46803713fc4ae805b009a012c00d804700be120427190dd23363efc42d82851056070c49b81af1af6360c224886511f913fe4b284ff11fa291c27887bb123513fe4b28655009a011c41184f5222a246a22ec04d008e11748d544f7805a017403084fb097e1482256c9690f76247a234c4490aba366a134d15320e61da2016c269067e146c27c826911fa00b428d84e700160a8e7a2880d09862ec2134c4690a3600b400584e71e8a20343ca880f0f561f043298509095a0a8c2bd826910d6137c42642698a1209a47de890684d3016c025804700be421c185828504d10a8e48089690546421c244883321fe24f2151c5590036017c2b0893d0bd60a8a256c4f90a350a8e32182a288d3002c34186a30d7d00b62b9851b0a12139c026804b008e017c03084f70c0a00b4485897109e222d4303892f11da47142b785a11e8e224c4bc853f06ce231a016c51b0a120134025857d005a24044b4833f0c0e17ec31d856e805b006400b801b003a00b427c8b4c805b192c273804d0096011c797880d0f2a00b445a89070be23d3442684df0aea160c338857111ea21e431491a2805b139c797880f0f56142400d805f08d2241c46585db005a15d42c188f5091212b2016c04b008e00b400a82711d1a2072234c4e71e5e203c3d5804d0096011c303856f08d215d427f803911c913fe2ed8981005913de28484e7009a011c47c894b129e13dc27f89590c963cbc40687950b363c6c4aa459b8c8a0c2c26f88568ae7146c2b98acb129e2564284859b0d7e191600d805f1296160c49985eb0c861224151ccc50545166e273865f101a1e5432587ec8ae7146c28484e70c8a19f42ba860500b60134025804700be018435f85a10912331429f82850c1247142b9864904ca3ce41b2820b0d1a21bc421859b0c060c6401b468d89be1fa43f38e651c9a225c32f88c68cfb013402591c28c8b1814284804d009625c4301857d12d20cfc31d86710ae215bc44586290b763f8c18588330c834794044463b867e017c03085750b42331429f8833117216068ac87cf002915f63028f1a8ad716042be833e8a372b2c2b5863b0a36002c2748403008e012476c880b1dda446c0c2463b8ad618ec2e089268c7715ac28d8047009217044978185025604dc45184ef0e9d1706023804921f9146e023804d08ce017403089070b8223c426d84bf0a351706023804d08ce1eec485459b902e09dc42d456b80ba018425f84e30a35144e0b4905302d9140e35e8fd68a030c641888088899b0d7c044443da5523f9a1e6c20f087a0cf2195c5030d460f3218fc31f0f7e1f4c059832b0676082c280432b8a5217e42bd831f0f7a1efc19587d307fa37621a3c51301750b5616a82d081130d1c526868d141619e40448f8d09c628bc7df919b1472261c29385e3041e133427c84fb1446293c20183690c06395c52244cd868e293427180890a3e11c428e84b50d1a282c8cd8987041e3efc51c85e30a4e3e345178679087e28647cf833f144617f45d5443f88023ee21a3c089068e28bc27a90d71996136c09c8a190922147428f84d10bca498c77c847107fa05944918800868f1eec52790f901130d1c0448f4114150d1e044925d1415065e3a9880f164902260cb8a4d011228bc21f8347143111662e087a4887f065c52686bd149e0cfc2fd80891c6228ba206c685100a))) (q (q (ReplayFast.packedGroup 6 0x22a439384a100e1024e0c9828b0a4e19dc10880930e4d084600987af201e3c9c0e9c0091645024e0c9828b0026003473b81d300122c8c2ef833d0d0e024c3ff82e50e7e3dba0e9c8a909421eca049ca730aea422458b85771639013e0e986d8802700340c985270cee013c00988eb11ce26dc55c85e3035e0a2c107821105423e041bc823503e603cc106809301ea1b8415a8fab0e3e1d0439d812d1eba39dc393854321820ea436286d905de074a150c28b035e1cb439f82a103330ac43338b2081e7083c14581af0bc61b5436386e10e360a7407982d3046a1cb439487750e7e0a8473b82b10686430409782e503a6150c0cc83a90d81074e2ad81d285a70834049429d841e0a2c0d785e31f562164097809284231624590420d80f6101c14e4013809e064c20085e1075e08440d780130fd622a43d987b709ce12d43c0842105a611c410642d395e212845b44211809e26ac00689e70aea15e41b389dd2112266a027c04f04210a360d787eb0dae1edc09587810f320cd2108c21116460d6459084bb1dfe29ca108c9b7032606bc34587ff0e7e41840b5c221243a29ca027c00d009e279c2c189e282630ebc2f084010d0e183440087ff1eba1dfc3c7900f084e469408b81ad00f60f940618f4a809f064c00981af0fd61b5c31587b70f7204ac04687990e8a26e483080f1009e40cc554404f86b2138c0b5400d809e00342eb819302621ebc3fc87d9136e06c60048687164504c6027800d0326149c33b8b2102622ae41458af4826306c40988b228363002450f89b682631b7c73589b6809f00340c985270cee10043be83af10760ef47238ce30f5e1edc78b8799251226e403d80f3096e127c25083990e4e0a2c146896f233d003658e81931c8e1edc3cc89b901e620ec3d78f17251201ec1d781170eea1ffc1de8ce3080218f423883e3096a139c061802f0bc2149c33b804f02621a2c1068977001a3b1c38181b0841b002c28c41319c8e1edc3cc883b0f5e3c5c944811719c6100431e83e3018600bc89e86e112c61b52027c1931c8e1edc3cc89b901e620ec3d78f17251201ec1d783bd19c6100431e83e3018600bc2f085270cee013c0068703041a44f437086e50ed611fc225844702621e9c1cc82110d89083633b852708020ebc2f0883b077a064c31e8e470f5e1edc67183e30f323c5c944807b137203cc027800d0e0606b40f087750ffe139c29b82290d1607240d8820d0f4e17dc1698d7509c6067a169c3e916890836944820f026106c678b9289080219dc0d8400d818600bc3bc86e308fe024422584470f4e0e64106800c83272874200830709ce064c671863d096a11c42e641b1889604c410787a6832728740c988010bc23be41698a50832717841d784011eba1dfc8078421205a07bc06181b100fa1f2483f8192822f0ebc4dc8117092d0c1e2f083af080221a44368f1f077a392c45487a50f4607bc1f3877f0f1e108481689b90186045c3688715032606c63088a4a8327064c3e481b085a70ebc20084e300160ae42738f1f1c961e9425a877f1a42148a15cc51d0a3e12d4238802c853b083c14583430eaa1b2c26342198a0a02ea0ecc5790af62b5a0c5c1d9054905b610c929880e3321424b40098be60024271830a80c724c404440099cd60024271800b23350026004807102da2b3c275807102da17cc0048acf10a62b64031836103162ad422c8f1e831701c40b68009159e018c2fd905b1586100c787880b1dda10fc264416d80e21434044409b955e354c509407180e20026572800880e3018c1b085f310a601c43d6816d1aa6018c04d88530aea15ec24d818b06d6422452c418b82da018c2fd84b705a505b6031809b10a6281470089f30f5a15d484489308137160c3d640718c9617ec11480710bae160c04d8a03063a085c85a90a523ad026e1b48d531c860a7450840719592354c514406386c20cfc27190872336002c8c989df0c5e332c0b6806309c6466c275800a80c70cfc2719087198a466c00591930c9619d4031842b1aa6297456b836b10321ec2031c30d06c2138c8438cc52336002c8c989df0c5e332c35e807102e6040c0b78ea3252611a419f809b096a145c2b484bf07e60e9c23383af1c96018c594409ba526173461689c280e30c348c984e323361af40058cc506c2277c84380710136053c05086310c52138c0c58307104e04a481e83bf1385062e19f862f19960d9432584691cfa05b65168d53159901c6186813306c2138c4ef86310c5e18a466290870cf605b415c80fd060e0c24038825903150c361b084e3210e464c4ef81671d46138c0b386310c52122c1be8307061a07ec8a7448b867e0ca42158485863a3722240ca8d09762d92239c325037a0012237c4dd200111a601c8b1c88bb13942c3443f82561ae21dcd1210a450e062fd858086630d7c2a0427f8c960da4145831d179e2a148f48f3b05ce046c3ae87e7035a0e3426f80c50b1209fa174c20f04610b9e14583690e1e3dba0dbc1b7002d0a9e091821c802f005c15341d7802e075a07cc01701f10a0600b828085c7005c9184265802e12120e2c0170389089e00b8226843b005c35441c3802e0b8a0e0c0170df9053600b814c836f005c0db4179802e21220a3c017108901de00b848a80c3005c404405f802e051a02ec0170439016e00b8840809b) (ReplayFast.packedGroup 6 0x1dbc0d88c5307ea152c8d48029077501ce2968527055e06d2002c0871896308c16d852d0a52042460881e703a21c943b781b118a62e3c0de8c411d460fd400280730406152c8b841bd85b614b429481091822074438d8043010e312c02a803507be1b1c627815d17de02fc5cb41b18a52149c33481f507ce164a0ccc0c717dd021e0918087033206c460882fb184608fc0fa81ed03e2314c6038c1707f607f414181f6836306640f381e9035b308c8b58c5283332fbc16d852d0a52042460881d10e361c140918055032646d4623410997de0bfc61e82fb070e308a071c0c7018a311c60b81f90439021e043819917dd021e0848c2302462e3c0f081f103ce07d40f68c171822314c603821d05fa0c04751807307f6311c620801b118603445d380e3172e021c62241999d46042461182db0a5a14a40cc871b03a2304417f81a9870e30f20ccc109000a308c09180550e0a0e2c60b81ff043a311c0c9c0c7031d0426091805505f63a8c608834f064a0b14021806b1882213c603916b236a00d40f18c47059e2fba02ac52d0a5201545f78113023204345de8c231796042416d82fb1d46304483a819282132fbc0868bcb02262ef408484a2832714b429382a9058a06d4603414b8a5a14a40e7413f8c3e0a1209dc5fb0bfa2d2a04fc281042e17d4128824d013e06f400d41318d363efc2f988a4825f3b0c5d486a6825b183c19140f5895e45d2061c5c52112391410983a323b1024e2fc91d681230da410785e880fb28f47df8a5080e32ddc7df8b8c809f2b747df8af0802f06bc2f1804f0f25004e00b8013001a002c34f4013802e01c40098aeb001226ac50f8aee802f01c4009800d002e2bac2eb807d01262bc403384030121024e578867713561a2c36f87ff0aea15dc24d9089178e298a03ecaf115d601f44d586df0b062bba03ec12b15e22bac2fa80a121161ffc3fc878f1e2e01f2048d05b158d01f600584e10e6601f200bc00d002e030c0488071012604ac09689e301ea2702096c12b0bbe1a2c03388010b6e100c3978f81022f09dc5a2409380e2030c08b81af0bbe1a1c3ff873f10023d7481985270cee024c19f901b1545024e81990610125045e81989e3022e279a07ac8032121030e110807117164874293867701850246340800d087201c407a812d06e202440978a1f13d104be2c186128123279c5c680910dbd04b62938677022e2e3455391091e4d045e29386770b06206c4cd86df155103d6293867713c62e2c19f868b0dbe15e43ff8b7f20360dc455140c3971a225455440939336106455340718026283c110921d0c71004e009800d0cee024c0388277018503ce19989ce81872624145852701e6279a038c00d0026024c03880c314a203d4464800b21c2293c0038f3d0e7a0df451385c923a903d62938677149e03ce2c1888881870034009809301860ccc29b85270cee279c4e7858321c619344ee800b2112391400383ef2375030e00680130a6e06bc270800b140d024e29b841b1496278c733896312be178c0278793067d013e0a5820f0516149c33b827304ea024c3da9011075a0ea43a0873b01e61cbc73b872701ea2f447b38343053a083409686e10e3e013c362409384ea09cc0a585e3070a0c6c86080f30ea60eb48c5407186661a0c1b184e10016380a009c00d00e2177c34387f91cee3c5c3ff878f014217d4270905b001601f407881650256004c848828b144d01f624c849d096a0e9428e844109ce0ff4728407180122e2c528828b001a02842fa85370a4e19dc270905b169601c43e08561170a01f45548311178e44243a8873b195e0acc095873280fb476c722840b10be1102038c00914a20a2c29386770e6a193c5c64013a12a019a006c013001a01f41d7800900e2024c24b84b50186045c78f84e70016187208bc3af0f4a3ffc3bf859d1715030e00980710276002403e800d0aea14dc061829f1f5a04ac09f92891ffe2d2c0ed8ead1715030e0c9807d075e003400980710126125c24e80090cee045c2c1866501863d7480782ad0e422e2a08bc01300122e340c9807d001a004c03880931b2208a44b781308187149c40087351df20a24554409386aa086c00483af0bc210042ba85270cee1e5c3c8878f1eba1dfc7858f170ffe403c81685bb25120694046812b04963eb43cf82870c6e0a7c39382590ada024c2bb865b1545024e77c8b8481233e545c1407180fa064c009800900e22bc400688c104522314098407d80e2004c0068193157201f429e853900122c8c34387ff0e7e41841a28a7280fb004c006819300fa1e3c3ff81b10bbe074a03ec0091646177c7aa80091646177c24e84970a4e0ab434387ff01261fc2038c013001a01c429d812f0ff206c409787f90f221dec00680710a7a064c0d6853b00660a2c009822908023be48168117092e108406183e703321b4476e913d012201f42dc4199801225da097c193001a004c038819908023c5c29e81a90a7600cc14582290a4e19dc78f92890e4e04b40978211094e1284388802d092e1e5c3c7877f0ffe40b477c80c3227a25dc36d42118012004a0ccc0090a4e14f429d8b230d0e1ffc3c78497051619dc39380938cca2c82038c1930516004c00685270cee024c2d4821100e21c9c0048b230d0e1ffc39f819880e3084404985a903260a2c2938677075e)) (q (ReplayFast.packedGroup 6 0xbe0178177007d0016622839b1f96459c222841b0e1a11f402b8c5320fa45ac002402f807e311c0008bcb174e010c5de80d9005e01e45cb8157189d010e0a98c4e807f2f7401f807b172e00045e58003188200a46258c4f086e459c62284a90a0a314201fc00117960374020852d0a561b0c3838bef188e01540c9402980522fba017c0bd000631040008bcb008200bc22284491f963112017c52d0a5602a2014cc4707c6000c6208001179601542528c4522ce106c38684451f95000e00180218176313a002cc2300e6301a001c029000a14ac29383dd0762313c20f8b970006055c5ee400380062ef45f780c70042308c0008bcb1b463c14189825480432fbc2958527000a0f741d8841f172e000c5de8c4f006a031c09480011796010402a815717ba008437885250552063c38287090dee1b5412981e105b60cb2010c0410df21b4412981e12089000e002852b0a4e000c62983e10762003c0104003800600a6623800f8a2e3152001c5270a560014001800f07610086623800f883e2e5c0ae8c4e8007015c1ee83d5188e31145f78127009a305c0018ba704ba010a001c127009a305c1fd80011796003c0e081fd1846000c608400f8a5a14a40698b97001e304423681ce801f159c19740058ee61db43ad87230dce1bd400283d300ae0f7c1ee83e11896311c629800f177a008406780d3174e31bc5cb400f8dee003a010c001179614b42948127038207f46118a991821003e0008bcb228a03dc16d82a906223dec611400597de1db437b80011796003c6258021177a049c00280c5018e038c0178c17188e30445ee80f90766308a002c021177a00d43ad800f189600045e5804100aa01640f08005182e07c40f58c23180e0b14755400580022f2c02080550eb600d402c81e1001e312c0108bbd024e1ce410e8c47000a2e9c46183fb18a60b8401f4005801e312c0108bbd024e1dc4370876d0eee00d40148c45000a03442ab8b96805314ac2948052804300d43ad800f18961db437b877700022f2c02080550a5a14ac29480d90d82008402c804900522e9c60b8079172e03440288c2301f2016c62383ed188a014e22483c680a300045e581e700d2304412c8c3c80432fbc3ad86f50ee61c640008bcb00a2031405f80c7182e2e5c62380f901ee308c1548c4f00e610cc0108c06809300045e5804100aa01640148c170092097c61e404980022f2c8a282ed007f096c608402983e207cc0d6400f801e00a2017c0bf029e2e5a007c76d006a00045e580410a5a14ac627815317ba0374360807b02ba2e5a002c75b0ee600045e5804100aa14a429383ed109e078402c80bd01922e9c60b8207122e016c0ff8c531822308c0298c0680030004620800f18960014014c495177900160028944801f2fbc0008c41006a001402a812311e62f740078c5102fa2e9c01f80b900fe0422007c123000a23cc5ee8bef0002310402a800f188a10b422281b901662e9a007c0550a5614a41ea8c4f0a22311c0c98447228e1c12000c00f182e00040b880b48003003c60b800118a205fc05a400197ba0004623800f000a2fbc014817b174e025c01740298052305a000cbef000a0004017c945177900062cf8c45008a003c60b80c50002312c091800500aa00c408388f30212009c5ee917900f62e5a000c3f100920004018802f177a2e5c08f80d3003500060008c5307ce003c60b81f317de031406a8c450736015483d8ba7007e45d2000cbef001e305c0028b8f014e00046088087188a035624f8c5102fe00a2043c39b08b610bc043400183ca0002053c00f182e2fbc062800500aa2e3c02b83d9188a0e6c22d842f010e30440a5871b01bd021e0ef85670342115c1914049801e305c5f7804918a60824021404983c20f9c0008c1103f6010e1c58c228003031402a8001174e05ec014c38918790006021852d0a52073c38d871f0d8e1bac00080a6801f003c0248c23000a25145de808718960a9c4a181e103fe2f740148c06810f313c25a80ba8093081406a400f97de311c063800500aa14b42958945177a00c40908ba7007e003c06b80e917ba01fc043400f82422e9c01f8005128a2ef40188bef188e012462583e3018e003c6118055212e01545c791a70daa314c0f681e7180e066c608412197de003c611825f03510426296852b020e035c043c6c101bd0126091916c805308dc039400f8dda001602a81091822001409080291882003c0f081e903ca314c60b8049019a03445f78ba704de2e5a007c1b1177a00c40148c41000a04246088043010e312c16d80550a5a14a40e88723001e08040d98c1701aa311c1f181990da503561f880d5029106ce00282f9016b30f41c48bee801f0b6c2968529021230440e8871d0e2a00a462080050242021c6258527180e06cc11480b507c60f9c6238c53009a082460b800f045a2e5a05ac2db0a5a14a40848c1103a21c7438a8527180e06cc00282f703620b5c392876f0e462ef401880291882048402180550da602d40e28c530b2209e425e8c16836300140848c1105b614b4294852701c23a8c76782a9180e078c83b4029800a04246088029177a03840de81e31d9e301a014c087092a312a002c087189600145de8029092a3102014cc23021230440f382db0a5a14a40e8871d0e2a00145de8073180e08fc0438c4b0e4a) (ReplayFast.packedGroup 6 0x39344428acc81930df475e819d15822c6415140c5945602f432580c5147e2824331860904260da445e8a210f9a3b0a062c31d018a126c84482130aea2b0458c860316d9031618e864b06d22f3c54285d310ba0b9c39b80c502360f9c2ba81ab22ea42244a440bd868e02f46618359068e02f466185dd04ee17ec32580c91766268c40785750af602d41078242819302f432185eb0bba09dc114836506d2032406585150935032e325857b06761f4c3e787bf0f2a393426f8f2f09ce12cc4358a0081930d1c24480bd8bba192c05e82970192160c00a83310fa5032606480bd0bba09dc2fd864b0cea0d1c33d80cb019a2ecc4d1880f1016204c39787ab1cca1b346ef847100e622341078ee3058202341fe810f11a103361b48f4d155d032e20e80cb06ca030c039849b002a1f4c3e787bf1c9a093c2028f2f0782072c27384131db22af2065c41d0bba09dc32580731345032673d80bd8bba09dc2fd864b068e2b2c51580cb017a09dc2fd864b00ae0c3c0c640bd817a0322065c3471596031c064858307021eb450140c9940a012c19b40c78bba09dc2fd864b017b0c746a9807323ad02e632585fb0b06106455887751eba139c3e9840e816b177416140a986e64642053c3470a7d026e00488a4812f27145e189c680cf10040338687025620043ff877f0f1e10943c6849881170dac18c8bd6810f0a2c3ee407786b611cc95a85f5014201dc0b682e2807f00fc68b8d19093e3452040c9471b8a0e246cf407f8aea42245bd4079914a004c4e540738aea182c1214047841619ec03989b3008e26f2039c20b0cf6083c55a8ac3008f17c4023400d801a2dda034cabf16010196548806500d213ec54b406580d2002c5498073152a01a454b8fd7151e165c2bd8e87114a01941ad800080cb2a4c4f9832900c901ce5498069152e1af428190dd151e165c4f983290af60192034c07900122294034807314b2107453485f108b901a60348079952a01e43fc908a80d33d340348a6880e701cc40587fb13e6422c54a835909c60ca42428a9280e727cc03f8a9500e60d943e388a50d1601e43fc407f8bf621f44408009152622944c88079063a192c13b875d0f9e1f9c337866d0c360e4c1f1858f0796105203cc5fb1c9a01cc1b48a590c2e2a0c32a812e80e717ec57e40698012229420e8f4314b1016e095874e80b3081444840578b06255a02ac1d71e39014e5b0801316e5014604d8b0a809b003458740498a4608642904047881204b2022c363000100460508010808719e45d040418cae32d201fc0ff053500c619987e0805f176414a40298eea0aaa013c67921c500860238226803b1a04075401b96f2004c5b340118bea011c5c88fd4801f276c4d4908917590016086802080070fec02d4001800237fc0018d1d094a37dc0078d1106f6459a000c0031a3a003c683810b18b200046a480050022063c38287070dee1bc48a280f705120c4c8848dcd0e7645ac15881ef1c0d00466a48005000634740078d07021600c40209175003600446fd401b9a9200140018d1d001e341c08583d707ca37dc703818f0e0a1bdc00d9144801f003c10c8e02801f003c70280031a3a12a46fb81270ad1006e16d80031a3a45ac747801c801f2e94001c02f1bfe1fdc6a48005005e37fc091800f003637dc02280431bf6147c1eb8003128a250c08380291a0e349c013818f0e1a00c40dc87050e16106c8ba8ccd0eee1de495d81e108fe37d41cb841f078e32cc2bf890907f6381a001cdf707ae01146a480050246003c25f916d07f637d47038035072e00fc8ba81190226373468382fb01c20dfc6cc800309c20574767855d196615543b3841f125500fe0fa81e9007d010e01787c51bfd00fe6e682fb1b31001606380051bf500be00d84b50c3900a60918d490226128c683400f80363814007816f199a11346fd861d00231444701400f8022111400d8e050052059c2888d1102c613847e5800f1bee113c6664029803638146fd8521088e1fdc6fb400598b6031405f80b91b6232cc6668005001d004600d861d1d46047c00d8e050fee37dc223844f1bf633340bd801105e20c94251401b803637dc3fb802e8037010c6e6802f02e6349c01f8d071a92044c09180291b46063c7b987050e121b9c163850b1c0e37ec1fd820308be006c1c58ccd019a36c2021c02f02e6349c01f8d071a92044c0188029031e1c1438586e70a1645ac6fd8e0708be0b7c04581f3199a366412d8db0807f03840bf89451be20b6c2a988f71d460d3c6cc82a9058a37d48b58d731c0e14f4134402f9a9200a46ff811b02e6349c0c787050dce05f40ba8ccc805302e40be8ccc8043037402080c70a89003e01080b307d637dc0078007010209246b981eb019621fc4b680291be9008682e8217001e001c0658c5b049a0d7443f8df50042381c0f983eb12da37dc014cdff1a92031408d81608043003c00383f9040624246a4838b1b9a04a40928d10801f417411480810196316c477823b048a35cc1ae823904b6381c43f83eb1b3237d46fb8191235e41cc84c4005885210d412b40038ce22512000c021001e000c620802918960fcc0008031007e2ef2000cc4717de031c0148c4b000631040008bcb00aa00bc6288043177a063c383870b0e2a1de425480048087000c6208029069e312a01fc127097d)))) (q (q (q (ReplayFast.packedGroup 6 0x2745168b4f1232245413f4061802a437404d8369008e02743258ec3101a202c3ca8e6500c2002404b8a29145a25fc2c18380812f192c26f86a5012d027602380151f1a0da40048089067e2d448f389c68137011c02b809380c2024c5018ac9159a287c00489a081272b3c030c0151f19015e00a90dc808f00548c4403d8af6024a00ac00b013a01842228057067e026c2ee8277008e00f42fd835f0112479452f8ed9101e1cbc3c387ab1bbe00548f1823d0aea01cc87990890b7a0c1456785b7034a13b411786e904561152054c2770bf6203c40987ab0d9a377c1758014813b0d6401e4061807a0d6402b80471586015c02388b71166026c19f873d08de2ad45678061093602741b58a5f0e2604ac088409d8ca6177413b85fb1df61d944d1880f102615ac2bf87ab0d9a377c0df838c80c31cf404d803d00ae0cfc109806123ca133204dc047007a002402b8359134d021632b8653132e21cc4ec405987220e3430c804b8c3604641cf862c808f015c01e836906be1adc0444037914a20c4416899106d20ccc2fd804b0416011c2768197006e0d7c3d585010c32265c3a1843080970da42fd906f1eb243441c8838d0f9e100c1cf81190c32186c2c282dc807b002402b833f0bf60d1c6618991007a09dc025805906d2083c03fc38122b2107483790d10f9e0e441c684030282377a02cc059068e015c19f803d1e82330c56c807f0112494c24d8085156a11948d94085868e015c01e8f4119862b6403f8089051a012a03fc34700ae0cfc01e8f4119862b6402c82770bf63d3455a8073186101661a38057067e00f47a08cc30bf60164044830b1e9a0184908880f10161eac7328ddf1ece11c411e84f901663412030ca5f083a29ba02cd1e500ca021452f404b807a015c19f83470096053477f813715120a64320404b80ae0cfc01e827700120d1c661899100962b3c879846f047a2b0c32a84ef0031012e20e804b007100f602b8009007a265c51589a7068e0da4054403d80120d1c66188a50a4e015c19f86752422195c406803d01120c2c2e182cd1736269a01ec057067e4844406865700120d1c661803d1149015e0048059068e018402b807f134a330c4528eff132a026c4c2809d101a362c5a084eb13890276325803d8cea00f204dce9f134901fe02b8059105220941a3806119862294325867b06ce0da413f8995130a0a5c04e86a10baa01fc061875713ae3b0a02cc34700c2330c02b809b00120da45d988a51322192c02c8b95050e3db202cc8a500b202a61be8dee813700241a380611986015c32586750cf622944c88583013602748d986a10b7602d414b80a9172a15044ce8f2f0fa6030c1be84e706ea126c18f899e816b02d474f898a816b0c641b5869881370d1c0308cc300ae229404d805906d63d0405e409b80c23bfc05a406186be002404d836906ce015c0608bb3101a1e546a9897b00c20ed2060cd531309026e02b809b06b2024204dc09b06b2002405ac0570c9625f418e832109be1bcc56f87ef0fce0d9427387c11c9a030424d82130169030625980b59db2267a04dc3590d2e1a4c02b80bd016a4844406836b063a1a648d1809a817b00244c540b5801225f2048c009134901862ba857b2112260a02cd0ab057a1a6202bc05706b23d0402bc09100b2015c0308a5d06d640ac4068795076d029e1b58319115e22ac5048f6b04d6162c39f87450ec21fcc311838f062a09d40604061968213ac56640578e5602f41b28fe5019617ec0488059068e015c4f58a1f00ca17ac66185bd101e018202bc0cb0bba09dc2fd809100b20d1c04e80570b861a84030880f0f5602d430c858300c9015e05e805901220d9413b85fb0452192c33a80a7018a1fbc40780651e5e0184293858300ae44142dd8697002a0c3c92d82d101921f4a065c0bd06ca177404880590c9619d410585b3014e1fbc4078f2f018a019450f8583220a00543e9834900c227ac34b854101930a1c35840c5814e203c04880590bd60adc030ced90d2a29540308114814f02f41b285dd04ee17ec048805904520d1c3d58619067615d42c180650bd63af4053849b018a0c2c0fb40c58c12488c84e40bd84ee024402c8347176642ac40980650d9a17ac1c6831d056e0c2c4f5409180b20d1c1b38369041e02442fd8277176642ac4078065016a330a048c3691a8e083c1b3833300b2192c1a380bd1d86203c4058e650d4a27dc1858f4d0baa0afc04885ed14f611bc54340bd95960d9c02c833306d20d1c2d6860314f613e423782bb09d60d3481584c9101604ac73282230d4a25144fb835f02cd01660628297145602f4114834706fa032406584f901660c2c1af854d1a0a016492240cb8cf6030c24d8ac116323d1440787c10fbe12240ec40c9818a19ec06180bd0192032c59d80911e9a2c42065c3690e2604ac09c87c306962d5a064c369018a02f41148efb101639943e1812b01920df41a384e70e26061c5e6810503761342064c3691df6202c73287c302560df4062921906d23bec05e864b101a0a5c06485e30af20d7c3ab40c989860d1c73483c509122cca062ca2b017a03141be80c914120da477d880d1016130c73287c30256486451083c509de39a2064c0c5145602f4114831d0d6603241b4874a81932b5c06585750191032e18e85ff0c96137c5b687e71682) (ReplayFast.packedGroup 6 0x48e0048b8080630024018412180122eda08fc00914b5046e0048950823300242a34117801248aa08ac0091efd044e0048f3482230024779410f80123bda086c0091209042e004886282130024433409580120252082c00912a503e6004897681ef002449240ed80122482075c00912e503a600488e281c7002454e40e18012298206fc009151503760048ac481b3002451240d78012279206ac009163d034e0048aec81a3002450640cf801222fa066c0091175032e0048b628193002456840c780122d62062c009149103060048a7e817b002455440b980122a9205ac009171902ce0048af0816300245c240ab80122a82053c0091685028e0048b4a813b0024591409b80122e2a04bc00913d1024e0048ae881230024596408f80122d9a045c00916bd02160048b7c810700244fd40818012294203ec009146101e60048a4280eb002458d407380122c0a038c00914e101be0048a1a80cb002455b406380122c52030c00911bd015e00489b480a700244e44051801226fa027c0091351013600489da808f00244f0404580122d4a01ec009166d00de01c828b006e193c022804d007a011a026c5a90b66234a023c6730b6a0d0c2d28e78808b0a2c339880d10161f743fd9196807b227c01b864f00720a2c02286870ffe1e549369265006e00e4145864f007a04ac02288d30b5614a48e68ed909ce136c0bc8d35099e134453c8635031500f601b864f00720a2c339803d113e00dc327803905161a1c46987ff0ff216cc3ca8e77067a49b405b87bb24c90116339803d8b4a1f7423b4037807200f4565803709e63f5c3c48a9b0a52196446985d9067d00de14586730f122a2434487ff0ff204d478b8a9b0aa200dc53e403d807a1e2453b8aa6807b1e2455390f30a6a29bc8068a7c8073022401e889f007100f6004803d141a1eec26b8009141a43cc29a89ff201a280201ec00901122edc70087bb09ae00f487989ec807b00240448bb71c02403429a89ee8073283c1b389fc806f2b2c8724035806e263401a889f1336265434a8535131d00de01a889f1db2266a01ac80b0ff600244cc908b132900a60048044804f251c0408387071636a2011c1171381007e09184b8802f002400b80950001005e2fd8017003e008c03291e5202628ec1ac8a0480470024114801f242a0d8a00fc35f0046005c00f8bb316e9008e00b836906a22b6a00fc8130d9a202c732880f0f561cbc00b835f06a225041608ada802f1a0c114801706c604dc058903300c9005e1a883a10bba17ec32a910d0f7613bc5648535157900563268026802719d47268feb0e4d0036326803c8013134c00980151dae138c004800d00ae148c28f851309f201ac0418093003d004e27180090026003402b8047002a148c28f80170d5a13e4035806f0072072475588db02b641740518cf1203e444401180ed05b223ec00385cf211a23fc4a6817f07b6244436391750dce33040558d4e802f005400684e30a46005c221815502b6005400684e30a3e148c0048057008e01bc7558029121a00d42e7901f067e06042e588ad06ae44b201ac06f00d60a12014c06f00d605fc0144017802a003427185230012015c009806b00de3aac00b8029850a173a00bc5230a3e01bc03584e7096a3fdc3258365205620343ca8e530cde19ac142800707163a241be89f68027018402b80470982002403c84e3001a0054291806b00de014c1428508801b3d0c0048057002a011c03084e3002e18a400684830982004c029833f0c9600d45048ad701220c7485980a70d660db2009c06100ae005402384e3002e18a4006848308e21a0c4c88013006e01343258029114a2af413b84ed003100a632586770b0643ac3e987d100523bb43eb8a00809b02244d38ad924a6479424d846514bd00de0238991002a3b5c24185f10836018402b84e308e20da42c388a51ffa02244de828b080600dc31390d104e2082c04240139322130433b801300f2013c0388ad5167209dc1078465080617f430d8939241900d61b48d53117a288451b89850806178c107906c801b30b401a800d1c4500d6238804d005a264401a402d867e2acc6a98a16801b13041d7800d00a60cfc03e8a36801b229413b80071e7a11ac8de92451bce183c71f81f90a0215b4032806300e60c7420e800c802f138c238805700c2011c00a86831f1e1a6c34e85d50be630b40168ea302a201d40ad8e23002e00d46ab83af192232dc68f8d2f0262023c7828e5d16e2013a01ac04d00a2026c04b4017806a1a6c2f984c100a60cfc04583af002d022e85c807d9aa62b5a03ac0151f2100b600a84e30d3a0d6402380610982015c27180150d3617cc7c78683005a004c0298079001a01f413b831d000e3cf46f3402d808e018402b80151f1e138c34d85f3185a2f4c03a850b096a00b419f83a70572005e4d888d91566005c50b402d808e018402b8471002a3e3c271869b0be601d428584b50116026c016841d0261026e1b480511ffa02248f389b28117005434d85f30baa3e3c02b8061008e022c15c809793fe267405c8ab4811717ec56c8a050262022c063806480eb011c00a8f8f185a138c686406d80ea01b42464093824e0ee2030c0151f1a01847a18ad3008e2d5400a800921ba272c51981af110e2d8413b84aa80c33d0c00a8f8d00ae01842fd80470126)) (q (ReplayFast.packedGroup 6 0xe441c6804b134501b601a806786ce035a023c13909ea43cc0c2905d09b605a201cc38306ca00e403385fb008d019e1be827701e500e6199838300ce00e41be89ce8073019c1b28b2b041e1d7c00580070002096412f868b079a1fe4149828f1cee0ba41a081a507220e3401c896702be36740e68cde80cf17ec1b2804781321f2c020c37d006900e640286cd0ff239dc19e838d050e104201bc041022e3c0c01c831d0a0200dc52f4041811214d408b9265127e4024344402f89da1e82016c4e100ed007e44f801f008e010401686870ff2393401784db0a6a04e46df8ed915820da42308efd167500be02386870ff2393401780470f763b64594402f808e1a1c3fc8e77005e0d143dd8655159a1f542ff821316ad00be02387bb138a06543898acd025635ba016c041113e007c01684f909fa011c2f285a30b523fec34483450ff22acc1b48f58805b011c2f28041005a138426d806c805b011c2f28041113e007c03390f3199636fc7fd802f087a00b2033c0470bca0104036809500cd01b60238aff13ea2bda033c0470bce168c2d48041113e007c0338e1106e601b43f286891d4a2c62036c001138a2b341ad8a2d1aa60cfa033c04706d2019c4fa89c5036e2b32033c9bb1cd62b02020c047113e019c03680410b4e179458e90f3020201d434484e71e5101b627084db0115010644f806700820d94005806d16c213d487980c50c3a25b428f406d913e019c5a2804709824334273807480cf002c023801f0a6a13e4080861d096a01b428f84710906019c58e406d8002056438940418016227c00f804100da1384045406d913e2d1400f804700160104080840300da01d42738e510c6643343d489e30b523e2c34281b700ba2bac44b8a4a80eb227c005810100ea38f2036c085008d010626d84f5027243cc28e851f07ee01b40a3401f808219fc26d84f50a6a04e48798ccb003e18bc31a83650126002c30e82150a3d024e02386890ff2393402386551db23cac7e98a7b051e2d02020c04101262c1c3dd80468127011c0208093154627d40ca8a7a812704dc0238e7325420a1c4538bd48083011c5b08a870ec62b340208e6b138901060238763159a01040ca8b288117011c5b08085963a3d1c03acbcd09d22d12023c085008e04e40454047808e029c2758074808f029c02380758656026a023c085025602ac0498369014a022c1a587c3008e029c19f902b10163bb4264840120b601d2055c1370109029e042812b014e02bc04d84ef01562e4c04540ab8156050c04240af9e0602ae05380850256024c052808b09d2100c26486cb102232e444f809a814b04e4042c0a50156021417a809a810b0294055837d243202bc32a80a70c0613bc357880d0986021409340af814a0da405741279cd20cfa042c0a501560f041e28e450109031627a812c814b049c0528f03013502960a0808b09d6049c32e8137032a0ddc7ee8e73014e031414386370c06108c201831106d6203c40687870e922d7417981cb01fe060c052845507820f14941808482832f14093c2db024d04b609c818881b7020403e848700dd02be05590330125022693281170f76171a033c5e500cd00869508020805702d40058789154e0df4015810109b613d40a4402b816a1a243fc8f170aa200ac3a38b48805702d40a09091005501ee26d90f31ef9008690a832924ca00844f3835500020d1c6e440218452002c0008351004100ae39e8b48804305141bb80b5023a25bc4b5833301121a2c09b92150ffe20147398225154e0ca4932873f0d9a18c41439061025a173c0e38d25072640440d380f101b6256c5bb8357224e02bc130802b00420e5482e919f00f632c208ec00b113e278c2ec8839107a052c09b903325420ddc0ca803513122704188908b0bfa20043ff87ab0e7e1e5409680f113ce0ca4328859509be071c6a1811d0b1e163420a861a8297227c4f1802921161ffc3ca814d139e0a5c1be814a829b278c2ec861d09ea13e408085331381052e4f384b50ac627743269106829341640c641418c1a2c8209ec5db0755010e29380428277114c8ba41358f561cbc13b85b70b5a100c20392331bbe1984772412f8802200c263406580ca2aca094c3cf093501960948ab900ca1eec556853500ca04a455c8aab007700ec76c4129825209b4556412980ca2acc19585d90a662aaa00fc67f1996435c29a81390c5e18d42488187003e21dc0834101811e04bc569812914662d84005908b00021ffc1ad8795139609f41078277151a08c40038297034a04d45ad90890386040416a830f100d04060948a33011e04bc5698b61001600041ad89cb04fa2a3409a8b5b04ee422c400872f041e48cc04681010b7e030a09ac08f025228cc5b0800b00020d6c4e582770abe2d92080c08d022a2c1446d8c9122ce040472285f916b504be09e8129825e272c09483550263002c0004129811e04a410585a90b5e2d8484588010ffe1eac3ca8b65146a0c742d8874316b504a604781291002422c5b0412995a6023c094840d112d04a63d58ad3051604bc4e5808f06ca02dc10b8b61211604a45ad81310ffd04a604785d923be084c0944131822a04d2097c2a9045204bc0058028825f48541548480825b0a2419c41298bfa2cba004c0090275006e004801a801f0024007412780120b22092c009033d) (ReplayFast.packedGroup 6 0xc1ad8ff11e92004c21d800d0a4e0ebc80787dd034a0a1c12582d7029e251404683ff001213e4111400d804a0112004c0250121000e04a8002800f17ec90884cb01bd001626580c88007000400180250c3a13e402484e7000e002406b805300a212dc3d68fbd000a15d4199800e801311c413b85dd0caa0062003c003009211c4000889f0c3a13e400484e7004a03e40758097016a040409280a304ee377c3278d550806001c3e987cf248a1e5436481e10796008409d4003896a0004001800506660da4014800d18c200ac0189211176602e2018c80f066600341b48c5f0bf60004012803100da107409a90d880570da42fd8001018600ac32a8ec3004a00c61b4800101da03dc054805280570da42fd86551d86203c406880b10261cbc3e087ab09863994366802b09aa0b0472e84eb079e004c39e80508057204c366880b1cca203c3d5872f020a0b0402640058bf6000444f8005008200940648e5d09d6132c1e48013101a0f0439e84c31c8a04a406e4005808e48541bb8ebf1e820a1c0028035004a484432b836b1a82014a001c001113e025c01580b3008e000a015c89f00020094080809704ee12d41998029003a1cf402c8031052e02d471086910161008e23a8020802f036408680dd06d20a2c0254003800a3d02000c025113e000c080804f0001000e01d8001804a227c00081010bf61764001908b10021fe43d58e4d242229d490a837d15760da473f8efd0416477c59340038002009444f81010bf617640ca8003016e14ba001c4f906fa00fc7ad85d11e3a11c4019803712c100063dd8003113e005c2ec873d00261a3c3fc8e770ffe1d2427c8195025e04ac90c822306ca03fc4a28001007200ac01186210c4a409c531402b913e00ac507403986b600e2000c001068e059a015c89f0f1227f2011c5d90d1e1fe43ff867305520d4c88487dd14c6193c01540178e7a004c389812b025d000e44f87bb0046289c84587ff0ce6002c0008005023a0d5400180bb1c7612dc5a44003958e0a2c59e8003167e153c5a4400386fa085c9289089002e0774056800302060c0a011c89f0f76422c3fc8e770bb24a840058ac700020d6c08e80231ece001c540829700b6139c30e84b513a203c4035813e80b71fe478b88011e8e04d4728403f86fa13e401f871280af1cf402ace5d0025011e8f88046809f17642994047807240e201fcf5b220604cc02a803383aa040c132402188060f0a00ec89f023e227c0098021113e0df4012808f002604ac099801d014613e47ad80550016040c2318240803b100400e84e905223b6c264402186fa009404792190146007427482911f321e1200ec3c1078a39140584013803a004c44f809c803b0074032889f002605ac009802102620074032889f00260d441aa8a1d136e11ec00f4021803a019444f801306ca40e43e389b7003e3d040058004803b227c0098025160a2c841b38a7306fa1a2440087f90f823c5c2a88afb09f2007c10984b3162d004e00f801d242a004c010801d0bb200940ca836b14ce3bbc53240218042139c00e84eb1e4a007400987cb242a299a010c8150025007603280130d46007427380210caa13ac2988dbb003d0076019802500ca004c351801d15e614c46f68df8803b00741be80650026016c90c40338f76004a00ec6a3004a00ca009c655007e01c4012807309d6013c1be80d5003e3cbc009880d00de130c3ca829704f600741da401381aa011c032828b007e01c41be804f042e009403984eb0caa19d42fd8f2f0026105c40687cf00c6021c2d291de809f015c0128073008e01941b484eb01d2018406a902b0152007a023c03f242a01c201fc01f0d460b6c0918e6b00ae4794950806e806f09c4705403382463c243dd8068804b13d4010c179043e009426d848f004214d433f8139199613440c381850c5e18fc31a837d04c60a940d183d100663b3c01f80fd01ca00da01fd1f50596011a01bc0fb006e00fa019c13909b605940b3824700f5008626d80950a3e1f1428e401d8aea24ec08c4017842e39148448567015a1d3484e400d807200a2002c22900524854027822900523c0c002836b09760082002c22904ee001c2cc8327006e00a402781371ce603bc6b68287028a3c0c199800506de27f405e87590962041c37d91451a35001601b80050172020c913800d002d00162fd8033045200a409b8e730c7e18dc318803704ee001c2cc83271a4a1a2c8858ed3100a0f940f786cd0726001400e8d1a809f08a413b80070b320c9c0148377006e373a006c2290002479413b8007005217742fd81371ce618c431b80ef006e02e432591d7001a15d4071926f1f9d0106059804f019a033c07085fb022202a48804039808200e41c1836506ee0df403385490f96297a033c9ab14c60e7418c8aee80830ddc01c838300820d941be80e1222620343ca849301a501061bb80b28073010413b8041041e177401c838306ca019c07c80eb06fa02f47b38451176a1d4c73b877f0e5e1eac3ae8233071a02fc18b81ed00ea02748ba84790c3616b409e4075a1e61cf4080805981d603e400480a3041e177433c84031dc61d7c3e8805880cf010401c836500ce01d42fd820f0bba01fa03ac5fb041e1b3c1be80de80cf17ec10785dd09ea136c09c84d107fa41b2020c0410072019a025c5fb20d2))) (q (q (ReplayFast.packedGroup 4 0x3e20184ed0fea121c40580131dda446c95b4009804a000c00483450002003c0648d530195003e286800100ae0024001834509b20372005d05b00a900260048003000239ac0708d53017100262fd9157000f001c44f8009000639ac000811e800f227c01281150012000c7358217000e09c4000800b01c2032406892110cae0a24406880b0fb63fe43a4849b16ba18240e5906b04ce430c0c080dd012a13b464a400b800e0004004850d024100260128003042e09c41be9251113239ac000800900160da4007400b80120e141c4889f004a0454001821704e20df49288e6b000e000400580b3003a02040588c010c020a2c00c4009913e009408a8003042e09c41be92511cd6001c0008009001602cc00e80810162317c0e3860105160c3c00cc1a51ede1cec393864d016900260128003042e09c41be9251113239ac003800100121434007c0c901ba185424d400980fa036430a8078800f00040018271008e0d6c0078009101a006401280068033000c10b827106fa2264000804706b6003c004880d0bf6009432a810f0d4d003e7a4801c8013000c13880090f2a0004012829700be0d6c10b8f4906fa004c01392511cba0c3c00680c71f5e032a004c00306b6011c13880011e920074023800102221954762880b1dda203c3bf86750eea) (ReplayFast.packedGroup 3 0x2d400380b103ba391433182a51e31001e294857b002900160018e6b001217ec0038003113e000400281090216034401283690caa01f476284eb1cba203c406881301b61e1c3e087ab09861b34050905b09c2005c201802f004604ac08d8ea307220e3402588cf08a603d4089828f01ce079c7cb8f0500f2077464e4005800e000c000800506d2009400586551d8a2034007801300ba4adc0068133008600b406f400f8caa176c4d185751276003472180ca80170da4005800f004a17ec0878f0d090e2034009805d256e00f40998043005a0302002c5fb004a032400284eb1cba202c0098eed256e416c095929101b9)) (q (ReplayFast.packedGroup 1 0xc0008005000e011c1ad801d240a17d405092b509c204cc0b68011013d001e44f8005000200940018081003617bc73580b3003a028482d84e1023e) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28270 : (runProg 6 (evenMask 217) (s28270,get4 s28270 0) p28270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s28270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z5329,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R Z6345 u64 64) u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),(R (R Z7764 u30 30) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4347,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1209 87),Z5463,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2056 u48 48),(R Z6670 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z514 u15 15),(R Z4544 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,(R Z5684 u124 124),Z1387,Z1387⟩,⟨(R u79 Z2443 79),(R Z7124 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3441⟩,⟨⟨(R u79 Z751 79),Z5082,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1598 79),(R Z5866 u124 124),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2674,Z7554,Z2674,Z2674⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4166,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5369 u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1945 u46 46),(R Z6491 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2920 57),(R Z7813 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z274 78),Z4391,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1276 121),(R Z5504 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2195 43),Z6798,(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3209⟩,⟨⟨(R u68 Z580 68),Z4641,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1413 32),(R Z5706 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R Z2505 u80 80) 112),(R Z7328 u46 46),(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,Z3503⟩,⟨⟨(R u65 Z849 65),Z5107,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z6042 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7635,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4254,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R Z5409 u124 124),Z1115,Z1115⟩,⟨Z1975,(R Z6537 u30 30),Z1975,Z1975⟩,⟨(R u121 Z2945 121),(R Z7852 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4417,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R Z5538 u120 120),Z1326,Z1326⟩,⟨Z2295,(R (R Z6945 u64 64) u80 80),Z2295,Z2295⟩,Z3317⟩,⟨⟨(R u78 Z634 78),Z4687,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1471 u30 30),(R (R Z5747 u120 120) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2582 u58 58),(R (R Z7440 u46 46) u80 80),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3568⟩,⟨⟨Z908,Z5147,Z908,Z908⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4304 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1165 87),Z5429,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2014,(R Z6600 u64 64),Z2014,Z2014⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R Z5578 u124 124),Z1346,Z1346⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7035 u64 64),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3375⟩,⟨⟨(R u78 Z698 78),(R Z4718 u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1546 78),(R Z5834 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2635,(R Z7512 u30 30),Z2635,Z2635⟩,Z3616⟩,⟨⟨Z970,(R Z5188 u120 120),Z970,Z970⟩,⟨(R u4 Z1834 4),Z6262,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z7726 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z5336 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R Z6362 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7787 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4359 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R Z5485 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2067 112),(R Z6685 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z546,Z4550,Z546,Z546⟩,⟨Z1391,(R Z5694 u120 120),Z1391,Z1391⟩,⟨(R u112 Z2483 112),(R Z7151 u64 64),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3471⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z5087,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u32 Z1614 32),(R (R Z5870 u120 120) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2680,(R Z7561 u46 46),Z2680,Z2680⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4175 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨Z1954,Z6501,Z1954,Z1954⟩,⟨(R u121 Z2930 121),(R Z7828 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4404,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,Z5508,Z1288,Z1288⟩,⟨(R u43 Z2207 43),(R Z6814 u46 46),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z592 68),Z4645,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5728 u120 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨Z873,Z5113,Z873,Z873⟩,⟨(R u42 Z1720 42),Z6070,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2725 53),(R Z7643 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R Z5413 u120 120),Z1121,Z1121⟩,⟨Z1984,(R Z6546 u30 30),Z1984,Z1984⟩,Z2999⟩,⟨⟨(R u4 Z353 4),Z4470,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,Z5560,Z1330,Z1330⟩,⟨(R Z2321 u41 41),(R Z6981 u64 64),(R Z2321 u41 41),(R Z2321 u41 41)⟩,Z3331⟩,⟨⟨(R u79 Z640 79),(R Z4695 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1497,(R Z5751 u124 124),Z1497,Z1497⟩,⟨Z2601,(R (R (R Z7452 u30 30) u64 64) u80 80),Z2601,Z2601⟩,Z3575⟩,⟨⟨Z916,Z5170,Z916,Z916⟩,⟨Z1803,(R Z6174 u80 80),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R (R Z7693 u30 30) u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4309,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1178 87),Z5448,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2026,(R Z6614 u46 46),Z2026,Z2026⟩,Z3072⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1350,(R Z5582 u120 120),Z1350,Z1350⟩,⟨(R u43 Z2412 43),(R Z7071 u80 80),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3384⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4724 u124 124),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u32 Z1557 32),(R Z5854 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2659,(R Z7518 u46 46),Z2659,Z2659⟩,Z3621⟩,⟨⟨(R u4 Z980 4),Z5192,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z6298 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z7731 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),Z5355,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R Z6409 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2865,(R (R Z7793 u46 46) u64 64),Z2865,Z2865⟩⟩,⟨⟨(R Z249 u14 14),Z4366,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1250 57),(R Z5495 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R (R Z6697 u46 46) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3196⟩,⟨⟨(R u4 Z555 4),Z4630,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R Z5698 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2491 112),(R Z7223 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3481⟩,⟨⟨(R u1 Z814 1),Z5096,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5923,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2689,(R Z7584 u46 46),Z2689,Z2689⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4179 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1098 u30 30),Z5395,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,Z6515,Z1963,Z1963⟩,⟨(R u121 Z2934 121),(R Z7833 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4408 u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5527,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u43 (R Z2213 u41 41) 43),(R Z6838 u64 64),(R u43 (R Z2213 u41 41) 43),(R u43 (R Z2213 u41 41) 43)⟩,Z3247⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4674,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5738,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨Z885,(R Z5134 u120 120),Z885,Z885⟩,⟨Z1735,Z6094,Z1735,Z1735⟩,⟨(R u53 Z2731 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4284,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5417,Z1126,Z1126⟩,⟨Z1998,(R Z6557 u30 30),Z1998,Z1998⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z372 68),Z4491,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,Z5564,Z1336,Z1336⟩,⟨Z2345,Z7009,Z2345,Z2345⟩,Z3351⟩,⟨⟨(R u78 Z684 78),Z4702,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),(R Z5825 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2608,(R (R Z7478 u64 64) u80 80),Z2608,Z2608⟩,Z3593⟩,⟨⟨Z941,(R Z5180 u124 124),Z941,Z941⟩,⟨(R Z1817 u107 107),Z6214,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2751 117),(R Z7708 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4314,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨Z2030,Z6634,Z2030,Z2030⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z440,Z4524,Z440,Z440⟩,⟨Z1363,Z5586,Z1363,Z1363⟩,⟨(R u112 Z2429 112),Z7087,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3413⟩,⟨⟨(R u79 Z743 79),(R Z4728 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u87 Z1590 87),(R Z5858 u120 120),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2663,(R (R Z7527 u30 30) u46 46),Z2663,Z2663⟩,Z3635⟩,⟨⟨(R u4 Z987 4),Z5319,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z6310 u30 30) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5360 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z6454 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z7805,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4379,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1268 121),(R Z5499 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),Z6734,(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,Z3200⟩,⟨⟨(R u4 Z563 4),(R Z4635 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1401 32),(R (R Z5702 u120 120) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2501 112),Z7245,(R u112 Z2501 112),(R u112 Z2501 112)⟩,Z3495⟩,⟨⟨Z833,Z5100,Z833,Z833⟩,⟨(R Z1680 u41 41),(R Z5990 u30 30),(R Z1680 u41 41),(R Z1680 u41 41)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z7596 u30 30) u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4185,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R Z5405 u124 124),Z1103,Z1103⟩,⟨Z1971,(R Z6530 u64 64),Z1971,Z1971⟩,⟨(R u121 Z2939 121),(R Z7843 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4412 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1317,Z5531,Z1317,Z1317⟩,⟨(R u43 Z2252 43),(R Z6900 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3261⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4682 u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1461,Z5742,Z1461,Z1461⟩,⟨Z2572,(R Z7428 u80 80),Z2572,Z2572⟩,Z3560⟩,⟨⟨Z897,Z5142,Z897,Z897⟩,⟨Z1761,(R Z6110 u80 80),Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R Z7677 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4298 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1160 87),Z5425,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2007,(R (R Z6567 u30 30) u64 64),Z2007,Z2007⟩,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u1 Z389 1),(R Z4499 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R Z5574 u124 124),Z1340,Z1340⟩,⟨(R u112 Z2377 112),(R Z7021 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3357⟩,⟨⟨(R u78 Z688 78),Z4708,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),Z5830,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2613,(R (R Z7488 u64 64) u80 80),Z2613,Z2613⟩,Z3609⟩,⟨⟨(R u87 Z956 87),(R Z5184 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1827 4),Z6238,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z7719 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4328,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨Z2042,Z6654,Z2042,Z2042⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z472 78),Z4536,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,Z5661,Z1373,Z1373⟩,⟨(R u112 (R u79 Z2436 79) 112),(R Z7117 u64 64),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3424⟩,⟨⟨(R u79 Z747 79),Z4732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u87 Z1594 87),Z5862,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2668,(R Z7545 u64 64),Z2668,Z2668⟩,Z3645⟩,⟨⟨(R u68 Z1002 68),(R Z5324 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z6326 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),(R (R Z7755 u30 30) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z5332,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R (R Z6346 u64 64) u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4350,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1211 87),Z5482,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u112 Z2058 112),(R Z6674 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3158⟩,⟨⟨(R u79 Z525 79),Z4546,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨(R u79 Z2447 79),(R Z7127 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3446⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5083,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5867 u124 124),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2677,(R Z7556 u64 64),Z2677,Z2677⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4170,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5370 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1947,(R Z6493 u30 30),Z1947,Z1947⟩,⟨(R u57 Z2922 57),(R (R Z7814 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z277,Z4392,Z277,Z277⟩,⟨(R u121 Z1277 121),(R Z5505 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2196 43),Z6801,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3211⟩,⟨⟨(R u68 Z581 68),Z4642,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,Z5707,Z1418,Z1418⟩,⟨(R u112 (R Z2506 u80 80) 112),(R Z7342 u64 64),(R u112 (R Z2506 u80 80) 112),(R u112 (R Z2506 u80 80) 112)⟩,Z3505⟩,⟨⟨Z859,Z5109,Z859,Z859⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z7639 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4256,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z5410,Z1116,Z1116⟩,⟨Z1976,(R Z6538 u30 30),Z1976,Z1976⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z347 4),Z4418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,(R Z5539 u124 124),Z1327,Z1327⟩,⟨(R (R Z2316 u41 41) u46 46),(R Z6958 u64 64),(R (R Z2316 u41 41) u46 46),(R (R Z2316 u41 41) u46 46)⟩,Z3319⟩,⟨⟨(R u78 Z635 78),Z4690,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1472 u30 30),(R Z5748 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2585 u58 58),(R (R Z7443 u64 64) u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3569⟩,⟨⟨Z911,Z5166,Z911,Z911⟩,⟨(R u43 Z1770 43),Z6150,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u117 Z2741 117),(R Z7686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4305,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1172 87),Z5430,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2021,Z6602,Z2021,Z2021⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z418 65),Z4507,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z5579,Z1347,Z1347⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7036 u64 64),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3376⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4719 u120 120),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1548 u96 96),(R Z5835 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2639,Z7514,Z2639,Z2639⟩,Z3617⟩,⟨⟨(R u4 Z973 4),(R Z5189 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z6278 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7727 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5337 u124 124),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z7789,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,(R Z4360 u124 124),Z225,Z225⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2071 112),(R Z6686 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1392,(R Z5695 u124 124),Z1392,Z1392⟩,⟨(R u112 Z2485 112),(R Z7167 u46 46),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3472⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z5088,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u32 Z1623 32),(R Z5871 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2681,(R (R Z7563 u46 46) u64 64),Z2681,Z2681⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4176 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,Z5392,Z1082,Z1082⟩,⟨Z1957,Z6502,Z1957,Z1957⟩,⟨(R u121 Z2931 121),(R (R Z7829 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4405 u120 120),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1290,Z5521,Z1290,Z1290⟩,⟨(R u43 Z2208 43),(R Z6828 u64 64),(R u43 Z2208 43),(R u43 Z2208 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5729 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3528⟩,⟨⟨Z875,Z5114,Z875,Z875⟩,⟨(R u42 Z1723 42),Z6074,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2726 53),(R Z7644 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4270,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,(R Z5414 u120 120),Z1123,Z1123⟩,⟨Z1985,(R Z6549 u30 30),Z1985,Z1985⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z361 68),Z4472,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,Z5561,Z1331,Z1331⟩,⟨Z2328,(R Z6991 u64 64),Z2328,Z2328⟩,Z3337⟩,⟨⟨(R u79 Z641 79),(R Z4696 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1498,Z5752,Z1498,Z1498⟩,⟨Z2602,(R (R Z7457 u46 46) u80 80),Z2602,Z2602⟩,Z3581⟩,⟨⟨Z917,Z5171,Z917,Z917⟩,⟨(R Z1813 u107 107),(R Z6193 u30 30),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2747 117),(R Z7695 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4310,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1179 87),Z5449,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2027,Z6618,Z2027,Z2027⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4511,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R Z5583 u120 120),Z1352,Z1352⟩,⟨(R u43 Z2413 43),(R Z7077 u80 80),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3385⟩,⟨⟨(R u78 Z703 78),(R Z4725 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1560 32),Z5855,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2660,Z7520,Z2660,Z2660⟩,Z3629⟩,⟨⟨(R u4 Z982 4),Z5313,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z6302 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),(R Z7732 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1043 53),Z5357,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),Z6418,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2866,Z7797,Z2866,Z2866⟩⟩,⟨⟨(R Z250 u14 14),Z4368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5496 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6698 u46 46) u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3197⟩,⟨⟨(R u4 Z557 4),Z4632,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1396,(R Z5699 u124 124),Z1396,Z1396⟩,⟨(R u112 Z2492 112),(R Z7237 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3488⟩,⟨⟨(R u1 Z817 1),Z5097,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5970 u80 80),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2690,Z7586,Z2690,Z2690⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4180 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1100 u30 30),Z5396,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1965,(R Z6517 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2936 121),(R (R Z7839 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4409 u124 124),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5528 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u43 (R Z2215 u41 41) 43),(R (R Z6847 u30 30) u64 64),(R u43 (R Z2215 u41 41) 43),(R u43 (R Z2215 u41 41) 43)⟩,Z3258⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4676,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1447,(R Z5739 u120 120),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7410 u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3550⟩,⟨⟨Z887,(R Z5135 u124 124),Z887,Z887⟩,⟨Z1744,(R Z6098 u64 64),Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R Z7659 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4290,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z5419,Z1127,Z1127⟩,⟨Z2001,(R Z6561 u30 30),Z2001,Z2001⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z373 68),Z4494,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1337,Z5565,Z1337,Z1337⟩,⟨Z2346,Z7010,Z2346,Z2346⟩,Z3352⟩,⟨⟨(R u78 Z685 78),Z4703,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1533,Z5826,Z1533,Z1533⟩,⟨Z2609,(R (R Z7479 u46 46) u80 80),Z2609,Z2609⟩,Z3594⟩,⟨⟨(R Z942 u23 23),Z5181,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1818,Z6222,Z1818,Z1818⟩,⟨(R u117 Z2752 117),(R Z7711 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4315,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1193 32),Z5453,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2033,(R Z6638 u46 46),Z2033,Z2033⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u42 Z450 42),Z4530,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1364,Z5655,Z1364,Z1364⟩,⟨(R u112 Z2430 112),Z7089,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3418⟩,⟨⟨(R u79 Z744 79),Z4729,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1591 79),(R Z5859 u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2665,(R (R Z7530 u30 30) u64 64),Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u4 Z989 4),Z5321,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z6314 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),(R (R Z7744 u30 30) u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),Z5361,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6462,Z1924,Z1924⟩,⟨(R Z2883 u64 64),(R Z7808 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4380,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1270 121),(R Z5500 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u42 (R Z2160 u41 41) 42) u58 58),Z6737,(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R u42 (R Z2160 u41 41) 42) u58 58)⟩,Z3205⟩,⟨⟨(R u4 Z564 4),(R Z4636 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),(R Z5703 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7247 u64 64),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3498⟩,⟨⟨(R u65 Z840 65),Z5101,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),(R Z7622 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4186,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,Z5406,Z1105,Z1105⟩,⟨Z1972,(R Z6531 u64 64),Z1972,Z1972⟩,⟨(R u121 Z2942 121),(R (R Z7845 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4413,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1319,Z5534,Z1319,Z1319⟩,⟨(R u42 Z2256 42),(R Z6916 u64 64),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3263⟩,⟨⟨(R u78 Z631 78),(R Z4683 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1464,(R Z5743 u120 120),Z1464,Z1464⟩,⟨Z2573,(R (R Z7433 u64 64) u80 80),Z2573,Z2573⟩,Z3563⟩,⟨⟨Z899,(R Z5144 u120 120),Z899,Z899⟩,⟨(R Z1762 u106 106),Z6114,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7678 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4300 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1161 87),Z5426,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2009,(R (R Z6568 u30 30) u64 64),Z2009,Z2009⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z392 1),(R Z4502 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5575,Z1341,Z1341⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7026 u64 64),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3359⟩,⟨⟨(R u78 Z695 78),(R Z4714 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),Z5831,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2622,(R Z7500 u64 64),Z2622,Z2622⟩,Z3613⟩,⟨⟨Z958,Z5185,Z958,Z958⟩,⟨(R u4 Z1828 4),Z6250,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z7722 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4340,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R Z5460 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2046,(R Z6657 u46 46),Z2046,Z2046⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z478 78),(R Z4538 u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z7118 u30 30),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3425⟩,⟨⟨(R u79 Z748 79),Z5073,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1595 79),(R (R Z5863 u120 120) u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2671,(R Z7551 u64 64),Z2671,Z2671⟩,Z3671⟩,⟨⟨(R u68 Z1004 68),Z5325,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z6330 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),Z5334,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),Z6350,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),(R (R Z7767 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4354 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5483,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u112 Z2061 112),Z6678,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z531 79),Z4547,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1389,Z5686,Z1389,Z1389⟩,⟨(R u112 Z2481 112),(R (R Z7133 u30 30) u46 46),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3469⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5084 u120 120),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u32 Z1611 32),Z5868,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2678,(R Z7557 u46 46),Z2678,Z2678⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4173 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z5371,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),(R Z6494 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2927 57),(R Z7819 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,Z4398,Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5506 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2198 43),(R Z6802 u46 46),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3230⟩,⟨⟨(R u68 Z586 68),Z4643,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,Z5726,Z1422,Z1422⟩,⟨Z2507,(R Z7352 u64 64),Z2507,Z2507⟩,Z3506⟩,⟨⟨Z864,(R Z5111 u120 120),Z864,Z864⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z7641,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4258,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z5411,Z1118,Z1118⟩,⟨Z1977,(R Z6541 u30 30),Z1977,Z1977⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z351 4),Z4419,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,Z5540,Z1328,Z1328⟩,⟨(R (R Z2318 u41 41) u46 46),(R Z6970 u64 64),(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,Z3321⟩,⟨⟨(R u79 Z637 79),Z4692,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,(R Z5749 u120 120),Z1495,Z1495⟩,⟨Z2598,(R (R Z7444 u30 30) u80 80),Z2598,Z2598⟩,Z3570⟩,⟨⟨Z913,(R Z5168 u120 120),Z913,Z913⟩,⟨(R u43 Z1782 43),(R Z6154 u46 46),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u117 Z2742 117),(R Z7688 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4306,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1176 87),Z5443,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2024,Z6606,Z2024,Z2024⟩,Z3060⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1348,Z5580,Z1348,Z1348⟩,⟨(R u78 Z2394 78),(R Z7038 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3380⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4720 u120 120),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1553,(R Z5836 u124 124),Z1553,Z1553⟩,⟨Z2645,Z7516,Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u4 Z976 4),(R Z5190 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z6286,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R Z7728 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),Z5338,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1905 117),Z6394,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7790 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z228,Z4362,Z228,Z228⟩,⟨(R u57 Z1244 57),Z5487,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R Z6690 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R u4 Z551 4),Z4626,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨(R u112 Z2486 112),(R (R Z7169 u46 46) u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3475⟩,⟨⟨(R u79 Z757 79),Z5091,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5872 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2683,Z7567,Z2683,Z2683⟩,Z3692⟩⟩,⟨⟨⟨Z35,(R Z4177 u124 124),Z35,Z35⟩,⟨Z1088,(R Z5393 u120 120),Z1088,Z1088⟩,⟨Z1961,Z6513,Z1961,Z1961⟩,⟨(R u121 Z2932 121),(R Z7831 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4406 u120 120),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1296,Z5524,Z1296,Z1296⟩,⟨(R u43 (R Z2210 u41 41) 43),Z6831,(R u43 (R Z2210 u41 41) 43),(R u43 (R Z2210 u41 41) 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z618,Z4647,Z618,Z618⟩,⟨(R Z1444 u124 124),Z5730,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3530⟩,⟨⟨Z879,Z5127,Z879,Z879⟩,⟨(R u42 Z1726 42),Z6078,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2728 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4272,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R Z5415 u124 124),Z1124,Z1124⟩,⟨Z1986,(R Z6550 u30 30),Z1986,Z1986⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z366 68),Z4482,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5562 u120 120),Z1334,Z1334⟩,⟨Z2342,(R (R Z7000 u30 30) u64 64),Z2342,Z2342⟩,Z3339⟩,⟨⟨Z644,(R Z4698 u124 124),Z644,Z644⟩,⟨Z1499,Z5823,Z1499,Z1499⟩,⟨Z2606,(R (R Z7460 u64 64) u80 80),Z2606,Z2606⟩,Z3589⟩,⟨⟨(R Z938 u23 23),Z5178,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1814,Z6202,Z1814,Z1814⟩,⟨(R u117 Z2748 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4311,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1180 87),(R Z5450 u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2028,Z6622,Z2028,Z2028⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4512,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5584 u124 124),Z1358,Z1358⟩,⟨Z2415,(R (R Z7081 u64 64) u80 80),Z2415,Z2415⟩,Z3386⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4726 u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1566,Z5856,Z1566,Z1566⟩,⟨Z2661,(R Z7521 u64 64),Z2661,Z2661⟩,Z3632⟩,⟨⟨(R u4 Z984 4),Z5315,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6306 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),(R Z7736 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u23 23),Z5358,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u117 Z1913 117),Z6442,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,Z7800,Z2878,Z2878⟩⟩,⟨⟨Z251,Z4374,Z251,Z251⟩,⟨Z1256,Z5497,Z1256,Z1256⟩,⟨(R u42 Z2151 42),(R Z6705 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3198⟩,⟨⟨(R u4 Z560 4),(R Z4633 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,Z5700,Z1398,Z1398⟩,⟨(R u112 Z2494 112),Z7241,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3489⟩,⟨⟨(R u1 Z825 1),(R Z5098 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z5985,Z1659,Z1659⟩,⟨Z2696,(R Z7588 u30 30),Z2696,Z2696⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4182,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1101 u30 30),Z5403,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1966,(R Z6519 u46 46),Z1966,Z1966⟩,⟨(R u121 Z2937 121),(R Z7841 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,(R Z4410 u124 124),Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5529 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,(R Z6874 u46 46),Z2242,Z2242⟩,Z3259⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4678 u120 120),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1458,(R Z5740 u124 124),Z1458,Z1458⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7419 u46 46) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3553⟩,⟨⟨Z888,Z5136,Z888,Z888⟩,⟨Z1750,(R Z6100 u64 64),Z1750,Z1750⟩,⟨(R u53 Z2734 53),(R Z7666 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4294,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,Z5420,Z1128,Z1128⟩,⟨Z2003,(R (R Z6565 u30 30) u64 64),Z2003,Z2003⟩,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u68 Z379 68),Z4496,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z5572,Z1338,Z1338⟩,⟨Z2347,Z7013,Z2347,Z2347⟩,Z3353⟩,⟨⟨(R u78 Z686 78),Z4704,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),Z5827,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2610,(R (R Z7482 u64 64) u80 80),Z2610,Z2610⟩,Z3595⟩,⟨⟨(R u87 Z948 87),Z5182,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),Z6226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z7713,Z2753,Z2753⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4316,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),Z5456,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2036,Z6642,Z2036,Z2036⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u42 Z456 42),Z4532,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1366,Z5658,Z1366,Z1366⟩,⟨(R u112 (R u79 Z2431 79) 112),(R Z7091 u46 46),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3420⟩,⟨⟨(R u79 Z745 79),Z4730,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1592,(R Z5860 u124 124),Z1592,Z1592⟩,⟨Z2666,(R Z7542 u46 46),Z2666,Z2666⟩,Z3641⟩,⟨⟨(R u4 Z990 4),Z5322,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z6318 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),Z5362,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,(R Z6489 u64 64),Z1928,Z1928⟩,⟨(R Z2884 u64 64),Z7810,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4389,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1271 121),Z5501,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z6751,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,Z3207⟩,⟨⟨(R u4 Z566 4),(R Z4638 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),(R Z5704 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2503 u80 80) 112),(R (R Z7256 u30 30) u64 64),(R u112 (R Z2503 u80 80) 112),(R u112 (R Z2503 u80 80) 112)⟩,Z3500⟩,⟨⟨(R u65 Z843 65),Z5103,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z6014 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u124 124),(R (R Z7629 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4187,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5407,Z1113,Z1113⟩,⟨Z1973,(R Z6533 u30 30),Z1973,Z1973⟩,⟨(R u121 Z2943 121),(R (R Z7850 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4414,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,Z5536,Z1322,Z1322⟩,⟨(R u42 Z2258 42),(R Z6934 u80 80),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u78 Z632 78),(R Z4684 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1469 u30 30),(R Z5744 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,(R (R Z7434 u30 30) u80 80),Z2576,Z2576⟩,Z3564⟩,⟨⟨Z901,(R Z5145 u124 124),Z901,Z901⟩,⟨(R Z1763 u106 106),(R Z6129 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7681 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4302 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1162 87),(R Z5427 u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2010,Z6570,Z2010,Z2010⟩,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u1 Z398 1),(R Z4503 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1343,Z5576,Z1343,Z1343⟩,⟨(R u78 Z2384 78),(R Z7030 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3372⟩,⟨⟨(R u78 Z696 78),(R Z4716 u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1544,(R (R Z5832 u120 120) u124 124),Z1544,Z1544⟩,⟨Z2623,Z7501,Z2623,Z2623⟩,Z3614⟩,⟨⟨(R u87 Z961 87),Z5186,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1831 4),(R Z6253 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z7723 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4345,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1202 32),(R Z5461 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2052 u48 48),(R Z6658 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z490 u106 106),(R Z4540 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1381,Z5681,Z1381,Z1381⟩,⟨Z2441,Z7122,Z2441,Z2441⟩,Z3427⟩,⟨⟨(R u79 Z749 79),Z5074,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5864 u120 120),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2672,Z7552,Z2672,Z2672⟩,Z3674⟩,⟨⟨(R u68 Z1006 68),Z5326,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z6334 u46 46) u80 80),Z1871,Z1871⟩,⟨(R u53 Z2809 53),(R (R Z7759 u30 30) u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z5335,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R Z6361 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2844 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4358 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5484 u120 120),Z1235,Z1235⟩,⟨(R u112 Z2065 112),Z6682,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z543 u107 107),Z4548,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨(R u112 Z2482 112),(R (R Z7136 u30 30) u64 64),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3470⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5085 u124 124),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u32 Z1612 32),(R (R Z5869 u120 120) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2679,Z7558,Z2679,Z2679⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4174 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5372,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),Z6497,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z7822 u64 64),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4402,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1280 121),(R Z5507 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2206 43),Z6803,(R u43 Z2206 43),(R u43 Z2206 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z587 68),Z4644,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1441 u96 96),Z5727,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7361 u30 30) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3517⟩,⟨⟨Z869,(R Z5112 u124 124),Z869,Z869⟩,⟨(R u42 Z1717 42),(R Z6061 u30 30),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u53 Z2724 53),(R Z7642 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4260,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R (R Z5412 u120 120) u124 124),Z1119,Z1119⟩,⟨Z1982,(R Z6545 u30 30),Z1982,Z1982⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z352 4),Z4420,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,Z5541,Z1329,Z1329⟩,⟨(R (R Z2320 u41 41) u46 46),Z6976,(R (R Z2320 u41 41) u46 46),(R (R Z2320 u41 41) u46 46)⟩,Z3323⟩,⟨⟨(R u79 Z638 79),(R Z4694 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,(R Z5750 u124 124),Z1496,Z1496⟩,⟨Z2600,(R (R (R Z7449 u30 30) u46 46) u80 80),Z2600,Z2600⟩,Z3574⟩,⟨⟨Z914,(R Z5169 u124 124),Z914,Z914⟩,⟨Z1788,(R Z6166 u64 64),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z7689 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4307,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1177 87),Z5446,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2025,Z6610,Z2025,Z2025⟩,Z3061⟩,⟨⟨(R u65 Z422 65),Z4509,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R (R Z5581 u120 120) u124 124),Z1349,Z1349⟩,⟨Z2401,Z7042,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4722 u124 124),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u32 Z1554 32),Z5837,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2649,Z7517,Z2649,Z2649⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R Z5191 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z6294 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R (R Z7729 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z5339,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R Z6398 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7791 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z244,Z4364,Z244,Z244⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6694 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u4 Z554 4),Z4628,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨(R u112 Z2488 112),(R Z7191 u80 80),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3477⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5094,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5914 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2684,Z7576,Z2684,Z2684⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4178 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5394 u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1962,Z6514,Z1962,Z1962⟩,⟨(R u121 Z2933 121),(R Z7832 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4407 u120 120),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1302,Z5526,Z1302,Z1302⟩,⟨(R u43 (R Z2212 u41 41) 43),(R Z6835 u46 46),(R u43 (R Z2212 u41 41) 43),(R u43 (R Z2212 u41 41) 43)⟩,Z3237⟩,⟨⟨Z619,Z4648,Z619,Z619⟩,⟨(R (R Z1445 u96 96) u124 124),Z5731,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7394 u46 46) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨Z882,Z5130,Z882,Z882⟩,⟨(R u42 Z1729 42),(R Z6086 u46 46),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2729 53),(R Z7650 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4282,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,(R Z5416 u124 124),Z1125,Z1125⟩,⟨Z1995,(R (R Z6553 u30 30) u46 46),Z1995,Z1995⟩,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u68 Z367 68),Z4490,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R Z5563 u124 124),Z1335,Z1335⟩,⟨Z2344,(R Z7008 u64 64),Z2344,Z2344⟩,Z3341⟩,⟨⟨(R u78 Z683 78),(R Z4700 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1531,(R Z5824 u120 120),Z1531,Z1531⟩,⟨Z2607,(R (R Z7473 u64 64) u80 80),Z2607,Z2607⟩,Z3591⟩,⟨⟨(R Z940 u23 23),(R Z5179 u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1815 u107 107),Z6206,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2749 117),(R Z7704 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4312,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1181 87),(R Z5451 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2029,(R Z6626 u64 64),Z2029,Z2029⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z436,Z4522,Z436,Z436⟩,⟨Z1359,(R Z5585 u124 124),Z1359,Z1359⟩,⟨(R u43 Z2418 43),Z7084,(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3388⟩,⟨⟨(R u79 Z742 79),(R Z4727 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5857 u120 120) u124 124),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2662,(R Z7522 u30 30),Z2662,Z2662⟩,Z3633⟩,⟨⟨(R u4 Z986 4),Z5316,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R Z6309 u30 30) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),(R (R Z7737 u30 30) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4128,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5359 u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1914 117),(R Z6453 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),Z7801,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4378,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1265 121),Z5498,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R Z6710 u64 64),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,Z3199⟩,⟨⟨(R u4 Z561 4),(R Z4634 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1400 32),Z5701,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2497 112),Z7243,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3491⟩,⟨⟨(R u1 Z828 1),(R Z5099 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1663 1),(R Z5989 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7593 u30 30) u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4184,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5404 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,(R Z6529 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2938 121),(R Z7842 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4411 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1316,Z5530,Z1316,Z1316⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z6880 u46 46) u64 64),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,Z3260⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4680 u120 120),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1459,Z5741,Z1459,Z1459⟩,⟨Z2560,(R (R Z7424 u30 30) u80 80),Z2560,Z2560⟩,Z3559⟩,⟨⟨Z895,Z5137,Z895,Z895⟩,⟨(R Z1760 u106 106),Z6106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7672 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4296,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1158 87),Z5423,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2004,(R (R Z6566 u30 30) u64 64),Z2004,Z2004⟩,(R u57 Z3012 57)⟩,⟨⟨Z387,(R Z4498 u120 120),Z387,Z387⟩,⟨Z1339,(R Z5573 u120 120),Z1339,Z1339⟩,⟨(R u112 Z2376 112),(R Z7015 u64 64),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3355⟩,⟨⟨(R u78 Z687 78),Z4706,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1535,(R Z5828 u120 120),Z1535,Z1535⟩,⟨Z2611,(R (R (R Z7485 u46 46) u64 64) u80 80),Z2611,Z2611⟩,Z3596⟩,⟨⟨(R u87 Z954 87),(R Z5183 u120 120),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1825 4),(R Z6234 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z7715,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4322,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),Z5458,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2040,Z6646,Z2040,Z2040⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z461 u14 14),Z4534,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,(R Z5659 u120 120),Z1370,Z1370⟩,⟨(R u112 Z2435 112),Z7092,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3422⟩,⟨⟨(R u79 Z746 79),Z4731,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5861 u124 124),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2667,Z7543,Z2667,Z2667⟩,Z3642⟩,⟨⟨(R u68 Z999 68),(R Z5323 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z6322 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,(R (R Z7753 u30 30) u64 64),Z2806,Z2806⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5365,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1937,(R Z6490 u64 64),Z1937,Z1937⟩,⟨(R Z2885 u64 64),(R Z7812 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z270,Z4390,Z270,Z270⟩,⟨(R u121 Z1274 121),(R (R Z5503 u120 120) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2194 43),Z6795,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3208⟩,⟨⟨(R u68 Z574 68),(R Z4640 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),(R Z5705 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R Z2504 u80 80) 112),(R (R Z7289 u46 46) u64 64),(R u112 (R Z2504 u80 80) 112),(R u112 (R Z2504 u80 80) 112)⟩,Z3501⟩,⟨⟨(R u65 Z845 65),Z5104,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6026 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7633 u30 30),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4188,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R Z5408 u120 120),Z1114,Z1114⟩,⟨Z1974,(R Z6534 u30 30),Z1974,Z1974⟩,⟨(R u121 Z2944 121),(R (R Z7851 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4415,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z5537,Z1325,Z1325⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6940 u80 80),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u78 Z633 78),Z4686,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1470 u30 30),Z5746,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2581 u58 58),(R Z7439 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3566⟩,⟨⟨Z905,Z5146,Z905,Z905⟩,⟨(R Z1764 u106 106),(R Z6130 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2739 117),(R Z7683 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4303 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1163 87),(R Z5428 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2013,(R Z6597 u64 64),Z2013,Z2013⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z404 1),Z4505,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1344,(R Z5577 u120 120),Z1344,Z1344⟩,⟨(R u112 Z2388 112),(R (R Z7033 u46 46) u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3373⟩,⟨⟨(R u78 Z697 78),(R Z4717 u120 120),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1545 78),(R Z5833 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2634,Z7510,Z2634,Z2634⟩,Z3615⟩,⟨⟨Z967,(R (R Z5187 u120 120) u124 124),Z967,Z967⟩,⟨(R u4 Z1833 4),(R Z6254 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z7724,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4346,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1205 u23 23),Z5462,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2055 u48 48),Z6666,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z493,(R Z4542 u124 124),Z493,Z493⟩,⟨Z1384,(R Z5683 u120 120),Z1384,Z1384⟩,⟨(R u79 Z2442 79),Z7123,(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3428⟩,⟨⟨(R u79 Z750 79),Z5080,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u87 Z1597 87),(R Z5865 u120 120),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2673,(R Z7553 u46 46),Z2673,Z2673⟩,Z3675⟩,⟨⟨(R u68 Z1008 68),Z5328,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z6342 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28270 ok28270)
