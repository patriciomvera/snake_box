import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30962 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 94567060127788) (lf 120959567183932) (lf 548899)) (node (lf 3825541157) (lf 112155823800374) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 1022435872064864268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 990888684574605326) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624270987) (lf 131950321729620) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 102262635085882) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 1022424878290599968) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 7969822183543728963604) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190675) (lf 837764092583657516) (lf 99516071190675) (lf 99516071190675)) (node (lf 11584825526706189451290) (lf 8855473095452583051340) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890896033) (lf 124809335324742) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440943) (lf 990910675344359446) (lf 3440943) (lf 3440943))) (node (node (lf 1279055281267048460) (lf 98964100005940) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 47834057990211) (lf 139646433427540) (lf 47834057990211) (lf 47834057990211)) (node (lf 909421) (lf 990900779068473356) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 7969849211738563002400) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7158066364012550996100) (lf 102263641554998) (lf 1044956073117417542) (lf 7158066364012550996100)) (node (lf 368683) (lf 123151745450038) (lf 368683) (lf 368683)) (node (lf 62127843434569) (lf 1022435872199081998) (lf 62127843434569) (lf 62127843434569)) (node (lf 13651122103079349665842) (lf 990900779202691086) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 918828891648401540) (lf 1144034161046044762) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 9371909862027747311674) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 1044959919126413348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 925793) (lf 1044956069761974292) (lf 925793) (lf 925793))) (node (node (lf 1253401) (lf 7896125292435443646508) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1080981565829988430) (lf 4094074925) (lf 4094074925)) (node (lf 130307766132901) (lf 7674485122781442850828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277113) (lf 7010510430214329516058) (lf 3277113) (lf 3277113))) (node (node (lf 1288063580033433614) (lf 963869282075787316) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 5436416071) (lf 1080981566367072342) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 5682272792713718054926) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 7010591500505180471332) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1368199) (lf 918836583665713157) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 119854821228598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229187940496) (lf 120956211978260) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 6789095454835348815892) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 125353252028516) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319140) (lf 9371981919621785370682) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 1022435874480783408) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 7010483406417541988374) (lf 3178773) (lf 3178773))) (node (node (lf 12416393365) (lf 94566053740588) (lf 12416393365) (lf 12416393365)) (node (lf 12819308721) (lf 126451891093582) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288167) (lf 5903651734897633214476) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 120956614311962) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 8855401024664405458996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 8855464099248444571744) (lf 14564335817) (lf 14564335817)) (node (lf 893005) (lf 693632411967373326) (lf 893005) (lf 893005)) (node (lf 3482023) (lf 7969849215037097885734) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 112159112495180) (lf 1253521) (lf 1253521)) (node (lf 4228259879) (lf 139646433427510) (lf 4228259879) (lf 4228259879)) (node (lf 46734814781461) (lf 1044959918186889238) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 738671706776043540) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 1144046255673950320) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 112158239785036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17047486678) (lf 118753900298300) (lf 17047486678) (lf 17047486678)) (node (lf 3440927) (lf 8560081966206000955414) (lf 3440927) (lf 3440927))) (node (node (lf 119859250946194) (lf 8486529189186280128556) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 119854821228628) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7969741114352389636108) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244369) (lf 747685503100567584) (lf 3244369) (lf 3244369))) (node (node (lf 8412526040113757855876) (lf 1035926878395613236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 1144040757646000230) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 7969714093854136991758) (lf 1040495) (lf 1040495)) (node (lf 3416479) (lf 855785088431390776) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 94567060668460) (lf 120960775290940) (lf 1335429)) (node (lf 7046897705) (lf 1035940071326974006) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 1022399588314824718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 855761998687207438) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1155085) (lf 1008923973335646294) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1008908577555513402) (lf 16174686377) (lf 16174686377)) (node (lf 16577650887) (lf 124809335013408) (lf 16577650887) (lf 16577650887)) (node (lf 892989) (lf 882786895388966932) (lf 892989) (lf 892989))) (node (node (lf 98966046916740) (lf 981879282806997036) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078634) (lf 9372026965513663807564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 6789122479731647971354) (lf 3211569) (lf 3211569))) (node (node (lf 4228128795) (lf 7896044232040197341236) (lf 4228128795) (lf 4228128795)) (node (lf 98531217785703672605851654) (lf 981902374564741206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 1044956069225103372) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 990899680899006496) (lf 3359067) (lf 3359067)))) (node (node (node (lf 565253) (lf 119855827861558) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 8053751862) (lf 11611234467) (lf 11611234467)) (node (lf 101553310987325458780586000) (lf 1022401787740766228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 1044956069359321102) (lf 2007251) (lf 2007251))) (node (node (lf 647183) (lf 1080987064797626464) (lf 647183) (lf 647183)) (node (lf 33538930286613) (lf 8855419042361449857082) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687640) (lf 1022421580158320678) (lf 123159866687640) (lf 123159866687640)) (node (lf 3416479) (lf 6789095455934860443670) (lf 3416479) (lf 3416479))) (node (node (lf 5972893719) (lf 9371864818334892130348) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 1035947767908483150) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229124) (lf 5682263784414951669772) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7010555466210603302938) (lf 3440955) (lf 3440955))) (node (node (lf 794657) (lf 98964100202548) (lf 794657) (lf 794657)) (node (lf 5973286981) (lf 1008926171352268890) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 6789077437138304417806) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 120957285400612) (lf 3424615) (lf 3424615)))) (node (node (node (lf 335897) (lf 981886982408585274) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 1080987063388209206) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609772716176) (lf 1022405086409916438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958565) (lf 8559982885914686996500) (lf 958565) (lf 958565))) (node (node (lf 9731956877) (lf 1144039658134208519) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296204436) (lf 112155823816780) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709890977997) (lf 1022421581366280248) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326229) (lf 7969714098252183502870) (lf 3326229) (lf 3326229))) (node (node (lf 14564139161) (lf 8412679162496524402732) (lf 14564139161) (lf 14564139161)) (node (lf 104465954111648) (lf 139646433427534) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805189808295) (lf 7969687071156861091852) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 990896381961420826) (lf 3391821) (lf 3391821))) (node (node (lf 88253503491431971867082756) (lf 8855419039062914973748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1035951067651424352) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 7674539167076483022862) (lf 16175177933) (lf 16175177933)) (node (lf 3473779) (lf 855780690384879664) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646745) (lf 131950321729614) (lf 1646745) (lf 1646745)) (node (lf 11142112670088564097038) (lf 8043699252721969889338) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12544308434414017740820) (lf 1022424877887946778) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 139646903238776) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 8412679180088710447180) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 16846127164) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 855766396733718550) (lf 3178789) (lf 3178789))) (node (node (lf 2214813709) (lf 9371981911925203976236) (lf 2214813709) (lf 2214813709)) (node (lf 97926090784102505085681668) (lf 1080987063388209236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404901) (lf 990888684440387596) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375445) (lf 7674638256163890004000) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120682653817520134) (lf 1144013269855305780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531337228) (lf 1022399588180606988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 7010501416418004992014) (lf 17114718439) (lf 17114718439)) (node (lf 3539325) (lf 1044936275599523896) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 837768495663366196) (lf 990900782423916606) (lf 1335431)) (node (lf 15637749927) (lf 117653516173366) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 1022408384407977998) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 120955809005582) (lf 958563) (lf 958563))) (node (node (lf 81000834017446539126980612) (lf 1080981567373705302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 102262635135034) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1022413883442593828) (lf 1777753) (lf 1777753)) (node (lf 17114783935) (lf 1044916484390223892) (lf 17114783935) (lf 17114783935))) (node (node (lf 3691175955) (lf 1144008871808253996) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 123151745450062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 5460875833932270125068) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565))) (node (node (lf 1812127759) (lf 837768494790950964) (lf 1812127759) (lf 1812127759)) (node (lf 127008023044291) (lf 1008923972329013334) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 6124985643284297842702) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 8560226086891635212320) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1613957) (lf 126452763508790) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 1026938369496236086) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556937) (lf 1022413882368851988) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 9597698182) (lf 123153356161031) (lf 9597698182) (lf 9597698182)) (node (lf 93091568025198314593337364) (lf 8486511182484352008250) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 1022435873809694758) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707))) (node (node (lf 3825475609) (lf 1026915279751987244) (lf 3825475609) (lf 3825475609)) (node (lf 8523341883) (lf 1035951066443415630) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 828746997858500634) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1008905279020630068) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 9371972930014716657754) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 7305586271203111387150) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3309929) (lf 828753594928267302) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1187975) (lf 1080966174076698682) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 1080989262411497526) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 1022418280549646358) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 6789122476433113088020) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 126452763656294) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 112158239735884) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034196172) (lf 1022435875017654328) (lf 15034196172) (lf 15034196172)) (node (lf 3277079) (lf 990882088041611286) (lf 3277079) (lf 3277079))) (node (node (lf 745499) (lf 8412697176895033917484) (lf 745499) (lf 745499)) (node (lf 104465954111648) (lf 1035945568885194836) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076843046387410583718) (lf 720652910220017676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359055) (lf 7969930273233320935450) (lf 3359055) (lf 3359055))) (node (node (lf 125905692565667) (lf 8855446060660679245876) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214667) (lf 1144037459111116896) (lf 5302214667) (lf 5302214667)) (node (lf 15906480301) (lf 6125039686479826386958) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 972874282441343024) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1812045835) (lf 9060679758) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567661928462) (lf 9371864826031473524794) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12618104419557713788998) (lf 124809334964250) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 990883187419037716) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 6862999537914772619308) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 9371909871923351961676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305049) (lf 120959030550590) (lf 15101305049) (lf 15101305049)) (node (lf 3162407) (lf 972859988790181910) (lf 3162407) (lf 3162407))) (node (node (lf 4093861901) (lf 837768490630168628) (lf 4093861901) (lf 4093861901)) (node (lf 125907840311491) (lf 1080989262411497556) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 855760899175579660) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 7231952427191074488352) (lf 3490133) (lf 3490133))) (node (node (lf 126455112851590) (lf 963872580610506806) (lf 126455112851590) (lf 126455112851590)) (node (lf 121509793849485) (lf 1022408384273760268) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161841) (lf 7010510423617259749390) (lf 7584161841) (lf 7584161841)) (node (lf 3441023) (lf 990910677626060856) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597579) (lf 98964972961844) (lf 990900782826569796) (lf 1597579)) (node (lf 12416589993) (lf 131948912164918) (lf 12416589993) (lf 12416589993)) (node (lf 12322920480632667160590) (lf 124804099702798) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 7969849201842958352398) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 1080983766262743130) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 8412679170193105797178) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 1022424878559035428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040497) (lf 990900779605344276) (lf 1040497) (lf 1040497))) (node (node (lf 83573018345606) (lf 8264979109117012951084) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094124077) (lf 139646433132622) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280612) (lf 6124958620587021942796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 8560009910810986151962) (lf 3424567) (lf 3424567))) (node (node (lf 1288047087359016974) (lf 8855355988668131672116) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1035945575462789254) (lf 9371972927815693402198) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056429) (lf 7674512145478718750734) (lf 2056429) (lf 2056429)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 8926462006) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 1008926169741606966) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579089) (lf 1022424877485293588) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 8855464078357723643962) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558295504352788506) (lf 124806381404208) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 6125039690877872898070) (lf 3260681) (lf 3260681))) (node (node (lf 10805780631) (lf 963864884029325356) (lf 10805780631) (lf 10805780631)) (node (lf 8523341879) (lf 1080989262411497550) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 8559955859918876213260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 855768595756974106) (lf 3227973) (lf 3227973))) (node (node (lf 12013838499) (lf 1144013269855010868) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1080983765390327898) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 5903651735997144842254) (lf 7584194605) (lf 7584194605)) (node (lf 3457387) (lf 882796790993616934) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187973) (lf 102263642062906) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 126451891093558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1022425977131155478) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 7969714097152671875092) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 1144040758250029158) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 1008918473160163404) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114554583) (lf 138001460478012) (lf 17114554583) (lf 17114554583)) (node (lf 3490077) (lf 792716001816215574) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 8486511174787770613804) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 1008926169741606996) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 8560009903114404757516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490127) (lf 1044956070164627482) (lf 3490127) (lf 3490127))) (node (node (lf 6641602578041397330052) (lf 8855464075059188760628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 9372026978707803340900) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7010483402019495477262) (lf 8523735143) (lf 8523735143)) (node (lf 3187075) (lf 7969876242132420296752) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 123151745449989) (lf 11476770955) (lf 11476770955)) (node (lf 3288702993) (lf 1008908577555464250) (lf 3288702993) (lf 3288702993)) (node (lf 14564384979) (lf 1022408385615937568) (lf 14564384979) (lf 14564384979)) (node (lf 8121032761) (lf 7969786154746709934100) (lf 8121032761) (lf 8121032761))) (node (node (lf 5704425491) (lf 8264952087519248678956) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 1008918474770874444) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 124809335308356) (lf 15101272225) (lf 15101272225)) (node (lf 3506477) (lf 990896381692985366) (lf 3506477) (lf 3506477))) (node (node (lf 4093812749) (lf 981883680853508148) (lf 4093812749) (lf 4093812749)) (node (lf 1026930679425286276) (lf 126451891093588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 120955674787852) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473751) (lf 972865486348320800) (lf 3473751) (lf 3473751))) (node (node (lf 3288670247) (lf 1035930175722176566) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 124803965485068) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 990883187016384526) (lf 132507191877809) (lf 132507191877809)) (node (lf 3277185) (lf 120959030247484) (lf 3277185) (lf 3277185)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883591462956) (lf 972891874627551292) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 963882476215304246) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 124809334849548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 828740400788733966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476885643) (lf 8926462036) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 1144016568389845050) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 1022425977802244128) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 990893083023835156) (lf 2056411) (lf 2056411))) (node (node (lf 810731505810817156) (lf 94563234922540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11584834533905444192282) (lf 1035940072535146572) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622460577) (lf 1044959921408114758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 1044956069896192022) (lf 3457327) (lf 3457327))) (node (node (lf 1279055281669701644) (lf 1144013269854765108) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 56630151012419) (lf 8265123247394833252438) (lf 56630151012419) (lf 56630151012419)) (node (lf 893027) (lf 7969930265536739541004) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 990896382364074016) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 9060335670) (lf 990910679236673616) (lf 106501)) (node (lf 3959791659) (lf 125351037141046) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 124809334865934) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 8560181040999756775438) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 1026943869269082208) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 8265123232001670463546) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622509721) (lf 1022413883576811558) (lf 123709622509721) (lf 123709622509721)) (node (lf 1729451534196801632) (lf 5903651740395191353366) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 1677910037) (lf 8265060173910305767468) (lf 1677910037) (lf 1677910037)) (node (lf 499765) (lf 117655797940302) (lf 499765) (lf 499765)) (node (lf 134705812644037) (lf 7969633027961332547596) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309881) (lf 7969741122048971030554) (lf 3309881) (lf 3309881))) (node (node (lf 1318945) (lf 1008905279020580916) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 9372026971011221946454) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 5903633721598635327502) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 7969822192339821985828) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 918836583665713159) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 1144034160575987766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080978823225868432) (lf 124809334915092) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 991349) (lf 693635710502256660) (lf 991349) (lf 991349))) (node (node (lf 3288604689) (lf 125353386246244) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319124) (lf 1080966173204283450) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569883) (lf 124809335144496) (lf 14698569883) (lf 14698569883)) (node (lf 3195157) (lf 7231844335302459260950) (lf 3195157) (lf 3195157))) (node (node (lf 14563877013) (lf 1144008871808499756) (lf 14563877013) (lf 14563877013)) (node (lf 12819308705) (lf 1144040757645852750) (lf 12819308705) (lf 12819308705)) (node (lf 128108608413863) (lf 6493947545257412608012) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 1044919782925107226) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 963869284357554228) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1026943868396666976) (lf 15638077641) (lf 15638077641)) (node (lf 892973) (lf 7010456380421731205134) (lf 892973) (lf 892973)) (node (lf 3359091) (lf 990896382766727206) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1384593) (lf 1144026464464650316) (lf 1384593) (lf 1384593)) (node (lf 3288653839) (lf 918836583800078394) (lf 3288653839) (lf 3288653839)) (node (lf 48933972254741) (lf 1022405086678351898) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 7010501419716539875348) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1144046255204073479) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1144026463994544204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17047437526) (lf 124809065988156) (lf 17047437526) (lf 17047437526)) (node (lf 3473695) (lf 828744798835245078) (lf 3473695) (lf 3473695))) (node (node (lf 119859250946186) (lf 1026915281094344748) (lf 119859250946186) (lf 119859250946186)) (node (lf 55531042021443) (lf 1144034160575987796) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 990883186882166796) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260753) (lf 7010510433512864399392) (lf 3260753) (lf 3260753))) (node (node (lf 1368103) (lf 9371981916323250487348) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 1144046255204139120) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909391) (lf 990879888481452046) (lf 909391) (lf 909391)) (node (lf 3441021) (lf 891813885987225656) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 1144008872278605868) (lf 127558113624124) (lf 1597573)) (node (lf 11342766245) (lf 112158239719478) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 1022401787338113038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367650955440) (lf 882783596854083598) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3020038157) (lf 1026938371845161046) (lf 3020038157) (lf 3020038157)) (node (lf 16174686353) (lf 1026922976333430842) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 138003474546720) (lf 14430036119) (lf 14430036119)) (node (lf 208914994790460) (lf 936830091722719252) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 98966248267908) (lf 1008900880973873196) (lf 98966248267908) (lf 98966248267908)) (node (lf 1126004372998078618) (lf 1144026463994839116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876195) (lf 124809335472216) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 720660606801412122) (lf 3244337) (lf 3244337))) (node (node (lf 2214780943) (lf 8043618184630142189620) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 8412724221582542372950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 5534689832924518449166) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 7969885240535582031904) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155205) (lf 123154228576310) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 139646433132598) (lf 12550774955) (lf 12550774955)) (node (lf 101553901283135817486237712) (lf 1022405086275698708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 5682272796012252938260) (lf 2007219) (lf 2007219))) (node (node (lf 79174434898054) (lf 1080987064931844192) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 981886981401952314) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374549144) (lf 1022424878693253158) (lf 119311374549144) (lf 119311374549144)) (node (lf 3449251) (lf 693636810013884438) (lf 3449251) (lf 3449251))) (node (node (lf 2214797333) (lf 94563637772332) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 1080983764853276750) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 5903624713299868942348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 7674638252865355120666) (lf 3473723) (lf 3473723))) (node (node (lf 15100813465) (lf 1144013269854961716) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 9371954915616207143002) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 675618013457858574) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 990896382632509476) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598041) (lf 1008908580038639674) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 123153356161078) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1022407285433204758) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 6051252713483388846100) (lf 958549) (lf 958549))) (node (node (lf 10805715087) (lf 1144039658738401380) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930803) (lf 963882476215320652) (lf 34638441930803) (lf 34638441930803)) (node (lf 15034196186) (lf 1022424879901212728) (lf 15034196186) (lf 15034196186)) (node (lf 3162391) (lf 990879889018322966) (lf 3162391) (lf 3162391))) (node (node (lf 7969822190145161576596) (lf 8486466138791496826924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12752191664) (lf 981902372551442516) (lf 12752191664) (lf 12752191664)) (node (lf 9076870068535266394310) (lf 990876589812301836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 8560145018799807512602) (lf 3440973) (lf 3440973))) (node (node (lf 88255274378863047984037892) (lf 981883682867068980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 9371981940512506298464) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 7969687072256372719630) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 882802288551755824) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646761) (lf 131950455947342) (lf 1646761) (lf 1646761)) (node (lf 11142328850567661961254) (lf 8265060181606887161914) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12544308436063486509076) (lf 1022425977399590938) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986667575) (lf 747678906030800916) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 139646433427463) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 8486466156383682871372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288929) (lf 127558583386172) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 882787994900594710) (lf 3195173) (lf 3195173))) (node (node (lf 4093911067) (lf 1080958476622889004) (lf 4093911067) (lf 4093911067)) (node (lf 97926681079912863791333380) (lf 123153356161108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 828739301277106188) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391829) (lf 990888685782564896) (lf 3391829) (lf 3391829))) (node (node (lf 92370185240710) (lf 918836583665713206) (lf 92370185240710) (lf 92370185240710)) (node (lf 121510062301387) (lf 1022401787203895308) (lf 121510062301387) (lf 121510062301387)) (node (lf 139654084813030) (lf 7674584203072756809742) (lf 139654084813030) (lf 139654084813030)) (node (lf 3359103) (lf 990896383974686776) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 963869285229969460) (lf 990906279982137406) (lf 1597575)) (node (lf 11879653541) (lf 119852807864374) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551622) (lf 1022413881966198798) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 1044913185855340558) (lf 958547) (lf 958547))) (node (node (lf 112709673787531) (lf 117655797940229) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959857203) (lf 1144016568389894202) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1022418281489170468) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114718399) (lf 7674701299961603538964) (lf 17114718399) (lf 17114718399))) (node (node (lf 5838659603) (lf 837764094328520748) (lf 5838659603) (lf 5838659603)) (node (lf 33539064504365) (lf 125351037141070) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7674566195271317061658) (lf 3473717) (lf 3473717))) (node (node (lf 4228079639) (lf 9371783757939645825076) (lf 4228079639) (lf 4228079639)) (node (lf 963880284776317062) (lf 9371954913417183887446) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13355938164704931299370) (lf 6493920524759159963662) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3539291) (lf 990910676015448096) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 126452897726518) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 1080981565829988406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178579145) (lf 1022418280415428628) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 675621311992741908) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 123154362990688) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8855446063959214129210) (lf 101716973740197) (lf 101716973740197)) (node (lf 190221619183690) (lf 124809335062566) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178761) (lf 7674539171474529533974) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 1080958476085739564) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 1080987063388209230) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7231952423892539605018) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 1035926877187506228) (lf 3422855203) (lf 3422855203)) (node (lf 13490512069) (lf 8855473103149164445786) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 7674521152677973508110) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 7010591501604692099110) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253511) (lf 102262634921989) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 125352379449398) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 124804636573718) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 720657308266528788) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456909) (lf 1144040757645852677) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 1144026463994495052) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101288663) (lf 120958627897400) (lf 15101288663) (lf 15101288663)) (node (lf 3326231) (lf 747680005542428694) (lf 3326231) (lf 3326231))) (node (node (lf 6107389979) (lf 981879284820557868) (lf 6107389979) (lf 6107389979)) (node (lf 12349472928) (lf 1080981565829988436) (lf 12349472928) (lf 12349472928)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 990906277566218266) (lf 3408207) (lf 3408207))) (node (node (lf 125906229436579) (lf 1008905280631341108) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980291) (lf 1035953266674679908) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 6493974567954688507918) (lf 7584211047) (lf 7584211047)) (node (lf 3408249) (lf 120958090706992) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1812062219) (lf 139647037456462) (lf 1812062219) (lf 1812062219)) (node (lf 11142328850567259275278) (lf 102260219166778) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 12618104419557713788950) (lf 138003474497562) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139654554501334) (lf 6789194534027151147028) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14161240211) (lf 810742496161595436) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 8486484170782192386124) (lf 12416622761) (lf 12416622761)) (node (lf 15101305041) (lf 1022425980218163268) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 120956345876502) (lf 3309863) (lf 3309863))) (node (node (lf 2214764557) (lf 98961281433652) (lf 2214764557) (lf 2214764557)) (node (lf 125907840344261) (lf 125352379449428) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 882782497342455820) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359063) (lf 855771894291857440) (lf 3359063) (lf 3359063))) (node (node (lf 126455045701766) (lf 981886979388424246) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301381) (lf 1022413881831981068) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 7231871352502177021966) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473791) (lf 1044956072177893432) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335443) (lf 98965107179572) (lf 990910678431367236) (lf 1335443)) (node (lf 15637815465) (lf 8053702710) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 1022424877082640398) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 990896381156114446) (lf 811091) (lf 811091))) (node (node (lf 918813498284261508) (lf 119854821228549) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170915) (lf 8486466146488078221370) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1022425978070679588) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040481) (lf 7969930269934786052116) (lf 1040481) (lf 1040481))) (node (node (lf 963853893275631750) (lf 8412553061706957799468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 981902372551442510) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076771388835266596) (lf 6493893502061884063756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 738675005310926874) (lf 3473719) (lf 3473719))) (node (node (lf 1288063580436119574) (lf 918833288083767348) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1035945575395639430) (lf 8855473100950141190230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941707) (lf 7969660050658608447502) (lf 1941707) (lf 1941707)) (node (lf 3539297) (lf 792723698397610020) (lf 3539297) (lf 3539297)))) (node (node (node (lf 581639) (lf 9060679734) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1026940568519524406) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 1022425976996937748) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 990874391325884436) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 1026922977675739194) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558295504352788506) (lf 138000520937520) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 6493974572352735019030) (lf 3293449) (lf 3293449))) (node (node (lf 12416393367) (lf 981879282807242796) (lf 12416393367) (lf 12416393367)) (node (lf 1040447) (lf 125352379449422) (lf 1040447) (lf 1040447)) (node (lf 108203214782563297027211302) (lf 675616913946230796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 882790193923850266) (lf 3260741) (lf 3260741))) (node (node (lf 11476983971) (lf 8043744285419708792884) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 9372026973210245202010) (lf 14027399365) (lf 14027399365)) (node (lf 893029) (lf 6125012664882062114830) (lf 893029) (lf 893029)) (node (lf 3506539) (lf 972868784883204134) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1253509) (lf 1144016568860000314) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907596) (lf 1144040757645852726) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981902380672499858) (lf 1022431474689376278) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 990879888884105236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 131950321795184) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 1026932871938080844) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034171606) (lf 124807723647036) (lf 15034171606) (lf 15034171606)) (node (lf 3522845) (lf 7010555464011580047382) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868939) (lf 8855446056262632734764) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624729795) (lf 1026940568519524436) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 738667308729532428) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539279) (lf 6789140497428692369440) (lf 3539279) (lf 3539279))) (node (node (lf 8412490009117514285188) (lf 1026919679140855860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 1144039658134372452) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 7231844330904412749838) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 990906279042613296) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 123154228576340) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 1026922976333381690) (lf 7583703085) (lf 7583703085)) (node (lf 14564384967) (lf 1022413883174158368) (lf 14564384967) (lf 14564384967)) (node (lf 8120901689) (lf 990888684977258516) (lf 8120901689) (lf 8120901689))) (node (node (lf 5704458261) (lf 8855247897879028072492) (lf 5704458261) (lf 5704458261)) (node (lf 11584834534455804051498) (lf 9371954907919625748556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101206689) (lf 1044959921273897028) (lf 15101206689) (lf 15101206689)) (node (lf 3522861) (lf 990900779739562006) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888104259596) (lf 1008905279020384308) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1026932878448541828) (lf 1144040757645852756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 1044912086343712780) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490135) (lf 120957016965152) (lf 3490135) (lf 3490135))) (node (node (lf 3825541159) (lf 1080966172666970166) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 1022424876948422668) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 792711603769704462) (lf 132507057856721) (lf 132507057856721)) (node (lf 3309953) (lf 1044939574134423612) (lf 3309953) (lf 3309953)))))) (node (node (node (node (node (lf 1138821) (lf 1026915281966759980) (lf 120960238354492) (lf 1138821)) (node (lf 3825606697) (lf 981896874993221686) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 1044959917515800588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587504) (lf 7010591488410552565774) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624369291) (lf 9060679764) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 963872580610719802) (lf 16174686381) (lf 16174686381)) (node (lf 14430134471) (lf 1022431475360464928) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 8560117993903508357140) (lf 2056379) (lf 2056379))) (node (node (lf 83572884127876) (lf 94563637575724) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 9371981929517390020684) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013430876934635680) (lf 1022435876628267088) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506479) (lf 6125039693076896153626) (lf 3506479) (lf 3506479))) (node (node (lf 2214813719) (lf 837768491972378676) (lf 2214813719) (lf 2214813719)) (node (lf 56630687948871) (lf 8486484176279750525014) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 990906276626694156) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 8560145022098342395936) (lf 3293529) (lf 3293529)))) (node (node (node (lf 172037) (lf 8926167094) (lf 1044956073788506192) (lf 172037)) (node (lf 483371) (lf 126450682986550) (lf 483371) (lf 483371)) (node (lf 62127843434513) (lf 1044959917650018318) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056437) (lf 990906276760911886) (lf 2056437) (lf 2056437))) (node (node (lf 139279) (lf 1026943869403299936) (lf 139279) (lf 139279)) (node (lf 1482805) (lf 8412697184591615311930) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1022418281623388198) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162371) (lf 6125012669280108625942) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 8855355984270085161004) (lf 2214797335) (lf 2214797335)) (node (lf 499757) (lf 1144031961552699470) (lf 499757) (lf 499757)) (node (lf 134705812644005) (lf 990869992742436876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 990883187821690906) (lf 3359035) (lf 3359035))) (node (node (lf 270361) (lf 1035926877187457076) (lf 270361) (lf 270361)) (node (lf 7047028807) (lf 1144031961552978006) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 6124994650483552600078) (lf 1958059) (lf 1958059)) (node (lf 3506533) (lf 990893084097576996) (lf 3506533) (lf 3506533)))) (node (node (node (lf 204817) (lf 102263641718842) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1026943867054456886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080987069898653840) (lf 1044959918052671508) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121131109) (lf 7674539170375017906196) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436088337) (lf 1144039658134208517) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 9372026955618059157562) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698504347) (lf 1044959919931719728) (lf 14698504347) (lf 14698504347)) (node (lf 3227925) (lf 7305631311597431685142) (lf 3227925) (lf 3227925))) (node (node (lf 12416458905) (lf 8043744281021662281772) (lf 12416458905) (lf 12416458905)) (node (lf 12819243169) (lf 131949449314382) (lf 12819243169) (lf 12819243169)) (node (lf 135805726941383) (lf 6789095450437302304780) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 7674701303260138422298) (lf 3342663) (lf 3342663))) (node (node (lf 55528357404707) (lf 8265123228703135580212) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638143177) (lf 9371972933313251541088) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 7231817309306648477710) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 828759092486406192) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1646737) (lf 1144026464598868044) (lf 1646737) (lf 1646737)) (node (lf 4228259855) (lf 918836584202731578) (lf 4228259855) (lf 4228259855)) (node (lf 12544308436063486623812) (lf 1022413882771505178) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800631) (lf 7231862348601457147924) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1144046255808168048) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 8043744298613848326220) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 14764761148) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 7010591492808599076886) (lf 3490079) (lf 3490079))) (node (node (lf 981886983751221386) (lf 9371972904725949218860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 1026943867054456916) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 792710504258076684) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293521) (lf 990883188224344096) (lf 3293521) (lf 3293521))) (node (node (lf 3691323431) (lf 1080962874669400116) (lf 3691323431) (lf 3691323431)) (node (lf 12249124497688531386380) (lf 1022395190134030348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194343) (lf 8560009904213916385294) (lf 16175194343) (lf 16175194343)) (node (lf 3473789) (lf 972878680487854136) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138823) (lf 1144008872412823596) (lf 990899682912272446) (lf 1138823)) (node (lf 11879653543) (lf 1144026463994478646) (lf 11879653543) (lf 11879653543)) (node (lf 61028331806791) (lf 1022405085873045518) (lf 61028331806791) (lf 61028331806791)) (node (lf 1085497268139327664) (lf 936826793187835918) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5167521805) (lf 1035945571099918422) (lf 5167521805) (lf 5167521805)) (node (lf 1080961228892078224) (lf 1035930175722389562) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16577650839) (lf 1044959918857977888) (lf 16577650839) (lf 16577650839)) (node (lf 2089087) (lf 972858889278554132) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1026915279751790636) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 117653516222542) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892579) (lf 1044959922616074328) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873))) (node (node (lf 4228128791) (lf 8264979113515059462196) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821735768226848774) (lf 8486511197877514797142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 5682263785514463297550) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 990900780410650656) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 123154362794038) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 981902372551442486) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461298454544) (lf 1022407285298987028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 79174434898054) (lf 123153356161029) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538661720085) (lf 9371927876426256826426) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 1022425978204897318) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 963864884029276204) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 119854821228622) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 6789068428839538032652) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506491) (lf 990888685379911706) (lf 3506491) (lf 3506491))) (node (node (lf 15100813457) (lf 963869282075836468) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 8855464095949909688410) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 7010438366023221690382) (lf 2056363) (lf 2056363)) (node (lf 3506535) (lf 792724797909237798) (lf 3506535) (lf 3506535)))) (node (node (node (lf 598057) (lf 1008908580172857402) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1144037459110920246) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1022408384944848918) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 6125039689778361270292) (lf 958517) (lf 958517))) (node (node (lf 11879456911) (lf 1080990363332509798) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1035940071326990412) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160135155916) (lf 1022425979412856888) (lf 123160135155916) (lf 123160135155916)) (node (lf 3211543) (lf 8560009908611962896406) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 963864886311043116) (lf 1269787) (lf 1269787)) (node (lf 12752191648) (lf 1008923970718318676) (lf 12752191648) (lf 12752191648)) (node (lf 9076870068535266394278) (lf 8559982881516640485388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 990899680496353306) (lf 3457357) (lf 3457357))) (node (node (lf 88255274414891845003001860) (lf 9371927873127721943092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107537483) (lf 1080987063925211232) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 990876589946519566) (lf 15906676941) (lf 15906676941)) (node (lf 3539315) (lf 891809487940714544) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7379454317793767374980) (lf 8053702661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842870677880846) (lf 8855355991966666555450) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 1761367) (lf 1022431474957811738) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7010510426915794632724) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 139647037456504) (lf 12013723795) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 8855401037858544992332) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510223393) (lf 1022424880303865918) (lf 6510223393) (lf 6510223393)) (node (lf 3260709) (lf 891795194289553430) (lf 3260709) (lf 3260709))) (node (node (lf 1812111373) (lf 9372026947921477763116) (lf 1812111373) (lf 1812111373)) (node (lf 97926681115941660810297348) (lf 1144037459110920276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 7969822179145682452492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424597) (lf 8560081971703559094304) (lf 3424597) (lf 3424597))) (node (node (lf 1035920284480454790) (lf 102259816349750) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 1022405085738827788) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8560027918612425900046) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 7969876246530466807864) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 1008905281503756340) (lf 990910678028714046) (lf 1204363)) (node (lf 12416524453) (lf 123151745400886) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551566) (lf 1022418280012775438) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958515) (lf 7231979438893234110478) (lf 958515) (lf 958515))) (node (node (lf 112711552835723) (lf 117656804851798) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 8043744288718243676218) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 124805576097828) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678910) (lf 990896381558767636) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5838921751) (lf 7896044227642150830124) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 131948912214094) (lf 4094124085) (lf 4094124085)) (node (lf 57731139018789) (lf 5682236762817187397644) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 7969714100451206758426) (lf 3359031) (lf 3359031))) (node (node (lf 4228079631) (lf 7896125296833490157620) (lf 4228079631) (lf 4228079631)) (node (lf 1035937878814244998) (lf 8486529212276024311894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 666610814203101198) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 1044956070567280672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 122887) (lf 131950321729590) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 117655797940278) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 124804502355988) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056403) (lf 7010438369321756573716) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 1144037459580928096) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 1008908579166224442) (lf 99517816152213) (lf 99517816152213)) (node (lf 190221619183642) (lf 1044959919260631078) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211529) (lf 7969687076654419230742) (lf 3211529) (lf 3211529))) (node (node (lf 5973155865) (lf 94566053691436) (lf 5973155865) (lf 5973155865)) (node (lf 516151) (lf 123153356161102) (lf 516151) (lf 516151)) (node (lf 57731273252903) (lf 7969660049559096819724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 7969822186842263846938) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 1080962874132299828) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1035947769116541018) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 7969669057857863204878) (lf 7584194661) (lf 7584194661)) (node (lf 3391851) (lf 990893084231794726) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384583) (lf 102263507845178) (lf 1384583) (lf 1384583)) (node (lf 792728653582860428) (lf 1144039658134208566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 855766399216762902) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7231844334202947633172) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940557) (lf 1144040758115811430) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680279) (lf 963882476215369804) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114603739) (lf 124809335210040) (lf 17114603739) (lf 17114603739)) (node (lf 3375389) (lf 7010510428015306260502) (lf 3375389) (lf 3375389))) (node (node (lf 6107127819) (lf 9371927868729675431980) (lf 6107127819) (lf 6107127819)) (node (lf 4765294659) (lf 117655797940308) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 7969714092754625363980) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 8560226083593100328986) (lf 3440975) (lf 3440975))) (node (node (lf 99517413531813) (lf 9371954894725486215220) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698520779) (lf 9371981942711529554020) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 6789122473134578204686) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 1044931877553012784) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597722763) (lf 117656670355540) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 963872580610670650) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713690646) (lf 1044959918455324698) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121147497) (lf 792714902304587796) (lf 8121147497) (lf 8121147497))) (node (node (lf 7748434236364146507923) (lf 7896017206044386557996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 981896877006602316) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 1022431477776384068) (lf 15101304993) (lf 15101304993)) (node (lf 3440941) (lf 7674701301061115166742) (lf 3440941) (lf 3440941))) (node (node (lf 4093911061) (lf 98961684086836) (lf 4093911061) (lf 4093911061)) (node (lf 918844288368394372) (lf 1144039658134208596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 936825693676208140) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408215) (lf 882793492458733600) (lf 3408215) (lf 3408215))) (node (node (lf 1384489) (lf 1008908577555300406) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1022418279878557708) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 7305658328797149446158) (lf 7583965233) (lf 7583965233)) (node (lf 3506559) (lf 882809985133166652) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597587) (lf 1144013270325116980) (lf 1044956072983199812) (lf 1597587)) (node (lf 15637881001) (lf 139646433083446) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 1022425976594284558) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 8560145012202737745934) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 119855693889626) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 8855401027962940342330) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 1022435873675477028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991345) (lf 990906277163565076) (lf 991345) (lf 991345))) (node (node (lf 117657945956486) (lf 837764096744439852) (lf 117657945956486) (lf 117657945956486)) (node (lf 499771) (lf 1008923970718318670) (lf 499771) (lf 499771)) (node (lf 134706081112293) (lf 639588116927201292) (lf 134706081112293) (lf 134706081112293)) (node (lf 3522871) (lf 990882088310046746) (lf 3522871) (lf 3522871))) (node (node (lf 1288063580436119566) (lf 9371864822732938641460) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1646665) (lf 1035945570093285462) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 990873291411587086) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 990888686051000356) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1171591) (lf 139646903238710) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 1035947767908483126) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353681) (lf 1022431474555158548) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 5903651739295679725588) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1080989263820882020) (lf 2214731789) (lf 2214731789)) (node (lf 134702322458773) (lf 9371972912422530613306) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832853203) (lf 1022424879364341808) (lf 14832853203) (lf 14832853203)) (node (lf 3326217) (lf 6789122477532624715798) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 1008900880974118956) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 1144039658134208590) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 7969669056758351577100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 936833390257602586) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 8265105214304626065460) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1144034160576233562) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 6493947546356924235790) (lf 7315693645) (lf 7315693645)) (node (lf 3539307) (lf 120957419618342) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1384581) (lf 963882479503720524) (lf 1384581) (lf 1384581)) (node (lf 1062944631225090188) (lf 131949449314358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 1022435872735952918) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 8560009907512451268628) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 131950456012912) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1035940071327039564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139653010899158) (lf 124807857881148) (lf 139653010899158) (lf 139653010899158)) (node (lf 3359007) (lf 7674638250666331865110) (lf 3359007) (lf 3359007))) (node (node (lf 102264984453258) (lf 1008900882584829996) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 1035947767908483156) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 747674507984289804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178833) (lf 738678303845810208) (lf 3178833) (lf 3178833))) (node (node (lf 8412526037914533249156) (lf 9371972909123995729972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 981896882577490058) (lf 1080990362460094566) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909415) (lf 7305631307199385174030) (lf 909415) (lf 909415)) (node (lf 3375485) (lf 990910677089189936) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10403045515) (lf 123151745449991) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 1035930175722340410) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16577667287) (lf 1022418281220735008) (lf 16577667287) (lf 16577667287)) (node (lf 66527500640313) (lf 828743699323617300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5704687637) (lf 810742498980167724) (lf 5704687637) (lf 5704687637)) (node (lf 11584834534455804051482) (lf 8855464088253328293964) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709890961617) (lf 1022431477910601798) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359023) (lf 990906277297782806) (lf 3359023) (lf 3359023))) (node (node (lf 1279055281669750804) (lf 1035926877187260468) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 1026932878649892996) (lf 131949449314388) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110232232) (lf 7674701295563557027852) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539287) (lf 1044923081459990560) (lf 3539287) (lf 3539287))) (node (node (lf 7046766631) (lf 102262634922038) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 1022425976460066828) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 7010555459613533536270) (lf 132507057856689) (lf 132507057856689)) (node (lf 9060679685) (lf 972885277557686332) (lf 9060679685) (lf 9060679685)))))) (node (node (node (node (node (lf 1204357) (lf 94566926450732) (lf 1044949469739221052) (lf 1204357)) (node (lf 7046832169) (lf 1008918473160097846) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 1022398488803180558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 990893082621181966) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7453250302387237781643) (lf 139646903238740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 981886979388637242) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134423) (lf 1022435873407041568) (lf 14430134423) (lf 14430134423)) (node (lf 958525) (lf 855765297222090772) (lf 958525) (lf 958525))) (node (node (lf 810731505810817156) (lf 963864884029079596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1080976068808933452) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 124809335406672) (lf 827491) (lf 827491)) (node (lf 3522863) (lf 6493974574551758274586) (lf 3522863) (lf 3522863))) (node (node (lf 2214813711) (lf 837768492375031860) (lf 2214813711) (lf 2214813711)) (node (lf 98530627489893313900199942) (lf 8855419057754612645974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 990910674673270796) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 7969876233336327274528) (lf 3342681) (lf 3342681)))) (node (node (node (lf 303109) (lf 117656670355510) (lf 1044956074325377112) (lf 303109)) (node (lf 352267) (lf 131948912214070) (lf 352267) (lf 352267)) (node (lf 62128917192781) (lf 1022399588717477908) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 990910674807488526) (lf 2007267) (lf 2007267))) (node (node (lf 5301739535) (lf 1035951068658057312) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 8486484160886587736122) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 124805710315558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 6493947550754970746902) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 918828890037256236) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 1008926169741606990) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 792718200839471130) (lf 3391803) (lf 3391803))) (node (node (lf 270353) (lf 1080962874132250676) (lf 270353) (lf 270353)) (node (lf 5436416069) (lf 8855446081551400173658) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 6493929531958414721038) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 855774093315112996) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598033) (lf 963872583899070522) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1035951066443415606) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898621072) (lf 1022401787874983958) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121131093) (lf 990876590349172756) (lf 8121131093) (lf 8121131093))) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 1144016568390189114) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 124806918275128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 7674566193072293806102) (lf 3277077) (lf 3277077))) (node (node (lf 14563942553) (lf 8265105209906579554348) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 1144046255204073550) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 693631312455745548) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 7969849208440028119066) (lf 3375437) (lf 3375437))) (node (node (lf 55528894341157) (lf 8486484157588052852788) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 8855473106447699329120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177957) (lf 7305604285601620901902) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 990893084902883376) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384601) (lf 126452897726542) (lf 1384601) (lf 1384601)) (node (lf 4228177935) (lf 7896125300132025040954) (lf 4228177935) (lf 4228177935)) (node (lf 12544308436063486623764) (lf 124804905009178) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798679) (lf 990882087907393556) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 139646433427461) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 8265105227498765598796) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288977) (lf 15235514428) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 990893083158052886) (lf 3522847) (lf 3522847))) (node (node (lf 2214813717) (lf 1035922480349102124) (lf 2214813717) (lf 2214813717)) (node (lf 55531042086981) (lf 1035951066443415636) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751488355205353373736) (lf 7010555458514021908492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342673) (lf 792721499374354464) (lf 3342673) (lf 3342673))) (node (node (lf 6912663591) (lf 9372026952319524274228) (lf 6912663591) (lf 6912663591)) (node (lf 12249124496039062568972) (lf 1022398488668962828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114734831) (lf 738668408241160206) (lf 17114734831) (lf 17114734831)) (node (lf 3506557) (lf 120958627577912) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 98964972421172) (lf 7969885257028256448574) (lf 1204359)) (node (lf 12416524455) (lf 5637783606) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 972855590743670798) (lf 974965) (lf 974965))) (node (node (lf 5167751181) (lf 1080981567239487574) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 1080966172667183162) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 120956211658772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5838675991) (lf 94566053494828) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 119852807913550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859779) (lf 127558584336488) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 7231844337501482516506) (lf 3375413) (lf 3375413))) (node (node (lf 4228128783) (lf 8855274923874838855732) (lf 4228128783) (lf 4228128783)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 5903624714399380570126) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 990906277968871456) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 125353251864630) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 1008923970718318646) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461164236816) (lf 1022408384810631188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635))) (node (node (lf 9664848006) (lf 123154228772960) (lf 9664848006) (lf 9664848006)) (node (lf 93091568025198314593337380) (lf 8412724206189379584058) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 1022431475763118118) (lf 123159866572952) (lf 123159866572952)) (node (lf 3547567) (lf 7231817313704694988822) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 1008900880974069804) (lf 5972893717) (lf 5972893717)) (node (lf 516155) (lf 1144034160575987790) (lf 516155) (lf 516155)) (node (lf 9003056068993060733092) (lf 666609714691473420) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 8560081968405024210970) (lf 3522875) (lf 3522875))) (node (node (lf 123156108083344) (lf 981883680853753908) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 1026940569861783642) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7231799294908138962958) (lf 1663147) (lf 1663147)) (node (lf 3539303) (lf 990888686185218086) (lf 3539303) (lf 3539303)))) (node (node (node (lf 79791760605869320014184452) (lf 1026922978548154426) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1035953265466703926) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 1022413882503069718) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 6493974571253223391252) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940559) (lf 1080990363466727526) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1080976068271784012) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832845004) (lf 1022431476971077688) (lf 14832845004) (lf 14832845004)) (node (lf 3227927) (lf 738672806287671318) (lf 3227927) (lf 3227927))) (node (node (lf 483355) (lf 8265123224305089069100) (lf 483355) (lf 483355)) (node (lf 12752126112) (lf 1026938369496236116) (lf 12752126112) (lf 12752126112)) (node (lf 8781695141208057757862) (lf 6789122472035066576908) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 990900780007997466) (lf 3490125) (lf 3490125))) (node (node (lf 99517413499043) (lf 8486511179185817124916) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107553867) (lf 9372026976508780085344) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 8559982882616152113166) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 936845484885508144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 8926462030) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567661961230) (lf 918836586618650682) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 48934106488855) (lf 1022435873004388378) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7969741118750436147220) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161207443) (lf 810742494550982700) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289750265880) (lf 963882478497087564) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585320401054597152) (lf 972881979761164350) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309861) (lf 936831191234347030) (lf 3309861) (lf 3309861))) (node (node (lf 4093861909) (lf 1144008871808794668) (lf 4093861909) (lf 4093861909)) (node (lf 97926681115943860034904068) (lf 1035953265466703956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789404841) (lf 990893082486964236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473749) (lf 828750296393383968) (lf 3473749) (lf 3473749))) (node (node (lf 1035920284480454790) (lf 102260219002934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 1022407284762116108) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 747675607495917582) (lf 7584161873) (lf 7584161873)) (node (lf 3408255) (lf 990899682509619256) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335435) (lf 1080962875541815348) (lf 1044956072580546622) (lf 1335435)) (node (lf 15637749925) (lf 125351037091894) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758518798) (lf 78071969841166) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974931) (lf 7674701296663068655630) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 1144031962157006934) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405347) (lf 8265105217603160948794) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 1022421580024102948) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040505) (lf 990899680093700116) (lf 1040505) (lf 1040505))) (node (node (lf 84023517546404981246148614) (lf 8043618180232095678508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 8053751886) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280644) (lf 5903597691702104670220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 990879889286758426) (lf 3408183) (lf 3408183))) (node (node (lf 4228046863) (lf 8265060178308352278580) (lf 4228046863) (lf 4228046863)) (node (lf 8486466154191170060422) (lf 1026938370838528086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 7010429358823966933006) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 747687702123823140) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 131950455947318) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1144031961552699446) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 855765299705135124) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 7674521155976508391444) (lf 2056371) (lf 2056371))) (node (node (lf 2214731791) (lf 1144037459715145824) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 9371954898024021098554) (lf 101716973625493) (lf 101716973625493)) (node (lf 190221619118106) (lf 1022418282294476848) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227913) (lf 990876590483390486) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 1144008871808450604) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 1144037459110920270) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 990873291277369356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 990893083426488346) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 98964100251700) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 9371981937213971415130) (lf 14564270279) (lf 14564270279)) (node (lf 925805) (lf 990874390923231246) (lf 925805) (lf 925805)) (node (lf 3441003) (lf 855775192826740774) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1646727) (lf 102262634921991) (lf 1646727) (lf 1646727)) (node (lf 1062946280693907620) (lf 1080990361923141686) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1022424877619511318) (lf 14698569923) (lf 14698569923)) (node (lf 16443539636) (lf 7674566191972782178324) (lf 16443539636) (lf 16443539636))) (node (node (lf 11879587985) (lf 1144040757645852679) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 981896874993287244) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114603735) (lf 1044959920468590648) (lf 17114603735) (lf 17114603735)) (node (lf 3391773) (lf 990883187553255446) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 8412724198492798189612) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 1144031961552699476) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 990879888347234316) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 990910675612794906) (lf 3457359) (lf 3457359))) (node (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 1080989262948466788) (lf 13758980235) (lf 13758980235)) (node (lf 925807) (lf 720654009731645454) (lf 925807) (lf 925807)) (node (lf 3449251) (lf 990896383437815856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 117656804573268) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 981886979388588090) (lf 3288703017) (lf 3288703017)) (node (lf 12618104419007622332438) (lf 1022407286104293408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121032793) (lf 7010555462912068419604) (lf 8121032793) (lf 8121032793))) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 9371927886321861476428) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272273) (lf 1022435875822960708) (lf 15101272273) (lf 15101272273)) (node (lf 3457325) (lf 7969849206241004863510) (lf 3457325) (lf 3457325))) (node (node (lf 4093911053) (lf 963869282075590708) (lf 4093911053) (lf 4093911053)) (node (lf 8412634141899923931268) (lf 1080990361923141716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 972854491232043020) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424599) (lf 936836688792485920) (lf 3424599) (lf 3424599))) (node (node (lf 2751782949) (lf 1026922976333217846) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 76972458213388) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 7969741115451901263886) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539327) (lf 936853181466918972) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597603) (lf 102263507337270) (lf 990910678565584966) (lf 1597603)) (node (lf 1400875) (lf 119852807913526) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1022431474152505358) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 7305793436785970806798) (lf 679987) (lf 679987))) (node (node (lf 918828891447050372) (lf 119855828107354) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 963872582892437562) (lf 12550824099) (lf 12550824099)) (node (lf 103972048106303450790821912) (lf 124809335046180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 991329) (lf 8560262109091584475156) (lf 991329) (lf 991329))) (node (node (lf 117657878806662) (lf 9371783753541599313964) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074925) (lf 1035945568885194830) (lf 4094074925) (lf 4094074925)) (node (lf 130307766132933) (lf 7010402336126691033100) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227961) (lf 747682204565684250) (lf 3227961) (lf 3227961))) (node (node (lf 1288063580436086798) (lf 98961684283444) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4899528773) (lf 9371981935014948159574) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 8559955861018387841038) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 828752495416639524) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1237127) (lf 139647037456438) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1080983764853276726) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898653896) (lf 1022435872601735188) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056518695862450) (lf 6493947549655459119124) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 1080989263955099748) (lf 3288473613) (lf 3288473613)) (node (lf 828761849185206420) (lf 1035930176930496570) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832853195) (lf 1022431476434206768) (lf 14832853195) (lf 14832853195)) (node (lf 3195149) (lf 720658407778156566) (lf 3195149) (lf 3195149))) (node (node (lf 10805780629) (lf 1080958476085788716) (lf 10805780629) (lf 10805780629)) (node (lf 17047216314) (lf 1080990361923141710) (lf 17047216314) (lf 17047216314)) (node (lf 135805324288199) (lf 990874390789013516) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 972862187813437466) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 8486466143189543338036) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 8486529217773582450784) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 6789095451536813932558) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 7674701309857208188966) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 1080976069681348684) (lf 1646725) (lf 1646725)) (node (lf 1062946280693858444) (lf 1144046255204073526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 124809334931478) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 6493992585651732906004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1144046255204073477) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1080976068271833164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17047486682) (lf 124808529051708) (lf 17047486682) (lf 17047486682)) (node (lf 3408159) (lf 990888685111476246) (lf 3408159) (lf 3408159))) (node (node (lf 119857170497674) (lf 9371954890327439704108) (lf 119857170497674) (lf 119857170497674)) (node (lf 8338874188302428700867) (lf 1080983764853276756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500754985) (lf 7010510422517748121612) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 990882088712699936) (lf 3211601) (lf 3211601))) (node (node (lf 8412526040113556504708) (lf 8855473082258443518004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 9372026979807314968678) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 7674566188674247294990) (lf 8523735119) (lf 8523735119)) (node (lf 3391869) (lf 1044956071641022512) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476787339) (lf 125353251864660) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 1080966172667134010) (lf 11879686313) (lf 11879686313)) (node (lf 14564384919) (lf 124805307662368) (lf 14564384919) (lf 14564384919)) (node (lf 113643491687329514818043960) (lf 7010591491709087449108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980840614172431630340) (lf 9371756731943835041836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11584834534455803985946) (lf 9371972922318135263308) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709890961569) (lf 1022435875957178438) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408175) (lf 8560226081394077073430) (lf 3408175) (lf 3408175))) (node (node (lf 1279055281669750796) (lf 1080962874132054068) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1630279) (lf 1144046255204073556) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 990896381021896716) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178841) (lf 7674701306558673305632) (lf 3178841) (lf 3178841))) (node (node (lf 3288670245) (lf 1144016568389681206) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1022431474018287628) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057660081) (lf 7674638246268285353998) (lf 132507057660081) (lf 132507057660081)) (node (lf 810742499852582956) (lf 120959432949820) (lf 810742499852582956) (lf 810742499852582956)))))))
set_option maxRecDepth 524288 in
private def p30962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x400e8018f7709ce3de2801c4ed09d6400a8b6c5a90b4e021c860516b9f5a3f141688ed8a2d3400429a8fbca12b17840549055212a09ca8b3c5bf038e09028b2c5dd0cc21a3a8b1c3cb083a10528b0cd7f1d2a05cc7c14f0f82ce05cc6a54ec38a0a12f4267401180aa00440ee4ddb9bb63b0c0c88f0ea2bf3c5c76581911bc54576006800f02bd456e28485dd0cd2079c29c5159825a424a8abc1e71f6d455632485bb0d153e5e142822b04b13b3e7cf8ecf05a23e5a8a9c7130def1f0437b5151879e40c28a7c16d18c540de1129036a29b17943024ffb889e12d27facff51ff51d5e3e087569feb14547fa514b844a0bea8a4d1471aa205b4785514782ce05cc6a35145844a0a4c82fc2fb0e4b417c39250ff844a43fa8a1c503035d4506142825ea27f1694304513d8e061caa81cd0390c4142e62ee866903ce42e413846fd8fda1bf289dc1c7192944e60fb8cb4a26f179c34a47a98bca15323aac7a90fae1d523d1c7c10f4544d62ec85368d6f1f3c35b804ea26710b488cd119009d4476027911d039144c63d087d70fc544be09d806c8d971f6436547c58fc21f1431046c38fb61b0a896c317123144ae47f8317123d1c7e38f870aa25310f403647198fae1c623e3c7d70f8e1882893c66708e242ac29b475f8ebe1afe3ed86bea24b051c06b806ca2470364036512183460d4a88fc76908cd447637586b4a23740ec38b46b9809e1ae43c151198d6e1f3c3b05117918e232c0365115829201b20b1c6830d0a05860b1801502c1444e145828900d91cbe17f872f0975444687a84c70b62116422b822d04520082887c2a1053e431a886c29502ae410425a872f8e5e1ccc3c94475a21a105c27384ed08ea067c3bbc7770fae1b82886c7550eae1f5c3e087770dc611d4275819ea2171a0433685e90d2943ce33590f2a2131f5c3bb50dfa1be1a523acc7990eb1441e06d806ca20b1ccc39751038e361eae3e087aaa14f164c853872aa2030a5487fc32b05f543f682687dca1f7055c25b50f9a18216c23a8c7ed0ea142b628490aca1ef033405650f58b4e18e426350f3822a0b8a878c3850a6d43be2e2808f209543b604783251af143ae74a81751f0543261df806ca0571a14814830f20560a7c15090c8a1d31ae402750298d0a16bc117823120511c7e3e7871e8f6b1ed43f087528e471e5439150e782a212d2872c44f08e5438e2a1857aa1c3172430150df8c620c2286ec14505ed1ee63dc85928fbf192c4db46a98d521f7a3c4c7ed0f11436e4c090d98bc2415286bc6850462056c187479780ca01a40d746ad8d5a1e5a254c0eb023d129625280690951435608a833503ce3b52869c1e71f85434617b83528a77142429d47b38422082c29541ed8a1a14440f646b18d621ecc2c9502d8d16164c3ee87ed0f651be63a787990df11e463c8902d20a9433e3568790a19b1f843c550c987b64322865c08502b243261ec8020a18f0f5c1e98020888b11143c550c5803a057a861c5570a714306287851100411d363f285b98f821d321f2c5b9083e0f2c04783e4a17f174483f50bd8b9a16c285dc1bd03e51c1e28585cf20fd1abe3578706a17314e485bc701216b1f5c3d450b3844a09aa858c22104f609aa857c5a50b2a095a2d0c5a50b420c22136c26d206740cc2c9426d8dfe02a413650ad870a14ea855c7ab0f821de2854c4b70b261e3c853c7c10f7142961428256a147089414a8302a14304f408c509f889611c284ec3e521371e243f68746a1331e243f687dca12f1a3c84a82708e071f0438150958e061f043f941eb808207aa849c2ef009e1c8435cc7bf0d7142461ab8394859300bc10581b503b90afe15f862b0591423e020820d03d5039e07480e70c7d423614c8308a11713ec3044fdd868a3f7223cc47908fa18fa844c02d028201b22a3c50d0a8e16c2843c1b503b6076432a82c2a10b06d40ed508180864202841c20d0416095a840c35b072515de2bb839907660ed4200507f8d0a08ac2d8507d8082083c036410381ca040a83dc15d02be0c1c83cc4c50b6141de0728141020512261ea85b0890b1224242863ea0eb0ed4223507380860ee40364f918be217d47c85071805641b2837c50d0d0219b431f506d81ca0adc081506b8132026c834c5d104ad026601580988dd71f6c375506584164192833c343068e3f22832c041036a07ba831c041041a07c239fc7d90e7d10c6218806ca0c30c0c0d087278e4e1f8436f4615a0ba12dc17e87890c2a417e35887dd0d154176392872d0d621ab43ee8791096a12dc30985850d15416e19780a903394166115825d04ae0c3c03b80d30135415e0e3831f0d55415633283390d1d414e1e1806ca0a3414434587dd0d621c943e182fb0b1e1882828c5830b0e188417d90398f8e1f5c39446f581c60422355c3670c9e023c283851b0f421aac37a874b2072413e2c883e6a09b1fb439244458d521fba21fc43f00ca1112825c41d07960f92824c68504560c3281cc5c52071411e14c82c68a53142c29450458d060f5426350438d362f7a18cc31904460bfa820c157060540fe08a819aa07b1fbc81dc7e10e4d40e60478244a06f0a4c17d5035877e15f2819c7e10f6940c622684b2a05f055c17f47eb8fda1faa816c6ad0fe940ae263863d061d40a6263845708b200822bbc35b073515d62ba806b0aed) (ReplayFast.packedGroup 6 0xc8c18e898ea3cf41743db51e58b9a076a8f1c20f03e147860318067035d1686311862b0b421a5247dc323064a23ea8efc145035e018c17b50f982b6056418390f8a3bb426425b471f8e3e09f28edc0610891476614c82c2a3af04e408c51b7889646da8eac1d70b9e14c28e9c33d239147462258464a39f08ac18451cd853218fa88cd1190855472e03f80b0a39308ac84651c780f202628c9c1cf04ad1cce3998760a21b0dfc23847b386ce16f4327844b08ca1dbc3b487a30ec6145c238855506fe152a2a8c54b0aa216543d991929433286488651c5837207628e1c68b0ee21f9a8c9c1eb036a14aa50cd193143146f61ab8392a32713548c951a18b7a124c327844b06ce11941f185b90edd295e0a7918e947f19242dd878f0f4614640e182be9433295c8d084e3221628fc519844f237a28628e0c77b0f7946f619383cf067a27ec2f1822502ae1cbc25d86890f1e1e4c3d891050c3a41028d0d1bd09ae297c51f8a1914ba177c32c91a0a37b137c8de8a18a37f08440f551bd94ae442c5248a3f064e0f3c19e85e3015227ec0ab90fb0f1e1e4c3ab86e7082a13b40ce51bb86461a2a8dcc3690e62013a8dbc49508e146be322851694af295c886d10d14bd0dce2e683730a51295e52b919309ae46bc51951b5a19e1ef28a0c367228140b61e5902ca36704ec08c51af89aa28fc8d78a18a36308742be51afa356289a8d6c3cf089e1e9c3d690cd0eb21dec25d8419032211da8d5c3850bb60f3c818878f0eae02a420c51a9889e125481891a788e24696884878ca343468451351a38282041a8d0d151219e1fd419d868ea33f054425b5193a32629228cec07d016143c62de90f0a283450484a519b83ae0b028ccd0990d15465e2e1868aa32b045c36586a6a3271a7c52e50f780fa43da8c8c07d0159463e112831d0d1643f417f518d819e02ba8c3c3cf230e40c28c5c7570f1d462623d84ac8967113c1e684b2a30f1e3c3ab8414a05b089418e902ca303086c2bc517b879e12ca8a3c15103394516141827f00d9450623291358eda1e32893c31722891c3635a870d04f944460d1819ea21b1a5c52e50f186ce145a86fc0d7035d42e610d857ca163033405750a384421ec2089c357072d043e0878113212f1a943535095879a40c2843c03b22f541b63419110a0b31a1482c506b84464602055c03d01553e5e28491268ff70cac88647ed8bc2425a3f0c02f210d1f6e015906a8fb30cd484a47d78a1242e23eac66721e11f3e34090de8aef010c2bb46ab8b8a1aaa3e6c175228d1f2e28491348f93172c8a047c18b963e5a3dfc5d721611ee611590828f6f0ca4851479f828241b228bc5070a2d14de28485368397009c0e541cd804e07320e4c02703910dae014836a86d300a41b4436d80520db2048c0230121045e01b811681ff009407f41e9807207a21b7c02906dd0e2601d8388871700ec1c5438780760e1a1c6c03b071914e628485388daf1f8436b47498fc21d223b5c7e10ed51e663f0879e8ee71fb43db47638fda1dca38ac7ed0e291b763f686dc8e771efc39d46ed8f7e1bb23a1c7bf0ec51ce63e787388d9f1f3c36746c58f9e1b12399c7cf0e851c76399871c8df71ccc37d46e78e661b9a36dc7330db51dee3cc877a8ee31e643b8474f8f321d3a372c7990dc91b663cc86d88f631f043dc47a18fae1f52388c7d70e211db63eb876c8e7b1f5c3d047318e621cf23c3c7310f0d1d9e39887668e8b1cc43a247958f2a1ec2386c7950e191bce3ca86f28ddf1e5437747c38f2a1fea001c7db00051cde3ed87368d4b1f6435246f18fb21bc2310c7cd0c411ef63e586208f771f2431047b78f8618822c9c7bd0b251af63dd85928d771edc2c9404f8d7a013a35ac6bb009d1ace35a804e8d4f1acc02740038d4e000a8c2c3670b7a193c1f3808904ba070c28d50c38ba6142486146198666055c17e861f05fe164430c858b0d1e1fbc3c5c7e10f1612ea28cc5070a31146e283851aa0af171482b50a1807e428289bc681226d43de01e90f68f5314343d450bb808242ea8c1c20b03d51ece28587b2a123010c84844a9807e12a2846c685211942161059084a0ef00b483b4103805a040a838c14120e107be02081ee83e701040f9439780860e5a1cdc04307350e5602183948727010c1c9439980860e6234ac6810d2907c602081f083b700bc0ed43118d0a0c42263c683098d027e015809e813700ac04d41c18a2207021afc50f06bd04260168108820b00b408240b1807a02c22a9c50d0aa51bd601686f4823700fc08d411f807e047a08ec03f023902be01e80ae815b00f4056409d80560272050c02b0141041e0168106823300fc08c410b805a042a295c50b0a5514be285852e8aa314342a8454f8a1a153a2a6c50d0a99152e286854a83b300bc0ec41e1805e07820eec02f03b9077e01781de86ef00c41bb437580620dd21bdc03106f50de6018837886fb00c41be43098d0a0c22185c68506150c36342830c861f1a14187452d8a1614b2298c50b0a6100460178010a1eb1a0c87a41ed808207b28c0c31b22fd1ed63da8592a2ff055c82e902e8d4b1a94001517b818e45ea8bed13d04e545ee1d09132815702ac03f80810b6145e626a8160a2ef13040b05175872e143c1ae863ea2e718fc07a916ca2e316a4118822f0c7e45be22984550041)) (q (ReplayFast.packedGroup 6 0x111a95bc59b0b5e095a1fcc2f306910fb61f683f90b614ad609780df08de045a959c3f501aa006404d47bb8f561eea958c29d05ed4abe078863e837306e40ee52ad842e006c07382bd255714940ee52a981ca0412953c52706f14a961f98374a54701dc04d52a18106057a94fc3950ad2110a374c1e90de21ba294ec52306f14a6e03a80c901594a6603c929781aa026a94ac21303b94a4e10a81daa19300c486452918a4e0df2947d039206d4a3614a9050a51702e405b8f68a507031405d8dd29fb30eb41d38fd89ccb009401480271cc9494e1d68d088f2b33fc65885351a19159e3ca8566959f113c2258b629383196c82849b5844a09ba4ccc5bb231d24fe0d881c8926709340ed4373988a0ab465041138a520dcc0894925806200ac20247f1865e089482d872705fd1f660a1810a8f5b051c253819b80ca06ba088c11109821eb494184f50992134c0cd4611881e11da0cdd28b1432436433287f30fe21fbc354819b0fb218444da868b0b0617045768adf1332112c929461185322494187868b045618443258b1515be24fc1e590a28fb328640bb817502d60c8c19287d905320a844e0811f0212045471547d9861e435c11580b1013e24cc0548d148337286486c87f50dca1fbc354833903364a3494789b50d16161c2e08adf159e266407e87d8a51f0a6449290d70d1602c43258dd701522c52946ca1906460c940b78171251a0a6415089c1023e042408a8e2ca51b0c3c86b822b0162027c49980a91a2d4a2e5bf8b09168e2e8c2e0844b0c9628643358115066a02a4946819f034205ac345928b0fc54a36335844b0dc24a2e884923917c54a26150830e8fb302a419d89a705221f643f887f50e221b9415882d1033d4a1e06880a0a50b04e408e52838f5a2f3a940c0cb015d49fe03b815ea4fb1c54387527b867649e62f0868e9bb306446ec52778e220ac2939c0fd05611eb693984d50f5949d619e926ca4e70cf493984c124d949ce93884daa32f0c948cb527189b2132a937c44b2471465e3259196a4db0c2c18686310b4a1a52935c5bd248949a61e683e6a4cf03f42344b53a4ce2d4c24c8ba0a4cf125c2498b7ca4cb0304217875f8ebe0242931c0eb0235498614882dea4bf0884906525d94fe1074536525b844a40ba92cc4e707c5495e2dd855ea4ab0184082525385221f1a928c317206d493e2aa8518a49b0cbc1129040a497161c18052498b0e1a2a923c44d096949161b3851a95fb075c16349258b6617042dd85c310be249457e81d720b1066e0ce819b022a02a45905243853245c48465241879e178c20c523f8bd2154a91ec445096d48be0f390f28c431c74310522b81520f2c13985938d5e164a8cdc655233548868b8830ea42f1a5c90b521382ae484a90fc6710c7d47be32a8528a37719342e19220a33f01d401050978cd2197c5ee4ec3844a4832088c7ad0222138a4dac64d0c9626d230cc49516fd07962aa915a82231eb408881e51775157e32691ba83cb1a5c5dc41118f5a2864088815103ca2d1c53f831d20ba18620f2c151079e12dc3c990cf220a1fd44d387b7158904463d681e5079e467c50c84cb09e21eb427984f50222113486787f5134e2dfa1c1c3cf233d044650c90e70f1a433c3f387f5247607944d38111245d07965a386971689044650c90e7219e1fd43c78703134e2f8c3218111211a0d3c10f82752455044650c90e7219e1fd44d3815111c6237c47288e1079e0a643c986e70f1e1eac3ab87030f1a0c9c05485e323de47dc20c81a1034a069c1d0837f021a04440f2867117be079c1c1915b243e09cc2af8297044e425a0f2c68509ca123c3148ec308aa45c41ef830f085e46740af8761002e01dc35b81f503ca07ac68c81771bdd48ee332865f17c548be91789e6934f177c82a47ad899613d426b8a19134e2e1c59581150f5a2aa414a832b063a053c17e872d0dca02a40d047ad8cd60454595833d22162ecc2ed8385247614ec3d6877b08ee112c5af523b867a442c0f38bb2934f269c50c5239822a48de24a8472a3ff0a548ff523582ae1eda919c49508c948ae19a920c934f269c915920923f6439c3c69109236a2b0c5478a9d2463045424a90e4a45719ac32f8ba0934f47ec19e910b21ce1e3c91589a70dee1c0c3118631211a0c2c1a7821f045608c413a815f01ca0b1c0e18241066a48c2120c5c3064a0902918d20d126548ae19e910b0d2a269c2d2908c934f48ac3c690cf22121f9c4d3922f852219343e385832375269e91589a71382277c916c115070a11da915c6690cd62e6a914c299061d1e460ab87fb096a162c3c8522783ae14aa912c6710a99488e33481e722b6440e88182dca4430c84345521f8a1219a43e3521d85320c2a90dc32313cd486634d869f17c52f3e90c869f0d2e2f3a90ccbe3242f1a6c5e650a38bc6428a90ac231061947be19a91eea4270c748fa521184ea4832907c22306364402906c0a90bc609ba8dac157052a46d2905c11f095203b418552098c86192c5be52078ee61f72902c29521e5480e0358067095d47c68f88ab2a40302a42f19162a3ff0a444c751b58ff612d42c791b4a3fb16bc12d51fb889e11345a951f9822a19ac87251f7879e02a42f18414a3eb417417e51f3827a04728f8c69f158547be1e780a9096e47b60ce86e70f2547ae0688404a3d3) (ReplayFast.packedGroup 6 0x4b549538fcb0a4a0b9407180ed0fc208d42a18fcd1cea03ac79383c50ebe4fa60b38f66a58b03ac0b38f268ebf003c003806d0afe4eec06580d90bda35946fd8fcf081e1d7a077c13b258a03bc65c8cbb27fa3eb40fb93e91f354ff60fa92f8a7ef034404c53e9856619c408e52c583ea006c9628fd503fa4fda962c2a501c639d4026804903ea037400a8cb919764fa496a8655258a15ea9fdc0ad1bf54fa615280e31cea03ac79380ed03ea003c0038623058604ec9fd806d27d23d9c0659067032a37ea9f4c13b091a4fa29fdc04d0092037400a92c580ca0ee41e183c5077e3f347e78fd11f96118c07f86c70e764b149fcc3df07c2026c6b252ab81de006c96a82b325554fde0f78faca7eb062c0c38ed901d63c9a9f9c46306ea3f2a9f8c35707660dd29f7c3f508814fb61d08386a7d7087403653e9830a4f9e08e8ed8a7cb062c9f1d29b1bf5032603a80c901354f861fa809aa7bf038c08d53dd83f607dc7e282b71f354f6e03b87daa7b303949d853d7800e003c03653d5800a003403653d381ce0412159c2b9056618fa9e8c06100ca12ba9e7c0d908814f363e287a70a754f2e1e093c988f60e4a9e3c3fb06e946e601d835523714f1610e857aa78701e403d85b0a7830f0409e847f094d4a9e1df92a6a77f0d5429a8388850f172c14353bd819202629ddc02b01a201b23afc3a701760f84037875f08554ee61ce80650e6a4b141ef809aa76f018403484470b9211029dac4f5035d0b2629282c885d71ad439182eaa767121c077811aa14303ac85053b1828604120e6c1f7036207329d7c4470882172420451bd876646f2829c0db20a54eb601483a921d14a961dd92a49a530aec99f47cd8f9a34a40b58d2e98cf319c0bb816b17d54eae12b825d01a6026a9d4c46f18c1420e84181eea72331bc2748c6ca71733ac0b58c74a6df4e446498cc7055a30ca5b7c0b7183d2c0e615812f190d2c062ae8b6e93b314344ec936f06ce2c1c2ab8b0293b315842ac8b0106ce2dda4ebc50b0a1a275c4ed855d13b144e69c5913919414e9e099812b187d4e9603a80ac98cf319c0b48bf8a747331c0bb8bf4a74300bc015825ca72f16a431d850b0a22189c12d825726624e5a178d0e90cfa1c84178539f8a16144494a539d828612ba9cdc0c70172307a9ccc3bd06f14e5e16181dca577142c2868ba125762e5a9cac13701c604129b4d36913c14e4e1688974a7234e4461a82a718594e4615482ab19294e3e65382a9185d4e361fb809aa717080c0fe8c8ea71300a40138c98a23b06c488e5387a70e05d40b58c28a70f30d40b38c66a70b02f40628bfe96ab0fec1bd4b5196a22d529bed37d17f205cc61a537d82ea4df29c1c00d00a2026a9c0c2b726694dfe9b18104a6fb05dc5f3537ba6f633140fc8cb4a6f7081c0fe8ca2a6970edc9a55379987e13a461e5377987611bc613537584c630929b9c13f02154dc60be86d90e594dbe285850d16fa2de65b9855716f14db65708add0ab22b6a9b5c0e502114da62ab89e4a6cf040c0299330a66b142c2889334977f4d9c5df8561178d4d9e2ac855d17814d96826870ea6c7005404d53618a2a32029afc73b0da14d76061870ca6b700ec01b8c58a6b313ac6464b518a1614345a88559169d4d5e31686390a1a143c1ca848ea6ab4d5433b867919a14d5666b867b1a194d366448d0709d2342a9a4d34926994d4e2858511042e07729a8cc8108c6321a143c2870c114d3e285850f06f14d3664284e7190d4d2e286850f08f60e5a9a4c4eb09da34129a3c3f307760dda9a2c281043a18129a1c2d118914cc60169330a683328462282ab19ad4cfe0a0810aa67b300c0b98c42a677324c28a8ccaa67334242fa8cc4a66f03542205335842a0772999c20d03dd421e2079086a663039403b90c0a65f1e4c88282fca65b0f3c25b532b898e2ea2913c655244d438e1dc90e28d731ae424e50e38422438a994c35706f14c9e24e836d264b1cec3c153238a9207ba990c20f03dd4c7e06980989abb357416c8d3aa63b0a7c1178308a637154c8df854a9e3714c410b85289cc33c6c6ad816d1cc14c662e8825ca62f056c90a531581b2036c1a7531381a6036c20251eb81b247aa988c5c908720344203530f81964642986c5ff0bf216c2985c44f09754c263389242a49f182c0e1924ea60f179c97d5305867a442a306d1130c1718342ca860aa607172421a8602a60314243ea52ff8c7a12f4261902906214bf62f78412a5f70cf434a52f9803607aa97bc13b02394bd60e792dea5e701dc18652dba5b61462978c1151dd14bbe14e80e7058d4bb62b485e50c054bae3d1878ea5d3085c0f052e7877e0df2972c2910ee54b8e11182faa5bf0a6496f52e187aa435c204840101aa026296fd0470582050408252dd83ae173c12b52db8f321f4a913c5cf244d490e3429242a087410c5e3514381b2450a96cc0e7259d4b5e08d92d581de03b431f52d388c6037c07f440b8b2a168c20244038816166c20143f187fe0fc42d852d1853e08bc18752cf827e0412966c02301821a9a29ec53d07294b2e2ce85af080d4b262e3857aa58f13f430447458caa14c2369c7450da54b16231835506d14b0e03384aca5830ee41cc52bf8b2a168c2034939a57e126424b8938a57f2504249894ca57b051c25652bb8aae2e7295cc06b00c6))) (q (q (ReplayFast.packedGroup 6 0x148c06083ad0c7e1acc37581cd0a81152600a800f01a2026c2a48fd108c63f2c1fd8fd28a930f142a445439ece059c0b98f271aca03ac9f28ed8893703541fb92990fb5097e23193f307f63f2a045ce750da61cc476c808b2645072605980c525460fdc7e7408b9cea1b4c3988ed9013a3e6c39a8f271fa6022c9eb81c90d9a3f420e4c0d91f9e02cc0918037004a012406e801d075a43a436380ff05563f1427386b908da11bc7e684f509820e5c1a1910b09b9022e73a809d0da61cc476c873b1aca3f4c09180371f36009402480dd0036051c0a28fd11f8a0afc15580ff0d8e1bb404581c9127e00047d6825f0a863f3212fc3a30d81022e024808b011e43a49d683ad1f963f3c1f98501132e126c4cd425584aa167412f473b82463e6c02480dd002a003c00d93bb01a202640a282351f8a0aac07f86c70dda24fca0f47358e623b640918049002a003c0b68d651fa64eec068809901360fdca038147028a08d41ef8fcf1f963f447e28fd905564b4c36386ed0e76072400083688e63003c0758f2702ce05b47b38d6502724eea369c065073a0ee41e183c5077e3f347e78fd11f9604bc36484811db11b261e28fd1077e3f2c1dc8fcd06aa0f0c7e7839d00ca0054237935f0e7e4fb4361c40f27f512060128049002a03ac793816d1aca4a6c04d8dfb07be1cc204ece75004a012400a800f013a3b640758f2709021b0c7b381390d921b4c0b68d651fa64eec068929b01360fdca0383b91bf60f7c7e78fcb1f9a1cc605d91b88da704e400e92a71f96118c7e88fd3078a1b3627f84ae8d9332e465d812f025a3f447e292ab09064ffa361ce75013a14fe9628ed88a7b4f8c6b24481813a3b6400e839d0d9a3f349588fcb07523f442408392813b00743618fcd25623f2c04e83a9074e3f449e58fce814b051c06c93d6813b1b0c7e6809d077200749e4409d8d863f349588fcb077239d47e88463014a144c04e853d1f8a14fc28984630772048c06e801d0da60dbc39a87370e621b2c3c086c925a60e4c236811705d2127a369c3b9002a00741ef809b1aca0f8494f8fce8a7f118c0918037004a012400780b3009e1cc4369836e8a7b006c0ec85130772048c01b80250092003c29e804f0e620dbc1ef853f0da74c8c03093bb01b235941f08fce8a7f00540039073013605146b281731ecd14f61dc8007003a32e465d80b320e605147b380bd018a35947e7824b0a7a0fb494f409d814a14942898e750d863f349588fcb08c6048c01b80250092005400382a5053a075c96982c30d8e1cec874836f01660f7c839809d028a359405e8f66814b1b0c7e692b11f9639d40918037021a0094024801b03ba0a9414e92d30d8e43a4059853f058618a407a80a5283514fe00d81dd0772007465c8cbb0af614fc159845507251b0e73a801d0d9a1b0c7e8940f014f11bc0918037004a012400a801b06aa118c36092d3054a0774289836d0e6a1cdc39f80a70d651b0623780370092005436086c70e7e43a4053c3870166029c9fd46c38d9a1b0c73a83c500361b4c9eb84af035a4c8a369c10d02921b460f5916a8d9b0e7c9588fca8d8739d409180250d863f449588fcb0d9a3f4c27884a48d9b0d541e2803700920374007800708da045c36986cd0da214cc39b90e9016601b40a384a31ece15ec05e80c50a2635947e7836b07be4cda369c1170da60e2a958c01d254d1b0e00d801d281e4ad436686c302464ac49698513054a07729afc123006e012400a83c3077e3f3c7e592cd2772359297cc1911bf54ac62318355256a4d7c1b6404980923f140fa81fb25f23eb22a4c147277503be26084ca809b149c2bd404981de3b6400e8cb9197615247e69401054a0a7495893dd1cea509c16392a71f9601247e8847927fd01261aa804d0092504c96984630a261b1c39d836ca84f50040fa801b05723e6c0fb941ea7bb4ac4a00829d03ea006c65c8cbb01d20aec9ee863f0a833eb42a081eea82711bc026804925a6118c36086c70d921cfc39d878728261272958c01b2561509600a8098a847050417b5327809a01249935325a64a1272a0bc14905ed50060778ed903ea0bdc0a081451cea4c8ea0c8f66a56307d47ea81fd283d150e2a181ee8a93505c9918e7501de3b640fa800728463d9c0a29067256215247d681fd1faa41cc06581971bf515260778ed903ea006c65c8cbb03de1524a00532383ea006c65c8cbb0282039c17b93dd26463eb2a11c0ef28323b62a0bc0ef03ea18a4315941705ee01840a0814501ea50747b35421803a0e4aa0fc1eb1f5950769fa941ba32237eaa0cc17327ca3592a0bc6290c4632e465d82b30caa3e6c0fb82031f5a438c7ea541587720e52a09c04d03ea0d541c3838b06d214cc20e857b07863f3aa08c3bf06f1503e9538fcaa81b0ee41cb540b8cee127aa04c5ef085d501e0b68d65280b0344a01c3fb0135500631f80f303263c9a9ffc149078a12aa164c3b9072503be0fa82c91f8a04ec07782f6a7fb003c00383bb22451f861ef875f81a2026a164c0e31cea03ac79382c902724fa2164c2091faa07d400d81fb1f5a07bc2a18fcd003a08047cd8cb91976150496a82c9254e3f2c1aa82a50a66038c73a804d009203743af8fd108c603fc360873f071611b408e475f803a08047cd82091faa32e465d81f5003607ec7d681ef0a82) (ReplayFast.packedGroup 6 0xf142574fad8916154a776c21922293bae10981d89a530f0c3008cbb843615fa3f0c1410fc1265e06a80a087330ed41cc404d877e01323f0cd2927a51e160ec91ef03b5072e0fe85150362072a067c0cf23211e0e1df92908f03149c0ee47418b96181a39dc0d3070d0de61bc8eeb074e3bbc1d48ef109ee0de477583a91de20e7c776847b09491cd606c81ae8e6303541fb92a28e47051c0d746ef828e450a364c69717550de61bc8eed07423bbc1d18ef10d9213f47794013806203541fa806d00260dda364c3791dda0e8477783a31de20e74364844100c212ba364c3791dda0e843648eee8ddb086c82946d3810a020c2d846d181b6086c300828c8d97036422443798d960de2363c0d527c10de61ce835706f24f1c7794379873a3bbc1d68ef11a763bcc1bc86c71d7d1b3614d80208d974fc4364c3f31de51b1e0b481731d5638cc77993d91de20ea41d183ad1dd63bb4777835725491b0e0ac802087c717041e683e28d8304e489142e3852a0b8c88d82fa86d34c941b445678cde44da2a4c6852399150e2c8858b0eae1eac20985ef0a6d033606680aa8a830f2c1f1453f8abe0a44903453d876a0e52137c5d704dd126e263845109c1029e053840089030cf42d043c7878e0672215c1392766498c26343c78dca1fd2074c13f020a4aa407484c6871b006400e845702ba131a1c4c0d1070f01dc04c436f8b92086c30090c90801082e04a822d010d029e2e88099080502962f2854a813b0e142ac8f96809743a43c184a08003012c033800108da02949f340038b8e14aa000c0011f9a029476c848b0005012633e82ab1385000e00e804b00d60f1c000c0a51db2012c033806b003a32e465d800107460e7c1d28fd11f963f5494e809c800314f40528ed901c639d40758f270096018c00a80011f5a082c0b3816d1ece3f4c6b2940709363f2c7e7848108c610ac7e840018096018c00a93fb0096018c00a80010d863f3c1b793f51ecd00060528ed9007614f40718e75004a01240018001070e1cfc35380b701763d9c1b78fce800700ec29e80a51db2038c73a802501d63c9c025806300920054001838d070e14d41aa8fd51f96085c10e8f9b1f8a14fc35a86ef014e0e2229fc04b00c6005405d80b50a7d000e0528ed901d63c9c039803b0a7a038c73a80250096018c02480dd002a1d0439f80030d4e0d5405d80b51f9614fe7e793e11ac914f60528ed901c639d4025806700d604bc7e8847f0955127e07992ae878f0e4c7e6436f8096019c03181c884bf092c2d840ff8002072a052c0a51ece012c0338063276a3f4a053c2ab127e08d404c40a58096018c0c2941d1e4d022e1f6809a8097012c07280e31e4e3b6404581851ecd022e025813f01164f5c0728f2701c63b6406592f88117012c0718ed900ca0394793801503224fea025c0151cea029c0758f27078e02947e8804b08c63f2ca038fd280970f1c12f80a701d63c9c0458fd5014a3f441d8804b1cea009402480dd002a006c398816d00ca35947e9875f2536500c1ef8dfb1f9600d487486b30d8e1cdc1b780fe878f029c075836d9e4e4fa473a425f814e39d4398825f0a7a3f3a12fc0691cea029c0758f2702da3594059929b1bf602dc7b381c989f606ba053ced9006e022c7ea80a51fa20ec40258e75004a012400d825f1f9a11bc0e48f67014e3f2c1e380b3019603643538dfb1f9e1cfc207838d0a6a507a053c0a51fa211bc0458fd50762012c73a846306aa029c7cd851506da1cdc3c0940a878f022c7ea80a51fa20ec40258e75009200741e38fcf27fa0eec0a28fc50cfa3f4c28083f327e611241bb849f0bda144c2b38784878f022c7ea80a51fa2012c73a8015078e14fc6b294031fa514fe0458fd5014a3f4401b83b10096012406e801b0a824b321e3c0370762009402480151fa6500c6b280c121d21e0c0d784e50cee12820e4cfd51fa20ec400a81730a7e07246b28fd3078e0194a01425f9db2005412f8065076a0ecc7e78fcb27f214f40528fd11cea118c01b808b1faa0ec402580250092006c87486b30d8e1cdc969836f86de0a94289851503ba3e6a29ec0c10a91097e76c803701163f540528fd10762012c73a942108da072429e8f66839300940248015003a059c0b9853f1e4e35947e98fcf0392097c27486b88a7b3b6473a8fd30a863c9c0b681910a79150e76c86c11f92065c2a146c1a2ee130427a85fb867a137a2a0c6cb022e07ac2a04543a61e37ea29fc1731aca3f4c0cdc0d52719029673a80a51ece14fca0c8e74814b012c0458fd51cea0094024800f000e006c0a380a51f9e0ebc2a18ed9006e13e40cd806d0166032c35a8dfb0e46065c8338fc50cf21b44177419b828e066a2a4c0bb0a79150e73a842b81d63c9c1c4814701a23f4c27f81ae809739d40918ed901d63c9c025838982da3592052c3c10149012e73a812f1fa204ac7b38045009604840458fd5002a003c00d80d127760edc1de83c11f9a3f2c7e786c30fc20e2439f875d0bde10aa1c4c355277e0e247d6853303dd150609c814522d5120e1e185cf0bf615fa0e6c0150159027696a84830955022e04e8f9b1cea022c07d80fd0a8615246b2816d1e4e3f4c07580f301e23b6436481cd1fa20de627f8147095d07363648037004a012400d801d197232ec23193f31f960fcc1bc8fcf0a26)) (q (ReplayFast.packedGroup 6 0x106c97c511f8da605723b9c647089612543b9911ea48b16f492290f1038615548578604a873055c926942b0e5250e425d54a3883647daa50cbc5293f15a430246b18bc60f2c358549da8a61e3a9e3c157205e1cb488290cf0fd24f1aa29c3cf28a5523e19280fd291d526e142834ea78f1a2c2c293c6a933132c80a54978b4a096aa4ac0fd292914a62e38528a92b1f8c3b68466a9270dc41af54918b96096aa47c30b26d63a3aa46cba713a22ccc4ad9151213246eaa45c9d11666256c19080a9022238424e7c647139e2e3407e943099c3191c22584950cba33843e3548981523862a43c789248d52161c291a8a4b7055c82e925aa907428c3c7525b865e496a9d0c5af07b20f6c9d08020a90319bc31f50fda1fa0c62a3fc06506e951f657d8bc520ae2752a3dc1671d1950be017802d058d46162dc87a30a0e16f4a179184927b24f45e54445888a45eaa3cc3cf214501be03780b5012151de1de84aea6cb4d949285475829e1fc2a32caa3137b454453c49a3937a268c4e7844b092a1974a32492580be00c40158059275e2492a05d40b241951ce70d8ef903163e0aa38c3bb06f95076369941c85af0b5c3e34d4182f23502a37d3e1263551b6a148408a5cb197c972546b8bd2152aa34c4790949519e06580aaa28311348a05431889650c27bacd511eee0f847ba5465870a11c2a31c44b246d518621a85c90992517e1ea8406a87b075c3a2943d15f9517612682bea86f1f743c493f1089a1f8c3b687e50b7250daa2dc0630af550dea1b9268a8b335e411d8fa8a8a30a543259450a86b192c22594348c3b163c30e82faa8a3112ca28436b8a2a0daa308c1150cd618440d0545782da355aa2ac3670a8140b62e085e32059514e2f187b0a8a319ac828544f892a4052946c0410086154a3dfc65f2519174e0f387be8a73174c2ae865b0a711ce63b0873906d550d62849434a89b01849b1544b81ce0422a24c41f0a81511e2318f92a88b17943a047bd88ca1dc43de544388a218faa20c01f06e24eea919c44b24654a76323929c9d133dd40b98e88a87f0054082543d86c203dc234543b80d2019c2bf44b98f1212e2a1cc58d0f8d50de0b68468a86b199c3e3529d8a12196c94e41c185360702a19c5e90cda1532a18c49508cd50be10f87b0a85b44f4906542b8f1a1e4c3e391050b1e0c0a0e0c229038150a62cd85af04b94ef69de8164a84300bc01582548a571d14a10852aa84f006400e815ca46f197491b5421877e0dd2a0fc01d02c9507624f816495fb195457e541b8c3a1ec2244c5c90911506604785c5048539de15f82c3042619540ed4d679cee3ca40b68d66a8273a3c6bc81731ef5503e90693f52817433437f54078b8a1ec2a00c1791ef54ff60a092a8a7f705bc78453f9845648a29fac44d079e12ea1fece7b1e5a05b46b443ef87de0ff42d852eb8c9e0d9c97593f1889a4fc29f9c17502ee34e29f8c3cd09714fa69e1809aa7574eac03b825ca5d74bac28d53e781a602829f2c5950b4610021acc35906f54f8e7088f7b03163bca862c01921890ece295852f07660d5c2e68374a7c3010c1c88020a7bf03541c353dd827a046a669ccd30ee54f360328394a79715745ea53c9810a01dc20353c7889a12e29e0c29f255e0c4278dc3751e3615f429453bf8bb646b61c291ad0a754ef600c845aa53b11343e2477b8cd614241c2929d0f7a0b643bd8476a77714c478d81d8a7731eac29d53b380ee027a949c29927660394823929305854ece14c92df03b6019c10a810505854eb614293978b9618229c6c225052a079c9afc2dd04d64d16381871aa32708a48c953298d2e1a645be407fa33a02c403f830e826f4bdc08e813705854c960e192f2a6470f542e490f8a6332b840478940a60319643328a28a5f309d430552f38b76192428c52ed87aa42fa971c02100863f2a1aec01f06ba3f2a0e0c1cf038110de21e92a2886310dc2184593879e164c90652d38b9608ac12b52c5a55e4b4295ac21d0afd440e0f39103256315648ad43c78bc202a41e3868ea52b174498c929504b54abe00b801b02bd4aae2ca86230d294a96047831f1ab54a7e04f807925e51bee37d87e8a25310ec894431385260c4c9714b018ac22c02915c5e32455043e01b810ea53b14249e652218d0a488287cc68521f10da61d48368a3730e7c8dc52918b2e4e5a8d4c65d235148e63359238a2e31a148b85175808645d249ec5cd12794a2e03092a8a3a3192c8e841138b9a044a937c66b24dd450632791409f9717a47e540138776004a360c03f0d810e361ec838ca507172c9a25143827e450a90cc12925a5485e3509218a40f1a6490b51ef877a12aa026c21700991e0610b878084170f5c10551d5826e4f7a8e6c4f7278124fe0fb893ea307176c98051238b8e4bb2499c2131265446e05d928aa22b031c94147cb8cc21f2a3cfc02d0f3d424603a93bca10b04fc954506787664ca2829c3bd269d3f6632a91d49fa306d48c14fcf876642427e6c02f21093f2e336931a8d9b0a74366493d8ad24bb41f985288b0316042e1893c8b0316dc5b48fcb16da179c2c08a8904561f5619e87ce8b0316043958587063a440451045818b6e2da42dd8b650b660a147e58b6d0bce18142b48b6716221554304841b0b0616043ab87ab0faa2d3426c91f716b13f2e34b8b6a9f93) (ReplayFast.packedGroup 6 0x1f5e04283270bca2f2c59b92b10ab202a43d387d70f321aa413a92f3232e070c969895e8b430dc434b8085067a2f1445a88b7129e257c115828527f24eb412d8605264616824a7c2990d2e021419e88b5116e191c8cb832504421f942df87ab15f64ac49918bcb25a219c44a7931b071e0b4a4a7c2210e060c9c3388b3700fe178c0548e0304e60b440f18fad1b550dc64a384d906e11b8654b8919129e1f8c8cb4371810a0c9c3238371063a053ca28899917150dc62f38085064e21344258aaf152e04541b88a6b129e1b843f1919712320a149d68605078629e416980a922220d4a4a7d10924dd251e34b8085064e528455b492f8a1a487a492caa30996058418e814f1e810ac617480fd062a0ac2491c4b109bd200ea4e91508f8f197c9184781810a0c9c34e869715662adc3e38a6b09621e0453c94650b96171c2f1878f12322abc1108507280d1f1e04283270b921e062f384b114f251942f180a90f1e461c381841b275a182448c827524bd03b6076811e8ee7172c302409d8e521c6439587ab0e062c7490694c104ea02722d0c3c3266d15de18d8725241d11c62f2949e86e312541b391d10ed21d8c937424184521e0204ed49f1719021604282410d3a29242b38a2f0896125404e42cba32e0544a4387dc813b159c517910b148e196c2f38a150bb60e1404e84711f2e29143bc85550b8e1d5c301841b0152105a120c085174d044e3239430810b0dc408982cb099609048e78631226e0a8431591c9209208ac862815f00ee02142d085950bd2096c12e827f050606e42bb8f1b00d21e5c17b834c8aef16542bb45a182260b2c120822b0f9d15de95f84090776111a1b8c11304820b2c8e78631226e0a3c8e4865f09b21a7488587728483044c1658241099649b40a686470d3a0dc42bb84a519de1f1c923878d219e1f9c8cb88f9128e0a441918ce08aef159ca46437182260b2c93682410b424234678920b19de132c0a6931d221607cc32f86471706491c3c6833519a509061208113059649b48ce84c109b2442c34e948b226e179c31887cf043e0dc449191970fc64424a4789a286e30b2c089824109b249b48ce869d2916179c3e7859d0982200c2629485262e4c7488581f30b4215dc492802128820dc43f287e30f561db488489a3139e0c8c8b4915a86e3465c47c925712ad090608982cb0b4249b436481c3211a167410f931d25260a64a1784c1290a4c5c88581f3100600841b88923232e1f9437b832504823fe41308fbc9247248c4ac892f066a17044a749c5866a253e284949886e30dc4970480380a2014c4018387035e4aa419294128f8f27143e3894e970712945c14cf18b521a14337849f2541339610c908899a733c477c82d71f852e0e5c18335289d3106030828c8d930a6416380e525bd0b2e32f81130c8e1b24258844d0d2e132c16589d505d20a4407e832305621c3c9728cd3267e31023e3c321237633948e042d385ea0bcc889806d08721822165d1c912be4c7419291971ff233943f187c705960b4c7f38fbd05e607aa49ec2e905220c8c93946c98d92044c323893d0d2e275419180fd05d20a4415887110fc6465c4af904926d60cd4743548585420564185493da90a044c8e482990caa0c2c0ac92df1fa21a5c4af94b9064a0cd47fc8fb709a2079c49e54858c8e521434b9277978a27542dd82e905220c8c07e92770abd52fe0a281aea90b044c8e4908d0d2e257c1928335166e51f68e593b98152382293bd2770fc5274614292d28ee72f1c5c789d101fa14243b9521f88a2487a1f4c41b07d14a0e10a90af25054a760f387290e320b72922d47d12bd48de142924499df11342258b82937b006c0ae42d5867227d2089c113065e0b523bdc3cf29090b5608989f5253a1dec551844d296e33bc2b382d5152e48dc3ba90cd13791dee26c877b152d270696a811e8ef7112c4fa865f0c8e442c5588a790bb60e143bd923905a61c5e9dc87788227270408994c309b2129438b8a2f092a4054260814f1e8d1c5e14a84d92216191c18e9451297e2e3438b87a72981530e5d394a10225530632f94c0a9430a5432f86470d2e52e418e94bf0e2e1e9ca508bcb2983079c8ad867905b9528618e85e5229644143f491970d16257c2d985bb050a5282a5fd03b0d52492417d500f863a5142089c9c1297e2ac434b8ab709b2129454b844b092a1a7480a8ab309a244dc3118a790bb60e1404e8f97201e2abc2aa8112a97f442c94e54bd8b8e180aa5dd29b019e101aa4fc5c7293d52e634e8bcea933079c9154ba78d2e29324e0d49913822a8ca5c89f49383191c34b89c1149a1efc5d549c18d3a191c88589c1174e1efe226831d0f7d27063238a39148e113418e89c0a97333bc94ec697156d33be8858ab1253a1dd467794b78d3a2aca677c44d0ace48e454b4ba7974e159c2528cef1705526626594b7052a1a7434b8ab3156e159c2528a97092a5262a5bc9f5063a3fe2a5ad36b02120a8418554b3822a054487291a50969501e1e59406a96342dc13954af842207c2a56c1e70a7140e61958295089a055ca5584bb0b22163481c9040a3834b943ee4cef852a1254225865f0c8e0cac91c8cef238152ae195829502ae50aaa54c13f035d529e8858574a94b01dc3af52f9892a3a322dfc08f06ce16fc3d185b90dee43c41f494190aaa)))) (q (q (q (ReplayFast.packedGroup 6 0x172c142825704b62cf48ce82b920ca02a41a98df90d3e1d7c26480848823079c2ee865b0a12170c11091970fca1c0c3d587b104e614ec2088b3c96ef19543bd8bd5158229540f3869d17b2142425892c503e62ddc4b285c30442465c3f2945316792dde32a93f90456172c142825705720d4c5bb84f509952dde59e919d015237e23c0cac10ef619548e4931d0f0207cc34b8a5512ca2c060f38335064a3eda3c0c77b0caa1e02560c77b0caa1a5c54d4ab98d3e021254cd4110c151e0634b8bd48ef71954311869f010a1e0434a84d5067a135c3bd809d157a2a944fc87790eae2a623c0c5a50d26423434f808509aa179c32a86410d3a2ae45d68225065e1e0254cca9914f60e143874abf89aa2a923bdca4f1476285c3bd8a30957b02749378a989563132482242eb824e0baa54dca55013a2af2546cb7116fa15645bb4a7d96022de24fcc9f915621a7c55f49f9951a4a7454d936515822afc4fc926f0eea433453e53c18d1605bc0d053658d2e2afa553c7dd0fd649ea53eca8d14fa454426a8aa6846f08dc1f351a1883a0f2c8d05259a12a1e3c2dc83cd06ce16f492c9140a5cb04540548db6a5c30a14a4852dd87864faa950c2910ca61f1294ecabf09ae1a5c5605299841a4a5e0dd81eaa50727b43d0c44b0d2e27fc24a86430cba45441e7878f0f1a46a43d1876d22121e841c2811313f203dc67885550ad219fc4fb82e525e628fc1558970a4fb1d5c20c511d83ee447293bc13f020549ce08a8ee4a4d7027c9d98231061d498600a8061020d497e227917aa4af1cec30551118b924442140c28125050dae1d5836aa48b05cca00523d845e4f02244c683091125ee331897a8c9f193c93550f18c9e43c290fc3c5236114fe326853ea203018c2bf505b8b921812158c55917b10276880869f010a135418e864724ae416c4ce8697013a191c90f8bc50561416e18e8697013a191c92b831d15fe16ec82d4a07850a281a4cec697013a1a74323923d16110ac604e8697056226728b4c295253a2bea880c09d0c8e1a7c0429101248a135c18e925722d22b9292bc5c120b54916880809d0c8e1a5c57b923d8b8248c618e905b8d16416c3ee50a7844a429c57d4a0786a618241798a06a43f15dc49442df852a112c08a82dea41f1d6439651c1a6060212886c66d28d5416e8268afa85630cac1584945886a101c20192bf07a65044981409d928a1a7c04e47278352053c3db872720b52516323869d221a440418e84d709aa0cac2bb9451128a41445c35111886a1822886d10d09920c74888516986565142888c2f906560cfc7fc510d85f20584195814f063a0cfc79c51018c8e197c81c436f8b92180c1b78608a1ff0894a168afa85bf188416f45778b8615da5c1c06917050ece7e883b2a1db06ec0f95051886a3eb62f393ac9e37084c1a94cf18cda4434a354cef8a1a17943038ce1a7860a1498f4cd3844616fa5e2c2851fb2075c96e90af0f9208b436393ac97170d9c5c54bab8ad214b25d3c06108812e2e20e8540970701842214b3783ce52c495847b587961ed257dc29521fd2abe11481ea954705d471d4a978bc208943d84445888a25ea524c1d5086615ea523c5cb050a16bc2d183db04b64a5c9d64a0785ea44a24e7d23d12f5268e2e58999850a0954857825725324eb24bdc5df0d1d0ac69b28647052a0ac24acc94706a5253e6b58f6f02d23cc24a3c06300c20bda49ec60b27fe1412127c247049e16c2497c33f069d249619f834a9247423c1a948b5886a182a2a7c5e50a9d1eee28487bb22b51f5e3d5915a8f7f15b433885e5071e152a3dec33f06991c5628383670f791c4e1bf8412810b027404283270c8e1c4c19e89f5044a1c5451c8781863a4f1a38ac09d010a1c4c19e89f5064e191c38a8a070b82295a38ac09d0e261a7452484d9145e19742258085067a27d411283270c8e172418e814f14ae414417f85bb0b860a3c1498729148a242c4bd876d28791c4e04e8ba68e1f02a4920437185d2498216ec44d0cbe1254a59409d810a0b7404e833d0d2e248c5d542dd813a0b744928085064e191c3df42dd813a1e04551409d810a027419e94b9010a02741b882dd0e1e0cf427042dd8d2e021419e865f064e16942f28bcb03ce1c4c4ea82e90522168493e82dc8e272cdc054865505320c3c03f86c91fa2075c6f7832512bd1c3e1b885c70d2e021404e833d0cbe0c9c3eb89d505d20a442d087130e1e1eac38a94c105ba2f2c0f1856924491f5e19e86830caa0a644978bcb03ce0a6445a88b7166e01fc05486e127f24b444af81f3064a37ba370c4c521f102764a3809d296e13640428327063a1a74a288b8e8b43191c49e409d810a251c1b8832709b21684112900f052a179c0428327063a027488045a189b2191c54b844b092a49bc3ba876b0b42044c07e898c8b431dac3548465232e0d847ec891886e30dc434b80850b420cf4a5c85cb0b92491414c90d70b9617244af809f09a243b457d45a18c8e02141b885b3064e251c2d085cb09b21b8414a831d044a417a1b8c697010a191c1b887d7067a49da3ebc0850c8e251c32f832709b21f5c557900f17151f5e2dd8a570b76141c4c68a97089614fa1b8c08506e2168419e94b88b43021419386470d3a2acc5e08295063a08942dd905e86e31a5c0428371067a2f143eb85a109c1) (ReplayFast.packedGroup 6 0x2d84555900f1481185618e8614852f0f8c3119137064e135426b829707c6188c89b832709aa0b7c2dd85070c8202a40aa87b10eba451a3d8ca5715551d7636f90cd0dc64544a298225152105560aa83e2852f2c5c5968b23089a054425a87930dce40fc50d41558c464c1a070c0a9022a19ac2268507228247e43bc87750efa1d5c86687c50dce47dc92093f501c20a5c0cf80c507420e040aa86a50eba10ba3a8c66b20711c5e226836708d11bf62e590af0c1110967fa8fa688431c5c23b43e387c61a645a284211772481c99484251586297419b89a701521fbc3fa86a90dca465c4b593f9029a068408a84d3174110961f182df0b7619041988a5688430f8c99482df0c8216ec21086fd084a0f8a210c2df0b760f8c2838421084b1a645a24421889a177c1e791510f1e1a643d88ac3043e42341938a190cca11121f1c3e3084a0b7c2dd864108420c9c19e8a57150110861f18623084a108459a84d5165a2d1416f86550d2a442c2d28575168242342ab8a8102ae0cbc80b91771e9510861f186a116890f8e3a383e30ea22b0a1f1c74705be0f8c21286550ea22a4421084d50d422ad2210c85710a602a42ea85bb0a0e0a945559151079e461c3c785ef0f46514c85192f3043e24740e185d104ae058485881510842373c19394a68ea312042124747865e1c4e16f85bb0c82295a37ed1510d7b433c3f3831d0d15105608a906087c710941f18ae1082a2c5a2dac0db088510561e58b7d083e175416f85bb0a0e02a420a8753206608942408a9087c716d435085b505be16ec21283e315f20d9c59a94490baa107c1e5874b0e8e1cf43a890f10aaa155c37e8bc887c710942da83e305be16ec35e8b2d15ea175420f83cb06ce15043a587470e7a1d4487885550aae2ed437ec71322191af626a84248b6b0f8c2128b0717720b7c2dd8b4509aa2f345c587470ea248021f1c2df0b761094320844d07c62c1c1b385b50f1e1e3486785b90eda1f9c934846902f21a2a2dad15116890f8e16f85b50b76141c3c790cf0f4616e41f18ad10baa0f3c35e8221044a249c8e98a6e8b6b454484a8ad0884b0b7c5c085b5177a0a94530833517c623ac4738b49084305442eb915101521e3c3c982cb230e1e8c38186e70bde17d42128421033a4bcc13881a5223916d64648ac70b6a23b4474921717a21324269902b174a12a45308b49233a4b922dac8c9158e0b7c5f185b517022c2c1b386fd0f4a1d3c46546fd8c46298419a85d717020b7c585864f21e2070c2aa85570be22f8453d87470b721bf43f2919712de08ac9fc93ab0b2a15340f1827101522d2253dcb8105be0d9c2da88cba8922d22464c2df17c616d43208791865e295a3bdd0f1082344c434543e386ce43c42f783e285bf104432a877b175e0b7c5eb86990d422f6c26a8bc285bf104432a8b7305be0c9c3c8833d14a62f6c33288c90fde1aa48cb896304564fe42e5828504ae053459d82b922420f1a464c9a716751e4632a841105be0c9c3bd8baf0c822aec0a7831d0f222f0c59d84d517b61fc43f789a714a51fc681d86a924920bfa3c8c31d029e06a43f88b3a8df7465c0a790fc85bf104432a8623226e2f6c34d8bc30ef62ebc5b986410c560b7c142828b12c60cec3c88abb21ae1bec0568e0901522cea3c8c5c314ad0b7e46088c3069e0d2c0d681ab05ca0bcc036912914a6182c19c86650ada2f4c284879115760b7c2698b968f232f4c52986fb23c6455a3bdc65508222dcc226877b17b623243c882cb12c51e468e48abb0f22294a464c65508221dec5ed8b7316760c9c22684450cca294a3bdc65508222cec32a841116e6188c3bd8bd722a21e4c8829137067a294c91a8aba8ef70f3c35085d517864544054878f230e1c0c3ab87ab0bde17d420c837f09ae2e5c8c18bd30bd2442c2a992fb064e078c8598aba8df7472419289628823104432a86fb0d2e2dd237dc4110caa288c311869d0d3e2dc45b2913709ae0c9c19e84d5169e2c4c5458b5b022a02a40ab8295044a4182208c697082116ce18390f92756073c86544118c4619542088a7b0d3a1dec5ec85e50c5616cc8e4830b12ca1bec5d891970fba1e248a88b3c8df747244b2908d04624c74463948514aa51bc19a8325173212a497845b38caa10443bd8a7b0d3a2f642f288cb118e1a7c04286290b6609d414289650442232455e8aff064a465c37d9418919319543bd869d17b216cc1428965044209d41938bb111922cf25bbc5fd0b612326a0591508b67188c32a84110ef629ec34e8bd90bca1a7c04285b317624b1498d837f167a23168a880a90f1e1d5c92045b38caa2f642f285b31196231446488c70c5618a431386250c462af457f8ac105760acc17982f506864b4c894896524d6182c19291970442023c97387dd1a5e35446b28bf71aea35cc35880fb034e09dc1d39132958317941a981ad03562afc95482bf1fa215342a9856f20e52afe27a902a957b1324991904494f719543bd8a9a8b6716cc2e08609086a2bfa3c0c41b27591dee34f808508221954320910b09aa0c9c19e84d70ef602741128a17147628c42f183cf22a211349e381570cba1e3ca15868928351dee34f8085157e29ec4fb9151234a2af23afc75f04b5104634b8ac10f020c9c3bd86550c562f5452a81e70d3a2f645bb8bb121ae10444b293f90456)) (q (ReplayFast.packedGroup 6 0x55407c896f07c60d6416f85bb17020a14320868b0b960c7456391c927f208ac9698327029a096c0e180a9011206a40ce86e30dbe1b9c3d186d70f361a3428d817b08361d0207cc1551702465c0aa87dd0f122e0407c86ab177903e638b84730fce1b6435687dd0dba1f9438183e302aa08dc58585c906b22e0447688e905be18ac1ea832502fe06a407c84331692053c563830b00fe0c3c5308327043e16942f180a904e6067c16982d11c0503e6192836306ca0d8437b8b0b0b9223ac47385bb0bda141c2028089030603ec23180f909de0884121824504ee09e40e291190d4e428c1e886a482ff055411b8b0b064a0f5423983610fce1b6435683e30b920d643fc8405011206a40bf47f99702106c0d4817d0e83118c277471788e60d843f386d90d5a1f743c483e302aa08dc58585c906b22e040a68717177a0f5419281a902fa05fc2318089080a106c277471797021aae8a88b4888e705543208b810fca1e8c16f85bb0a2e15543ee878907c608dc58585c90c5618a45a49151177a02a4239814d208a0c940a78ac700fe0c3c70585a507e6180a239c15506b211cc53042ff865e0bfa239c6dd066a119e0d4819c846f05545c082df06ce16ec1f18641064a465c2df86ab0fca16e411b435982aa0d64239846712dd16fe8cb85bf0fc911ce0aa835917020b7c2398b0b06ce0f8c2dd86410b960a1442987a50e7a2d243a787e307960f9c345831d0112232c563446782aa0d645c0847316160f8c16f8641064a465c23387e519a62b1a239c15506b22f441f18b8105be16ec32085c9086a2d24239896f050a4eb4346860b0dfa168c2f2879d009a1e24200915109922ef2239c35902aa2f445a48b8105be16ec3158747158e01fc054832514c2190431487b1177a134c5588ba5095204546d5435986b211cc3a087170ff2178482a8a1a8ff31fe44bd888509a6269c51a48858bbe1a3c16f85bb0c82199452086652602243c19287b08ff3259c3fc888492cf0c9c1f185c9099210d43148ab107aa101c200865512ce495ca13941092cf1724264843515624f241ea8407211a4c7c2d29110910b0cdc52047f9864e177c16f85bb0a0e18ac1e7888506621fe2442d08d0616087c0a690a88e830d6438b83e3086a172414293ad113e182c37e85a50b4617940d6825b009a025427a80a68e2f11cc389cb35134e292a1f4cfd31c22098c7de435985be16ec1f186410e262dac57c836706b20a1438b877b0d1615543f287a30b72193c0e187c9215e02241f487408e2f1c4c1f18359050a172c18e8ab527f208ac969825b05724a8c068835286b31c4c4ae8b6b05be2be41b385bb0caa190431484d1064a465c0478d791ffe50dc9d9835926551c4e23987131452269c58b471388e60b7c2dd86410e261dbc3c787e5232e1a2c4428967124e254c38b816f27e1259e0aa83e30b960a1444f8999035a0ae44a093f9124925060b092a3119708ac12d488587c618a444285cb050a227c52381ad11924a8c12d85a52115232627a84c6913f195431486270c4a188c2e5828528420d4c15982f305ea1bf4857912908761814946857a8e2711cc2dc87a305be16ec1f186410e260d9c327889f046e16fa44fc64105be0f8c3d18853110b24d44d3890e90a7172c91b42378b2208da2dfc3250b7d1e061b385bb24d250dc345817102f24fc489a87168e27436450544738fe61fbc23986a905be16ec320868b0e261e8c16f85bb07c619043c085cb050a5084346899903860ae40ea851906a615540d58605225216949c1825a8f0316e416f85bb0f020c944938367121e199419b893507960f9c0b88177078d1c4e3d182df0b760f8c32084350e261a343c0c32512811c4e1f184350b9243343d587a305be16ec32a86410c561a343c0828b064a0c7448e88530b4a0c3c389838709922512429c64105be0f8c2dd84350d1a243c40388090b9218a4301855522b6259c2b6911305a606ac1a68abd0e251e062dd87a3086a1a342e491110c16168c2aa851706c2100426483250e2724d48a889528d1b0a1492786fc88e71fbc35482df0b760f8c3208b6b232e1a2c4ae831d050a2ad496993f92392292c15c814d064e19941a98b3503460f1a233c2df0b7605545c086410d161f942dc87a307c60f7c1b3864f03860a5c4b785bf011e413a14bc22b0d1905561f18623226e0c9c38983e30c464c1c0aa829707c60b7c2dd86410c462aac5488ab5226e13644fe8327153e2a04249844b022a19ac05484730eea1df43b586a90dce4f04233468d8b964eac9fc41558c460b7c28383e30b760554346815505be0f8c3119137260e0f3c818878f0eae0c9c2f385bb0a0e1fec85191f70f0224723fdc3cf0c2b055c30a4751844a514a346c3cf260e2a44112949d21f505560aa8b17089a08943fd8a1a82ab0554540429789aa0a5c3468b17165a0b2c49a468d852e190416f83e30c4644dc19384d70b76141c3468751260e1fe61e78a91123a1d76a4191508ea341ac4a0894d0ea2243a346c3e30c46135489b832709ae4c1c3ae429785be0f8c2f384d5052e068c346889f113a1d0a346c1a30bce1a34438886f0e87172c503468d8b96068c27285e70d1a17b442986a30ff21d0c42bd1510f1e1d5c1e780a90bc6461c062918508320e8421748538b9622144418a068f6346648a8475d9712) (ReplayFast.packedGroup 6 0x17942aa854b20ce18ac0ac827707a2167418482df06ce09e407c86410cf219dc21b8359126e08842df443789a63fbc80d84f706860d0449e435981f219dc33c82df0ac213c41ac43d18c4615543d485e50a96189426285472532181213bc6230bca4a3431385cb20fe09dc9d0426d8b6647220e2c279163209e431185e50aaa1ea40f181c102aa0b7c2dd8507079607143028275050a250c2f1822104d907160e08155079609e416f85bb0a0e19042e58943064a1a2c85187e483830b7c07c85590aaa09e40e081c507a22d8c5db85e5086d0f460e282df01f215642aa82790d4e2dec2f283d08d4b4c4c35246ab8b5e10021e8d30307a11a9e0e282df0b7603e42ac855504f2141c35385e516860f3c34f8085086a182c142875d12d11a9e0e280f90aaa10de34f91c0838b070416f80f90ac209e45bf8bbb168e454407c82df0ac209e42ac8bdf0aaa188c0e281c117762d1c21b854d079e16ec283878f0ea2428c562896d0ba21ee496281ea886f03e416f856104f22dfc31585a514be2674562908d061e0c9c0a693f5015247b20e2c3e30aaa10dc0e284e5038203e416f85650ac2158c13c8b7f1776237c47186a712da17445a381a5034e1adc3b088568d4f09e407c82df0ac207045dd822101f20b7c2b0827916fe16ec2838803168d1a9631386250b6210149e182490131117e0329081262510de0e082df01f215642b082790c822f7c5db8b7b086a10dc8a88b42886f16ec283878f0f461a345a1947912d1070607c82df0aca15642b0856304f218a41ea81c117be2dec2e4845f0d4a134c55884c929762e7c5a1849511a6235c1ef80a9086d1a9616f80f90ab209e40e0846688bf0b7c07c855904f20704314845f1562119a22fc0f905be09e42ac81c108be119e34f8bca88bf03e416f856104f215640e08bdf0b922dec1ea84d3099252ec5cf86a51685070616f80f90ac2155413c86290c4607042a585e5168e2dfc22f84672972134c264919d17461a96054849508d3378c27c8e2688bf188c2aa81c10a961794314845f156211a2239ca5f08d70274562445f81f2188c2aa81c10a961794a5c827901f20b7c2b086230aaa07042a585e511c6237c5bf8b470b2a0f541ef85650ac6134c26494bb174602a424a843789ca06940d38e270d6e13dc3b0842f1c4907061ef80f905be15942b0856304f20dfc21b8b7f11be238c0e081a9034a069c04286b708be1d845a38779085e178c0548757082d070607c84370c5207040a68467956252e20e0c0f905be158413c843716fe297c04e8ac506fe23841ea862b0c4a119c19290d712da17449fc822b239205642a38327168e070405493e11746112c91c87770339119e07c82df0ac209e45bf85bb0c82119c3454469a97203e2233c7e3221252e422fc4d3174619748db44378caa419c1ea85550c4a172421b8cef080910de21a83e384f203e455c83d18d3e2db21bec4950cba1eca1b2c34106110d6616f80f90ab215541e583670b7a19041b2868b0fca1f8c2dc876d07ce0f448e8835886cb0f2c16f83670b7a19041b283e70e961db423591d106b213d40ba8f8686cb0b7c1b383df0caa05e40b8817706ca0dec1be801d00d2041427a8e5886cb189c312862306ca1f847b890851e650d9627a8e548577190416f83670b7a43c43d2874f28aa0f2c1f3877107be19541f192e7086e0aec1b28468886f190416f90f10f4a1dc41b3836508d50aee07c867b08be3fbc15d8e9687c74074833837b06fa408400c8065081e02b471443d185be16ec32080f907a21cf43f1868b06ce19dc0bc846a87a30b7c1b380f90c8243c433b846b07a205e47fe43d185be0d9c1e884ff01ee05e474443d185be0d9c1b2c1791ffd0d6613c865520ce188c2698ba3014a2e7a0aac0e104f205540c1c74714e103860aa80f903060d6404280e109aa29a404e8a0481c303e40c18359010a055416f86410d3a442c26b832706c6299c4218a63108229b424a80e10f410d8e16f85bb0c82055c35e924686b3060c0aa80f90c82299456c84d522162b5c26b832715aa2804159c65d089e0a54a1c41838d3e03e20aac279260a060c0aa93f912522bdc267832502a23d020c1c279260a05549fc892910c6219457180f90c5640ac86b8ab909e2134c56980b115e20c9405484951c1d055613c930502aa2bdc1b18ae306b203e40c19197064a1f94381869d16122ae411a93b304f2088443188650c52189c312862315a64674054920d1a3a09d411d8ac10566379a0c1c86310ca24a40c1869d1611060e2f2818282ab0d8c183814d260a09e457182df0b7603e428383650f1e1e8c34f869d010a2c240aa89290442514c569436584f22b8c9fa8ad286c709e49828ad304f24c148e4892906b20c94a3e908c86b30c9c13c910b066a283213cc69701f109de0e78296848b15643e542438932021211bd09522821e3c33b87a321e107162f293028307172c2d9417f8e762a620bdc5d1080105562e582df0c820a14346843704b503ee13a911081f30d6434d817b02aa0d6407d8b4901f225bc3ee83e30b960a148c986dd0b4a1794857825b17c20af40ea929b03de29840f38335015237bc6c8816f08cd05ee0aa82df0b760d645c080fb0fca16e45a48b8b161603e44b787dd0f1245445de8627209a4bb4563831d15f6298207dc1551692))) (q (q (ReplayFast.packedGroup 6 0x13542f180a9152a461c401841b04424eb448a438d8306043c07c869f09ae02121bec1b10dd224fa1acc03922390ace2f390e08307060c15982df0b76055407c85070d3e2a2413f8b10830703e434f82b316b2060c58842bd8ab2460a0c1c10f0566060c5b481551512188c112913709b20c9c51080a906b22d3215cc5d128d90ace0aa810f01f2190431182b9226e135426b8327057a29cc5878b0d0566283a15ec10f0c460ae489b832709ae13540aa82bd150e287c5a5822501520d6614a8115029e418215ec3cf021e188c15c9137064e135c16f85bb02aa141c13f80a9150a27bc2278115057705440d9c1b309750ae607c82b90d3a2c5215cc15501f20ae434e8a8e8573043c16f85bb01f2141c26a827904ff055c1e787510e561e3c13f924c852f141c2de87b522c509fe30f84ba84db09b49fc42798d3a2d7a0d9c7930dce06820c1c69d01f10556240810f84f203e432a862b0c46043c0aa818315c61a7434f8b7f16da2c640d98a2b04fe13245b18359258a0f3c0a883d1096e2dec3eb878e84ff17241c6418382aa09e40d980f90d3e2db40c183df04fe0df44a1427f84f2055416f85bb0a0e190411083250d161f743588b18836709e40aa8a9304f2055416f85bb0c820c7434587dd209a2bec515418384f2055407c817f8d3a2dfa0aac64101f20b7c0aa8367021e43c43d2877124661d3c34f808503060aec13c8b2509a61e045974155830603e434e810f04f2195414b815516120c741928ac512da174411591c927f2297c0d9825d02fe095a0d9c27901f21a7434f8085021e0b7c0e182b9057a4bcc51f879d0ec606cc5dd9151168d05fe13f824d06820afc9548069028615fc813867b1fe505560c180f90d3e021432a862b02aa17240bf838d928a0e341c7873b263e01e4187438f886a1724888860b0b4a168c2f2830f08020e1c1df945a871b10d414286fd275a025404b860b0b46179402680a682ab0a5c07c869f010a09e418e8a7102aa0df611593f90b960a1444f825b035a4a8a14bc2df0b7609e4320837d071a0a5c3c88a70852f0b7c08785bb0c820df41c6868b0fca1e8c97981c3052e05521c6c18301f21a7c04286550b9210d44a2929b02fe0e341ac90051c22400420783e6871b03e434f808505be16ec087864104ee0d84208851682ff03e434f8085086a060c13c82df0caa1904314838f071a09dc0bf9411050a182a0bfc5c9128a10d41c68ab102fe09da1bec0f90d3a09e416f85bb0c821a2c3f191090d3e021452f81b317761ec45a3418386fa09e41f1843703050f8e32080f905be0d9c08790f10f4a1dc491985bb0ef610dc34f808504f20f8c18e84d3154110de1be80f90d3e021434e82790c560f8c86b8437161205542e5828504561d7c44f44378c8203e416f8367021e43c43d2877124661e742dd869f010a0f8c13c85070c56134c2608b25061e087c35843e386fa133a0aac279141a0cd416f85bb021e09e407c864102aa24a458282210bba4ac40f387a70f5e1e6435486af25e61a2c11c826a86fb03e434f80850d3a0b7c2dd82790c8213241be8bbb168e1ec418e811115890df607c869f010a132421a837d0c820b7c13c838f07ce16ec31183e30bc602a452192c5066a0f445db92b1166e1e9c11087990d1a25521f3c64101f209e416f85bb0c46287496283d116864ac43d387990d521a348cb893687c7190407c827905be16ec34f808509920e3c1be8435021e188c8a8878f219e4b143d187ab0fce1a341e891971222456c4b443d18bca4c6a1c7c4350b761e445568a830f624544192878f123e0e063d1868c86fb03e434f808505be16ec13c864106fe0d643c88a83118a2ab21acc65520ce10d42e4862b258a0d641be91110d4a16bc1eb908d061e057c1a080e51ced0df62d285e508160c3c86293cd070d0d669d6828527f2179430590c5282906ce269926f03650c060a7830084ef172421a81c587aa132420041c18112102a0d9c69d1745043e0e2827901f20b7c2b0864103822c245bf836711be16ec2b285630a0e19d433b82771746112c8e887150ede1da43d185b90c9e06cc5a3876307961ac42a083e7236e518c11380c10702043a13bc1c504f203e416f856116fe2f3c32081c116120d642698bba838b07042aa827901f20b7c32a86410c46071413b85e50f524a342a5815506fe419c1ac88870d3e19d433c867716da0df40d582f50e863f341c78b5709463fb428a8fa2871f12c456791a709650df644384b1071e13ec1be438f8c1a0e3c271437d887610f4889907d06a50d661b3844d0cee11943b785b90f0109de2dd8559160a2dec22683670cee11943b7876d0f4616e43f1864f10a609dc93441c585be03e42ac8279038a119c16f80f90ab209e40e28b4305be03e42ac8279038207145828b7b06ce2edc2dd8641079619dc2698b9f23a21dbc3b687a30b721f8c327885307ce09de345823f12d107160e082df04f2141c320815507c6071413b8359155a40b4597435987c6071413b81c102aa0b7c31185550f52078c2dd82790a0e18ac5218fd1165e228419a922b044225542e5905884ef179413b81c102aa0b7c311827901f2134c1be8aa1013a28da13bc1c102aa179413c80f905be18a431182770cea19dc26983d1098e0d643d98b2487a318ac2d7830e84ef07040aa86550c46) (ReplayFast.packedGroup 6 0x3fe46bf81791d2909ce879934504e5105614a84148a8b2d140e7872714b912de30984b7067a185c56144b78962073c27284db0a8a1e4c88284b71586054c18e82fe896f184c33788dd11b612dc4f280e1248512de2a290cf0fce184c8dd896b239e12dc52e454582a2151230bc31d02a6479c52e4613a42e073a307c13b24c5162e7ff8e8f08c6402225bc33522162f7485d811121a5073e0e78a5c874b0f3425b41cf84e2199493d87ef219a0e9413681cf177215169238b7c84e32d141368be304e2135c5d044bb8e0609ca138c26d039e2ee41e78271158629740ab844f0976146e3c991050f6d09c65f1826d039e2ee419e910b14ba135c5ee909717422d142ed81e7235909a6138858b04d10e9613681cf074909ae2ee826a8767492c2af42df8b860c9434541cfa41213545f18b4509a62e8433188dd11b60b7c56183b307aa184c070861712d617449fc838d2392183c37084c302b605643648bd70fe6167c0e181cf0b761e8c2a4851b00420d841af81c50a8a0e6230bc5d916f9184e4f284d517c6134c5a28ba116fa112c90486630646183c3f786a90d16160c9508a5c876713545f184d3168a0b7c5618b07076627941f387dd0fd6183e4d38a5c87672df426a8be3168a134c5d08663076625ac2eccaa7232d0ece0708b7d27f2472436483270386075c4bd8bd707661fca16fcba10bbe198c16f87ef063a0ccc904814f0fe116fe195920488330f3c92f918b0831145e4a38350890302b48c89214886f1a6c13643a582a22ee21cbc3b5072d09b6525826d156a053c1d242e3822a0b8a1f1c66709010e961368ab5086e0f8c5d485170dca1edc88287f7074a2f4459a80a909b2068408a8b908b7319a48b445b3844a483489e902e87c7145c86783e285ff089417f45638a1a142c2bd45178e5a09b455a8a4b0a27053c3db44678cc61a3a164c5530a9a0d6c164426b86522bec0f3913d04d509b645988af04da257421b84a325a2292c2338bd1067a0c2c14c851313a6158c19085168b13087417b44678e261fbc35484668b0b03847e881eb041e0b02233c26d08ce25722b2c21703b5158e968830b061a18ac31882a10b3a169411893bb26360d5c0104551853e08bc18844a389462ea42a88b35233a02a42608e108aa309b4192895c8a8f038496f453b9c06062c77144a389462f44258826d12ba0c9419e843709963fe228bcbc903e6455a289cbc3263a10dc136895d13a6077c19081c71f4d12ce0e38c968947053421b826d12ba170c19284a30fba1a2c309860f096a433c3fa927889471e243f584b7096a162430b868e8903176c8564467a32e2daa21bc335149510467268e4f04c6363a1c0c10926d64a22136ca4b066a10445d4815114960e045e1826d13a608ac21b8bcd050a11945e8866508e22f242ec868f0fde433435484b70b0a157a232c5e70fa910de2db855f0fba1e241f1441184da274c1918a4b08222f3419a869917a20cf498b80b127722cd2208c3811786142c2088bd10bce1c1c9768a4688230e045e1850b166a292c13689d30672177c4d387f30fde1c0c35483e715f24bb42f28bc90152079c13985870abd0f9e2e0855e87c7054425b83cf16690f2607e8e5287671e8c327438194960f245e8838115f216f413689d30766157a1e4c381067a473c3189307149609b44e9832315f22f3459a843f083e0cd47fb43818a2609b44e9822b0d0a22cc4578b6b01fa0f2431586310c760a7c887944b252a42fc1c08bd1260e17a45e68bc90aea0c8c2ab8e90870309b44e980fd0ca216ec191868b1d1e481c3f283f707010f2613689d30ca208ac184833d17a2292c2dd83230d160ece3ee87eb074b269c59a438da7f20a6457e93fd233509b613691c9240e0e921b1c077004109b61b188b30b9622bc1c6826d17522be49fc822b2756075c5e1814d038616f49758b6a86c7179c5e885e51792198459a93f9029a02a493d87f30f56292c0f3836322b50e368e4838d074b0cf45e8438d871a1994525438d8b960e34286850b050a4eb49698a490c090e368e493f9116622bc9918ba9064e053485f8b350792273a1b1c5e124f61fcc3d5853b074a15543fa86e50e060cec45888ad0fda06741398207034a08849ae895d2186489c5e142e18d06510a16fc3330d1d08de2ed83850a121aec81990b50ea64bf48c1418381c20a64a17930882ab038414c942f04d903e62b4855107661532070c0f903061a7c0708084821f08940ab940e81c3043c311818301f21a741b1809d046e038426a83e281c305540c180f9013a043c07080fb89aa2aa2070c10f0c460e340c180f9022a518c3be86e70ef21eac381809d05be141c2f384d5226e0c9c05485e32562067c0d1889f122e0884a03920d01f6038211bc18301f20d8c04e869d05be0e3408a87c7046e1de43ba877d0ec61e8c866876b0e3a1f448a8811301ee0f9c170815514fd0f9e1728679264a0afa170c623021e44dc19385e701f20e3432e8183092a0b7c32082e10cfe078c2aa855926061534566436381f21a74087862314324c1c08784d505be16ec32083630f2227ca1b1c0f90d3a28641c6818325060d8c0c140e1821e038457943e396564c1c53b438f845641a21c6c38d0306043c07c82df0a0e16ec34f869d010a12041c7809d044a284440184d514590e3e54e8a750bce)) (q (ReplayFast.packedGroup 6 0x2f622b2c15723e912ce14a822320bd11ae191831d13250ac66268c610a6a3162157d34318f109c6286851103e6004c2d4863b0b2e09c415782b11946329c1a9830f08d6096c06884b3028e06bc27f8cb28967004c652863b0b520c3c2b28627196219ec47689e926624762235c013194a0e245f8823d02f230bc9ec8cb10cf625ba158c2af04e2079c286883f002616a431d8353061e4c3c1588cb904c63062158c0130c7614343138323064a278c4b482c103aa4a42157c271002616a431d850d056220fc0f384b3068a0c3c36b846b055d1b5e6638c7d02ea4e8c9988c3288d7143431d85a9061e004c31382d105d2278c8ec93952662314c624817717d10ac6286851103e616a431d8ca9068a329c1878c7921ee30440c58c4d02ea4e54617427188d6143428881f304e20ac22b2c2a526ce4e3a259c50d0a162f542d4863b0a2242348e789e312d2077c2594491998e33ac33d87c7078a338a235c50d08d60abc04e87f088d7143428881f305f20ac619f8ca884e3079c4fc40138aca0ac4675801304e20d1c3b18c8c84e315941588ceb0b2e004c24882e50b3e16a4285850d0c0a331423582f30d5e09c412b81c30dae2f6425b864925e61e643e98a5f212e19fa36bc4f7267109c6285851103b6328411c827112d911ae2b282b1198a33ac4328cb50b2e16a428693351942095c11c836592d2079c48842b18aca167c2cb83650c0a0ac21b2c3650432505c00943658432004c0a485650b3e18ec28585970a1a189ca1782b10c060a2c1e091130ede445a157cbe103ce2982138c69d12dd004e2b2886500260ac465a850d04e22f7c0f38a5e84e309c400982b1055e1abc2b28865196a16a431d850d06120c3c41f8341198a0d944a391910e290d9631d85a906120d04187859f0b4e165c31382f5285e0bcc42090f90862096c06a8940855f159400982b10b5218ec1b2933884e3159400982b11a1a219465a82af19f64d3c034806b073a0eec17b8d09054a139c36b8ca1004e33ac1389339068e323409980c5064a0d62138ca5f04e211ac5bf46d7856215949c08c4519d61d7c0ba817918ea32346028d0f00ee5012157c56500260ac468682af2702311423183738ea22dfa157c56500260ac468685a90b2e0dcc0a082af04ae0d1c954938b19190abe2b2801305621fb467540138c4e1594172859f0b5218ec28585970a1a144428786030c0a09d41448341050a036c18481db00261fac981843b06f61ec416382af19f60dcc68642af8a1614343b586d7055e218a009c5110a1615942cb859f0c0a0a2414281db0c7616a41a08309068e180c3d788850eee1dac3b8823f113e218c3d982f500261ebc44285150ed213ac67b47718ee2338a44fcbed09d63002442d3591a191ec6432908900861ec243dc88519f91d1e43d8c8285631d1c285850d096e0ac45ef43af913e0ec41d78d04913f494c68648878a16143c9a348859a1214d4657487b98f214d464648658a1a1444990486395362f6a42bccf30a2a326a429cc9d08c630b2421cbfb1802118c5f3476b8a1614343b58b74908316a431d850b0a22189c949830e907f20fc0f388d886e733ac31d8627058e0dcc62284631371200e9a88c2a8ff31da4646474f8e9e33023f8cb7b03ce28aa3d8c50d007e20fc46c935703ce225c6588c4d08de32b23d7cc9d09d631da2b2c50d0a1615d410e86f70af60f141dc839d0bda1ebc28881ef0b3e16a431d8597275a18242b2834706824d2418487b10fdb0c9418e891e8f634e2463f8ce319be32546538cdd0266031401c81f7009e44cc3b3840f085e306484887b08fd709b44af8bcb156e293432d8295044617740f3832926bd1f569ea80988fa30f143e347a58f4a05cc0b48c288f97087437b47c78436158a3bbc50b0a1a1ddc4b247b78a16144432847b38f6644aa3dac5a90b2e42923d9c3210636264a3d7c50b0a1a08743d747b197f2336c1f08cde8f5f0efc2bd47a7988e302c0c58c628f4b453c61547a1878a158a3cec20d03d91e6e03280630ac51e061e1860486ef0fd41bb477d991e1454655477b864244ea3bbc96f0ab225a23b8c4eb18fd0abe3b8855913f20abc4b4477192de2b1c157c321055d1dbe46c855911d91dae5bd855917011da69b08c768ec705d49c593d918891d7e0b78cea8ebb1a7437447518d3a2e023a7cc3108c632f23a5c50d0a1e50523a3c50d0e8e15842ab8be08e8f142c28693cb17b5194610981da855f0a4c3288223038e459c8a982ae8e83327c28a8cf88e7b169c28585970a1e0eec203837a8e3b32045fd816918d11c5e9aa84b68e2b4dd465a471385520aac7d446a78d4e09b237bc3c30ac51ba64f480fd17011b7636e84ed09d6408a370c69f0d4212da36ecf9309ce3e3a36bc9e913ba15644f146bd8b3a169430246bb8d2e1ac634c84b68d5f52e490b826c894752e490b84a28d4f02145b646a5878244a4257468f810a21ea346c5e90cda4a3233ac3410d29198610781ea8c9f21ac43480208c4b430434180e10c7e115c97a8020878f0cec1e34617813602842e593c2896f073c0d485451586044425b8617067a2d148ce80a91c360cd452e461797c60cec30b85451586044425b8b45233a188e0548e1a8c2f2f8c2a28ac3022212dc0a6832714ba48ec1e38b44896f236c25b8bb911ba15148158ac28c27) (q (ReplayFast.packedGroup 6 0x4e545f380251339224e5fe803b180218b431c848f17d211bc449804a936316a428585970a1a14440fa89b10412080c0fe8c93194a420c0ed49b183ea14342888cd703f607bc65a476f8ede038e0e7807d02e605a462280e318e91dbe3b781cf11c601f43908887075e25b40e780bd004601f4285816920ce221c285850f269e0dec03483df1332267401d935b272a30ea4cec04f0ece50224cccc3d255231b24b6c173039d1dbe0e7807d0e42221c3b7817326f11ec63d8807c8edf073c03e8721110e4d3c03492a902d24e42390c07d0e421dba4b5c67b04d9259e10e90c892bf2fbc9c08bf492bb31c40b38c42928b142c28685610aba22ea4a0cc7102d6339a450c93305811dbe450876f00f924fe06180bd17e524f6099812518b924a601d8039195923ae39e8d0091cf1a745b448e3826604c60988cd091bf03145b748dd96ce15645b248db810a26c2465cd0d2752340a248cca509223322457c50b0a2247840ee455b8a1a275c46587150ac2277a1bbc3df06f5073e1bb807d0ab61c840e74777843a42222adc07d0ab601f445784f50eed22b630186ba8eef414c285850f0eee5044456477781964e943bb48d78bde4ce23bbc5970b4e1dda450c5970b3e180c6838d0f1142342a469c6bb0025232e286936913ad23161a186949167139c13644a1894209b2458c139035d22be390807c915b30942cb859f0c06308460f88a18bde227e33b84b6910b18b42cf83450d29218e285850d0c024602420c4d7035d1dde20387768e7b342c2378c5e873b18242ba437780fa0e7439e87af06ee073e82981ce8f5f318c5f6817118fd1cf63d7873c8fe31fc40b7816d17f11fc65f3817118691ec628590668e7b01f439e934f00ca01a49da471d8c7218b42478d010e3a342a3d7c07d0a1a3f3c03e87af073a01f4285850f16aa142c28794110f621fc4035934e8fe331c431c85a7098e0544687850d0a222ca429a87eb83de32ca3e9c07d0f67142c2878b548f63142c28787b106f60ddc1fd8d068f6314347e7840f0f5f1ddc1fd8d008f33167c28585970a1a15d43e386088eef142c287837a86ef142c28783bb06ed1cf639e934e8ed704e49314363807e03ac1b1439d80fa0e74390c3bb269d0e76390807d0a161dac8338777073a156e3cb934e873b167c01a850b0b2e143c27a84f9269e0deca088057073a1cf41ef860306c603ac6138c6118b2316c62e8025025e17bc20780bb0ab51dde2cf862d0c72142c2cb850f021a4d3c1bd941120a60194034839d07be123c9da86031a02341c01a80bb081e1ddc61f8d0d004a048c2f7855a8eef043438e476b80fa414c3b5476f8a16143ca08476b80fa073e0e7934e8ab7142c2868b39167e156c88c41cf877e32346438c850b3e165c9a481ce8e4301f4071c0e501c51c766878c5f0cee11bc95d46f1a72a123a071d34f00d2041203eccf901c601f427a8c80839f180c33b85ef039d129e3168639007e010c24742ed807a467a096c3c1094d038e0968c3900fa320409f82ed0de2130463481af01a2032c0718c1b0322315a379c0d1035d1bc60968c3900fa320417685a701d101f60968c39272a01f2376c3f709a11ad64fc8a9f070a2a0203ecc57025a30e40c2818b18d201f460d457f87824e72250c50b0a1a2efa1cbd43f01310bb62658cf883db0fdc4cb407d807a01f20f4c50d0a1e0e5a071c13f005a00fc071916d019606ba0d8c49d04861282096c57f03d204b465e86b51996167c2cb81b119f107a61768bfb01a21ad466580f70c76142c288862723c206bc0f68139028e32ac1618c5719ee0774168867b03d106c628084ff19ea33dc30485f50cf612da096c6b5199604b428685110afe06c49998caa86c71444287802b06c51ad64328cab0d6a32f41318c1b25361bc4376871c8de31ad465e88651956098c8ce8c1a8ddb1ad465e886519560d0c1308cec8d6b0d1c2bfcc8102ea336a176c17919b506c63bb876b05da06c42bf876f19f6167c28585970a1a20e452c8a530a6a1c546798603076a444a0f4cc9905ca18ec31381e88aff3264172863b0c4e04fc0f4cc39058a0aac4c041b1843606c4034856283631f1c2bf82ed193206c49c480d703f6142c286805f07860ee41e28cf519e633dc27385750bda1bb45fd81e901764e9460d41e980721ad402591330de607a2376c039259a1bb4378804b226607a61c281e88aff086c1ce856285db035c0fd82e50072142c288802f0f6e084c499939f0ee22fec152813f00460bb439087990f5e1bb4849839d050a15fa376c0c1016a33d460d803d0dd91ebe01181fb007233ec29a876f19e601b41ce83b521d2030467a47998a1a29623bdc075016602b23bbc2cd068a33b23b8c63b0c4e0b0c9cf476b8ed61f1c1e2867b19ed1dbe2868057008620cc3e38cf30a6a33ea3b5c67919f51d8e05b80c318251d7e10886f68e2b15642ab84b684e31c540c281871811004e138833500251d4604e89b889230b646284013892209c41938013069509c63af850b04e22954009859f0b5218ec2cb86270ea2181430486f7042e095c16089110ef6260a3afc2710923189c2868a5b0a162954009863b0a2229842ac84910ea20a14144891103b60c8416089828ea3298434e8a5e855f0abc63e471598920644606407d805a1444287807d01ca008236bc5b70b76) (ReplayFast.packedGroup 6 0x724024850b0a2224cc071879d0e4610a496781e90716127466a4243809202cc39182af0392011c02480450c76142c2888627085207a46858d010e7a0ac449980e30582343c9b9824316a10ac602481c90166165c2d482570c76189ca5482c3115d0abe02386ed00890726024804709f602cca5f412d998602e4611408d808e13ec024404780920114059808d055e04b40e4807506c218e42d4863b0b2e011c06480f5297e0d0c0e2830902c10abe03a83610b4e165c20080c91a0e02ec611412d809213d402480b3035e04b402480b30b3e165c0348067055e1e64301828c855f051c0348885050a1e6400993550d6104b602280b3274a04b2046c0450092023415780b3002a165c2d3807506c2026c1bd8400855f04fc31d850b0a22189c0238107114204b2046c049008a023402381c9868e04b69cd8c13017632fa046d3810092011405985a9002a0d1c3ed4049808a01f4046807d008a0124096801503363222096c07d18c601140238270809301f40248c85008a1cc46444049808a01f4024408d990a012605d877b1819011e01585110a1e0bb2022c049008a011c05f807d18f602cca5480bf016a304c0598c3102da46446324047811a011c21481e9009202d403e80b300ea0d84285850d01c604b43ce8347189230346438c8d0e8e320c2378b950ed246449c087a4825b02340718047085207a4022807d01661e7409681c9055e31f20e4c79d01c610a40f481c926aa142c2868a5314b228d41bb88ca855f14346438c8d0e8e19f452c41c983921dc2096c79d01c610a40f482af092204b43db935504da0a14370412d8a16143424e8c5d18c20ac409683ae893b13a424e44918f3a0d1424844e980ea0d8428582d1195a32d43be846f0cfa2e5a214c62d0c7210a4247424380ea142c4298463048631149bb8515172d127666882d119610e2e03a850b0a1a13a4429849d0f2a0e2c68644e98c76189c162850b0a1a288c512897506ee4d0224ec07508c6090c9bb8a34811b011c0228049017e030403e8c85197e0d1c6678d05110a004c33d8436808f012405f80c100fa011c6428cbf068e12741db80490182011c05f8cbf0f3a32bc62d859f0a16165c66782d10f8e342404686030cf21c54529449d80920304023807d190a02fc65f83470fa2012405f80c1197e1e7443d808d8092030405f8cbf0f3a32bc62d807506c2169c2cb84050a1a333c168808d14110e2e28a8a4e808f01140598723008d04b603a83610a2a1df499d82d11895011e1e08049017e02d403e80b300ea0d84285850d181a31ec01e81cf01c61e7463c8747008e3bb401787f91171011e6468c490a1a31f4168867914b10116024804509ee030403e84f919090116316859f0c72165c022848f09ae004c0e7874b11590116024807d025a13a4023838b008a13ec624438b89f6321a023c07506c2169c2cb84f30811011627280bf00fa011402380750a16143427d8c7b1906038c3ce835508de1d1c1c58aeb172a1cfc1b3877f093913a602480c100fa321427a8d06825b1434287839a80932fa4024807d17da02cc27d8bff01762f948c8812d17d510a61da9356809301245fe807d17da14342878797072904b60598191015e2f92024c42900fa2fb40248bff018e2fcc3ce8bf109d204b427a8c0289d32f9c5f4807506c218ec3138145028e1dc45fa884317de0b141559392825b01f45f680b3035d01260248be50852033c3f88bea809310a45f4807d17da02ec05c8bff17e604b402484e9180501260718c0517ce18ec3138069028a051c9ab877117ea0b14600804917dd13a603e8bed01664ed2096c0bb17fe01f45f684fb08da11bc6008147025910a603e8bed0166300c1bdc13f2769072609f81c880fb02f403e80b717ca46349c2407d80fa1dec46f407d8a2201f42869333016e1dec1bd8c21039e307403a807d01c63094288850b1266303c28a850d182214d45e980e30cee30921d7c67d17a50dee05b877b039e307403a807d01c63094288850b1266303c28a802b016614341e091cd18121e74608853511763bb460a82d1149d0dde03a836110ae14d43be41cf8a1a143c29e40e38786218a03ec763253624fa03ac07d20a601f4285850f282201f4390850b0a1e2d5403a80e303fa0ddc27481cf10ca30bc0b98bf086ef01d4274938110ca44e203ac4e900fa1c840e7850b0a1e01d41bb8b5502823004954816918dd0dde03a807d0e42142c2878c3f06f60fec4b68c0080eb01f43908887039e068c9a4807d0a16143c1bb807d0e42221c0e780750e4201f444383af09d2038c3d884290ede073c09982e511c61f4c3d98893009e1d9c0b4892918764ff46354929910e24a40a09409133124a661e8c29085e103c2f98c0721ee30c2449c76f039e04cc17287b3009e1d9c44948e38e4201f444383af09d2038c3d8876f039e04cc285850f004a013c3b3896d16aa224e03e888728122ffa214c76f039e04cc172807d110e142c287934f06f601a41fd93850f66013c3b3842917fe05a40b989988f670094013802312be2f9a3b7c865125101d605988df270a01d4a0140e38ede038c602476f80fa1ecc39044e980fa1c84285850f13621dbc2748b55180913a603e872113621dbc0e788e3110e0ebc285850f06f6419c1ef83fb17fa30045ff8bf5007619f427480c51126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148924731800a443a392c00520511c86002906c8d93001488946c3800a40aa358c005218d19f600290c08caf00148394021800a0082036c00500d90cde19b833113f9195634094808c6b18e431786350c522702327c0050782441a20ac32b082903e62f280f884070cd4917408d84060232324c08511cd16ce19785b286b3009c1ac438b8c961e42041c0830715191e20d88d68593168c164437d8c8e48ca0fbc1f706f916e619485b88af30a6402c456181c247622a4c0e10a910b1e07082c685870384161455781c2195a29ec32f287114de07092928a5f1b4c83d452b8c964f1a09bc0e1026d12d607086c88967195429544a1805246e224ec9d900e9118607092ee8887093439d441d84da02145448581231d0bfe0a782fe8827061c6db43af831e065c763438b800a08bc36142c581c20b12196c47f23e504ee09d8119023a123496a42c18ade4532121c00525b907a603b84c102bd049e29b87550825046e321864b16c103fe321864d0fbd01260a1804880bf09941318fc280bb38046fc82611c35016e00c941e80b3038416040318252049c7f8402f81c20a74163402d884e107c53c402b84aa096c0db81dc8017001401f912e8013404c6bf83e12019001e9f3834e800b0014003828f01c250ba003c0090c9216ec00382250ac20c74003c00b05ca002400380ff10b6207c42a865f0d3e212c1c589f9066a440a005c005005a00bc15f4009800e002442a8007001200c4002884f005e1d142e3869d10a1002600280ff00b60164016802b001200bc018805d00be002c7ec9117284207ac41782bf0f9209d419482e5256a22f4a1985d708c222e2005c005005e00c40058745100a0c6c4178afb052a0ca439587290f561c64460882f01fe017402d805900be445c34f94c111460e2c45c400b80160014070802f0062017402f811b0bda1a7435088c104da14bc1c5857c8237001c08d849d1181046e00385c70969002e07f88c7048623a2003c53d000b1284005811b000e07a40024007805e00c429792ab0a59001608d8005000d046e250800b2216046c02e805f0af90016002869d015221ba0f4c4a10016442c003811b075e23442ab88c0800b001402c80ad065a00b40178ded1b3e0ab4709400b89420cf4003800b0d3a2152005c00700160c9c250832d03d21a8434e826d071623420f4c31724a209ac39585f10fad002e250833d064e001c196881f05264944350872910560e2c26b8825106250d441340078236001c0f488bd0942155400584b3096d002e004805d03d650ca003c11b094210741c588cd00ba07a402f857900160e540048005000e193c02c80ad09ae223c1c280a91c45107608d86e1115107a620e811b10be128402e805f03d2442c19e84b4883b107408d88690d3a21ba20ec05900be046c1ef8443000a02b4196802d005e10740548deb1b320ab4706441d8152107408d841f0b820cb4326867d224e214220ec41f0236107445485e309420c9c054910b119a135c26a888f11321a3e1c284188cfb12840028059015a0cf401580311c2a0f8468f455d8b5e1012250c0ff0236238434e88e888c319a49c6438b8012002c02f84451f950cb608d88170d3a206208dc02b005e1f2402d80070012017408d8819100e0c8419681eb05ee20e4148838b1182071c08c8ece871700b401780310b8e0e2c296888311a2155433481e70f763ee42308e6a823700ac01787c901fe016c0168007094220743ff832d0b86203c34f881509ae046c4098325066a04547198d3b1dd205b419e918f1021128602e805b0aba0bdc02f867d09ae12ac19184a105d21a3a250c02d104a209c25092f88d1f001c02d811b005a39f477180fd104a045443a467d8d3e1a3a2aec02b005e1f242ae4561865e417a2aec0ff101603fc190805b00b20024017805d00be07ac41e82f705d23e7c7d881c703ce445c1c588d48a8b151427384eb1cad151674d84ed1cb109ae112826a896b21442a28835013a22021d7c3af096715842ac88cc888b135c1c94277855a0aac6b540ff8d3203fa089c0fd022503fe13b80fe865b190c326881884ef09dc196438b8b8e12d2196c697107109de35d84450d2e192c018855d10aa0e2c13b88610b820cb4259455d888a1a5c015802f00621f0429e838b1032201c13b886123761f943d5855d20ae23022aec02f0062171c29684b50aaa456c468453d805a00bc274c0e1208d12d601780311755111634b889d089a1a5c3328337088a21ba259c697005600bc25b87c9100d128607e880e865b0cb418d84b2893b21fc417809d109d124633d8679204d10de01b9194875f157445c438b8d2e10da1bdc1c725490dde7ad82ad1edd0dae7868dd91d810bf699784b485db396ca2b8f1685633e24a238e5a8487171c12142af9a5e394c0b48e4283d300bc01885cd03d1090e34e88e083d315f429641c98526194c2e083170e4a0bf207fc6971105023628a80ff06d5020604080b080931f6407093d2808f09248e34045808e0114024808d1812032484881c9189e031c62d83f718bd0726285850d050a15d2046c047017602e462d80e3189d01260468047008a012462d80bb018e3024627909118c20a14059c6e10941012604680450dda317c023c049008e13ec02280470486265c1fb9091025a01140238243132e0fdc0598099002a) (ReplayFast.packedGroup 6 0x275c6bc81691e81275e0b589d692af27744ab4a3f9e863a440b68d7a946f154c7e581bd20dd28962cb85a7080128362cb85a70811204640882c292c7258c7be481190220afa504cf8f200a05dc6c24a0784ce3eba502c4c1099903d631d863901e927fe0b78f168d9b1b3416149ef92620ab41548f98917300dc45c49df80d6277a4f2c06500c212aa4efc0670955245e41c8eb69103245c7c744279e1e391c0b48d36855f109c15788811a8238f24eed3f31af605cc74849d980d64b0a4ebc1771a9524fe6ab81711e2d017e02f805c87630ec40c7893e93a705cc6c049cf8b2e16a412e49b1849209442d8499d9f2a36240bb900a9333029c04d496d9d16059c79e49659f2a402c0ba8ea092c73d9c2f98f7692c3166c8fe45958b2a525a4afc96112be396a4b0d41302ee05d469b495fa48a355a4abcf7d1cba05e46ac49518d02252624f911e927f05cc69249319f363f141558e7484bf3b8c7f082d91f61094e129825e8847108c136437786ee392c72882a71ca524a601d8039006a37d20b2c01702c9008e0128029004634c245cc03b117107de16881f6924f01d412a8bf31972331411f8c9090ff379443f8ecc876f0edc8c4487f832e3e12355c2cf05b23ed21b5c87f06d5059600d81648cfb167435540f581ea19f248dc1931e15245e7b585f31f29237e01b891690f737140c58eae8187030c46f436b86d621ec6dc81971d45231e46f80c7118d177611c85dc922f00e401a8da486ef0ddc15482ab1eb9243601a8db691d3113c8da48e79ed23cac0c28edc91c7238c79481971d4d238e0ca81911db5233647188cc85e3082417848e391c6061c0c28d8a91c738b40c88d8e90ff21ec43f818f031a3682470c1d505e60afa060c5ef1dc102f61098219057d02de05b80c1017903164708dde8183030405d8d16817b354c05a8dde816f02f406280b71a4123861d78f7e91bf446c88a8dfe915b3da42f78f6c87630ec44568d8a91af1a74350826c91ab17b435d869d11d92346493841f12691dc634085e90da61dc2091c12b024523366c68e3d031638aa463c0b91bbd23062be868d00d922f66e488bb83163aca0f7c1ef20ca0b1a45cc0351b6120ae11d882a824704bc0918ec8915f04940998e388763062c0c78e3485e30ec417848ad831a365a454c26104ca3642451c48b023d22862f686ae913b0d1c02c8933049a005c9fb47c185e61f0244cc5970b4e1012449cd5502e23c52100c2011f8e07fc7d24201840208147ce488f85520ab47d047cd8b621314a0e4427855e05dc3e64423896e109c2118ad0910f19c424748839bae3c2c0c88ebe910305bc0b88d2a855f4524157487f9d5a3c340c58dc290f721ec0ca81890326368a43dc36b030e06146d64875966229e42dc8a1490df346c6c9816d1b7916460f383850b2121a60f38df090cb113c8d3925e90c7194c9334243828a0364121471b8a16173c2d845918152178c87982730e36164493e4861836e076242fc0d507764fba42dc38901ca04fc08191c90f29215e7e882110fe1215650c82e9096d214e0338c4090a336f4783818b1d4d213e00d8015046506fe31f81bf0b61212e71b8e5703163662421cfab1fd60aac74a47c5889619ac91645438a12199c249844b070a1f143ba909e846f150c11b483d9f063a540b38f4883df06f40f74839821a457c0c2818b1b9920d600d8106902b0a4c40a42a3852620d20dfc1bf046600541514835852227d2418c041042201b2180c1a9029e4dc4180482f835251d211fc23f105714542ee482780ca01ac146402d805a4974559402d805a29ac2118a62904b054448b481f903e17d42f88f54903f3cac2f78f2e85ab0b5455b832914990b5619882d4903b0cd4197833b13fd205e00c801f0465205614889008bbb17744b2869712c5204e7d38fe105563a1a408c29b03b519a622886548bbb243419a85dd12c219b42f4866912a2135426c8957126225242f180a90cd6045423a837f0aa6078c409891b044a0a5413946698bba258449885e30152204c48683351236204411282952082078c8be45dd921a0cd433481e7102a252408a89310bba02a49df8385102d205648684d912622544054881503ce177419a8225052a45f482048119236243414a8329044a19b42f4855306fe20444a484d9126225440549041241e4902408c90d065219ac08a89310bc602a4408881788ea205a40cc0b1015e005c03181ea902f254426a8956902b204c48d42bb81520aea409c81312ae13544a8833d1026255c885896109ae25243338931277e079c48648138d3e258a408c225121a02a40ab8414901f007c00d845a9017076c1798f1a900f01a48ed42c5842e087416248058d3e2e923ffc5690a511fe610c821504a91fc602c829b03d51f7e1fa837484970354125808ba786022a3ebc5b707151f4e19892788f830d2c3ddc21300b119fe32292db0cfd1ece2e386088f630f4c1af47a5813e028400a92548f2b01dc0ae479181a60a323bfc29124451a9618e82fe800b00143524625800a1892306c0050c191df60028abe8e8700143a142d3800a0b4a3bdc00527c110c600284308ee30014971476f800a44a2360c0050d811b3600286cc8ed300147764767800a4bfa3b1c00524411d56002916e8e97001487c4747800a45c23a2c00522e51cfe00291448e7b)) (q (ReplayFast.packedGroup 6 0x1e3c3d58677230512e632683230d1614fc3ee858d0971049e1c2812687df028404c8b7d07e20fbc2e4807b0801274e4e98f8c97c717943394bdf97be05ac0b78e5c97bf39240ba8f1894bb3d0c52e8f7c876f050c1db495d92ba32223e9d38718fd0cc619887d3206d2f7618e85b70c961a2a5eccbcf13612f5ea2e82ae8b37166c2d1860297a73ce4743816d1ae12f466b58e7d02da3cc2454c8a91acd2f3e341859b0b460f549f44499961a126459141ef841e07bc17b46618cc2248a5e6c8af024639624e0c2850ee5226607089c08ecf01d41b0889888b71d9c26340f381e6116a24bcb17092e2c325e4c21503b109de69782771ab52c960c98e1b1df206447a44193964a37340c98db6906320c424c8493138520c64d68497136d065641881951dee064470c4195832606546da4bc380ea0d845064baf89d62eba5dfc21715252ee634d869f12dd15ce2b9857100d9063e0c78f81031e3c540ca8de09063372c7a381971d6903362ff85f9019902d641880b9016a350a418cdbd017e34521dfc3bf10612ebe2738f1280e7061c0c28daa80e301cc0388d22831f063c7a381871c312eb62768f50831f06240c78dca975708ac9704ba98c2247da5d3c5e5174301343054b9f867e526a5ccc1771a7d23e6191832511f12466192831d12312c1e3cf835294932c1c5249472972f0c74191898c972b4dac4af4b9197220c848964b91931a0c6c47c4b8b84a62df606a8997238e0fb25bcc2f500d92dd60348061088d11ce23984b696e303549514b6f80ca44025b5cd6d1a7a0b446b04b659fca3eec1688ef085e304d417845bf83c616fa5acc3bb076a0d7a478c32511e12d5e2758d0a96ab1a5c1364b51887210cc0364b4f80d22e9a5a2c22900412cfe80484eb1ef511ce2398b7e96731a5c04e8b7e95730fb430443d18ce20f42454c8a9157209841328d1895732ae468f48a9915205b459c826104ca36ea59ccdc304c63c82454c8a91cda098c6cb4b378d3e1a6c5c04b358b3e165c3cc86029663179c9cb4b25832a065c75b4b139d5236fc0c58f088a9717942b7854a960f2c1c0c6818b1c352c1e77c818f1b6d2c160a1947695ff0f141e0860a881717242054afd8b36168c3044acd8b9218224dec3eb0c11102e20586088fa740f43e946d5802e26f21d9c29302fa1b5436d904d0fd20eca455c8ab0d362392471c32f0ac916ae4718acc8b3316642d5840495b309b40428ad895f32bdc6ee8ec503223c4257bcaf71b8e062c7584af7830e06146d84af58c9209b2579c0eb24fd2b4e22890449563478c5584ad18cce4efa4f2c0d113c92b3e09f86f2915f04ac45747df87761f7a1e9c3d3292509ce19a827285a7172416945938bc6164a093c5db024d2b366fe8da7032636f2561c947070d2b0601d80351c412afe06c84468d4f09b434b86a6957b0b3c1668ed69573098c6af4ab78d321a8445b4337866e2b1c1948a6093a7274c74c49ff956e27fc72d816b1c8d27fe55b817513fd2ade7478f7b02ce3d0255acce902d631ca558cfd103e60a6c02c4aa7860a0cfa550c73b12bd2a6e7478e83054e399a54cc02522b12a4e40881e09517005c0dd87da94af41248e3830c93cb4d8c96749df81ca49fa498c73f263d0f5e6a381851a750ec61d893d907ad21fe706818b1ddd1e9e3d389308f5b21842d844ad8ba214ba1d8c3b107ae12b44f28386895b129426a83d7076201dc0b0815f01e20cf48e744038ba241fc0b043b1894a0f5c26a90c509ee0ec42788403273212941eb84d509ee0ec4278840306c201d41de92bf02c24b2c8ae87ad0d02173425585b102921cc419e89e513be17b41a891cf05190ec61d883d722f212921d8c5ed094a13e419e887f09e212b41eb90a1233a0ec243fd10b078a42e452b43b1867a21fc1d89160950b17bc2fa8fd490ff21fc2f780c494f70a3c2c8445b89864ef21aec35d08b529e614f8020948f13044af4591866a16424f7ca471efd24fe0548a1487af24fc25284f709e227bc53c86910d020f5c0244a79894a27bc0a184f109ee13e449f8a79253647bc2014a79a3aa0daa4f7c4a513de4a6c27884f923e6104a4f7c4a509f20aba3d3c9ef1ce60a9c72f47458c4e18ec31c874484e309c43d3491782da05bc6bc48c79c9205e46a640c38186231a45dc91714f2061c45d4a799b9206146d9405f80be3acc6e481971e89017e53c805f1b6529e60ca81911de9297e6cc8e37032239124ebcdfb1e4e064476c493f894a13c43d684270192279404d801527ba104a3d6c4f90f59239e7778e0d03223cf2456ce011dbe0644796442793ae24fc7bd40c1915a207c0c284270bea0302213c8ad11ce17c42134a5d82d6059c7484807a1620daa256c3c109ee201c2564a57a21646c41a84a0794be297243dcddb10f6061c0c28dae917b214453c8a0714ae22f252fc5f514bd109e213881e94f317d44284a5f8bde3f7a52ecfdb0be2409252dc2172389295e0c381850bea36ca503c5f5122d21464288a07030e06146d34a079ba6064475d49179d8e377c0c88f12884f061477f42ed884e0bb2209c9171072104c8af405f8326385a02ec05f00ba281c7eb4647a672191c2f88cbe94973a746c2816d1ea522b67c888ac94933b2c0cb8de2948f35f40b98e928abb16742ae43d7a0a62892043c3d7010d277614c926a93af) (ReplayFast.packedGroup 6 0x1e5207ac0f503ee0d1c10c94230c9907de2b280f501ae22c426f81f7221616ac83189d991ae30f2421c0d7295115961a681f781ea15940b081f68acb03d41a28161108615924e4c8530215224e60f889302ee05ac6a4484381ea0d1494d86f509961dde0b084128b5703d40b085ab0eee1eb440ac4db0ace137a3d6c345055d1dde2d583eb01ea05840fb834d050a23c43bb8681066e33623bbc2850516026400b8eeb014217249e184cb110a210a0fbc34503ed16ae07a828b29520a1461381610acb132c2134449a5722dd417b440993b2505a12dc8d714320cac8f840f58812096c07a816123be0aba204d33f04b50fae2f384de860327049d683c30eed096e07a825b06021124204816106a60d2c5e880d9064e0faa204c4490602096c07a83530696102406c84df0d262b32224cbad060111062d585f500bd0c06180856504b603d4204c16118ad0ff625b867b03290c0618083530f2e159412d80f506960c9c55f816117a20fae0b088f1136609dc2fa840886030d4c391879723c2137c340856504b603d42f3905b0b92158c304816117a223c44d98c2d0cf609b460583eb0f5a16c410f8301135226043938990860339845e8823b102a0aac180891c84b703d40b084df04b61334220844905da0ff406c8b31139111265d6844181ea096c26684df02c2159417683fd0f2e110422489c9949617d48f48c0a88830bb43cb844116611596a5483528813286442a91ff139215944c7425b84b603d42e881610b2a258426583fd181610241208773118e2f362f891e884b7096c5d6c0610215096e37a85d109be1a0407a816129520d4434984cb178602ac209424184aa090412d40f581ea2eb426f8161179a1c6c5f8c681069e27fc3498947238e02841f888f10fa52f361a991e127ee005c0f5909111e2132c1f44aafa38e416c2b183ee8fb705bc78a46cb82a2053c55440f581ea1b2c38dc0d1297d1b2e5d6864d82c207de26589fe81eb08d45d684df0d0205841a9834b23c21e5c06886930e4622c407a84cd01362f3400b807b00f207ac38d81dd13461b2c0fb40f586a6034426f834b253622c434991e1175a025426580f5182a1f6c5578bf083ef19342be853311ae47a442a81f6982b4a6c7e88bf191ae47a41f4464d8922281c25b40f582c22f341a980d1035e014c04a80f50ba2048494d8723046a1a04598905b07ea092c60a83e9115a19347238dcd1eae3c747a68f250e2602e45f8464d82a219325d6cacf267e0d4a430cbad0cf6313a0f0c861217a07820dac1b503d530f68f4825f14312f4661e8bd098af13344788c0a8e730e9c39c842e98771aec5844c138d2e2f2a19bc2d50d3e0cda5d6ce810cee3a12447c88f18252ade33b8fe8915708ac8e3425f9876097c77482d11f6d13ae55b88aa82d313b42758d8302d22eb241ac1f103e6019c41a44738d7611ca629d111086a09662f28c4b04b1314647c8bb9063e2ffa627c6791d3d2af6530869f1499210e55e869f17fe0cdc42142c1858207aa625c59d227d311e4d188f1177251647e94c4184762ee2205c6090c161794a5742598c16172c205804d04b10b0616081f282cf13b427581671ea130e60698c38987b30f40b881791c8130f6696816f1a89231e463816f02e234e261dc25f059e0b347694c39808e4fa261ad0eb1ff1309e085810900c2509255ecc2705aa210a355c6ab157a3b9a619d1bf288a07ca045c0d5011530c66198c311a9d30ce0b581771a890b667188e6905b239fa447c88f02ea4fea618c1711e111576026855c983705042c44c15836a46fa457d35304a5048e45781229263169c5e7434992620d22605cd7918163d025e6cfe71d0605bc79b4b69873e0e8c80d487d810a2da243cc26d010a21e443e8c1495472a8c7794497892e272a091c123179a04a47164c1998363c1a4b6cc1912d930a66148f7891e30c8c4784c1f9ef2307c79f4c2f9a4637840b98d9a985b3cfc6bb816d1d1925b64b68f76985351ec79f4c2784da1a5c4ea4c2598ce31fa610c05500a60bda60fc1691aed30766ba8f3d02d23dda447ce4102d63942153c88f1cc60a9c73f42779e7a3a2c0b68d74847709dc11d8e60983705bc7274a8b82e2354a0dac1b51515306660c816b02ea391260ccf1302de395a5efc7131d1d29765ef8a5c91b7236c13642679f7a3fe41338e10982b0eb435c4c139e6239f40b38f6e982336540b38dc0981f01dc4af4c0d8aaa460c4f0404781a6011c1f84c0b82da3a3a4d9ce751aca05b4793402b8ba200aa3d6d2e9042e17343d64979936627e404e897c892f26bc4c5809d12f111669b5810908b24112249c493092d3026115949b2092529497048058d3620125ffc69b17fd301e19288fc91e30c744784bff8d3e27a25fec325064623fa5fdcbb703ce290a331c09f24c2028232cc6630cb107063f187e70eda1b64431818106c2070211bc385046d12e633584b891eb0c8c19288f487c70e141f14407886a17242034bf79aba35c232cc6650cb12fd65168b4b013a2e225f9c69716c11be6a0c86f907c907de7798fe71f7a07dc7d44bf187520d6232cc65914692fbe325864315210f8e1f182672481194e1498653251d2fae34b891c97d31a5c5774b47968e1a745a44be797761a745de4be586460c744c2464d86460c744c5458d889e19741c2917b10ca))) (q (q (ReplayFast.packedGroup 6 0xb52001c6a717a2065433d8c1918a22ffc5dc860104be39840e3800314a50b5662889d718822ffa066c189055e4cfc0c482af0fb2224c37a802317561a141a982a30cf609b40b480cd18a21592151cc31129d0a1e58982871baa064475e4287830e06146d4427da6fa2fb463f8179185509de99e8c8884b7130426f424186460c9447941f1898217ea0c4c0ef00462e5493b879723c207c412d8277068e035c39184a322160a342be822b0f9e2afc95f81890482108c248886102f235ba0c4c1891fcd09de011823304b70cf435741f1972a49dc0118bab03e2096c14590f71162184c13b81979de6065c708427791f20c8c34f8c0684b707c41198b9484833a740bc8d848467478486e834a83e3008c5d58b9524ee0cf4628864c83134024459900482e717dc2fe852e82cf17e42ff852e818b27bc42583af018a05cc69040f58e6610b205fc0bf0312246c75f40af92da400c0b3854509ce1f6a048c5cb0bce4fa406a8286805717c444f4023805602bc01189c901ea024401580af184e008c14594a9084e12fc3ec868311e2309408484d1003600542e482330b624c342f3818f82d21a9a057c02b0dea03d40118285050652a404880af25361a0c357827106d61a4c5ec40af8056008c14194a901221f6414280af112505a6449900302d22ebc2738a8a815f00aca5486f5004602bc1b583410dc22e5c136867b0a763dba048d36b005700ac048802301ae22c41a3834523c2063c88581f113b1063e357802b81ea024401180d71162063c0158347068a47843cb828527ce471c47882410bce221424442418132005c0ec93e70b921a0c24d81ed07f62cd461c85e50bee07c429686a704be0cdc34f842514a500ae120802301220d1c0c78bd101ae1c8c458834523c21e5c12d910b015e2afc2be802b118e0ff42f7805e84b71abc120c02301220d1c0c78bd101ae1c8c458834523c20a14120910b11e207c46168bd304be19ec19789fc8483008c1428091031e0d14478833717a506fe14286ae831f45dc0488023031e008c04883450dc2096c5cb8ff8831f1b541a3834523c20a1487b88f103b23f9c7fc818f221607cc133418f85aa2f7c5ff4091804603d405a818f037e27fc12080b112da4a6c26c84a504ee0d040484277911e22cc61486e1172d090607a8023016a063c35781bf93fe1a0c14293e703da17244b688f10fa630e42f386a7166e2ffc27683c8831f008c07a80b50e760a1403740b5948e0aba011c0b500461c6c99f80b5004606fc4a3818f2122026400a91b311e22fc42b286a6831f008c49780b500d606fc4ff831f166201ba035c06900d60bda048c8d70122063a11dcc111bad0806755818b1b8106fe05a80f50982008c49784d9037e102422481e18dba2bd20dfd29b00ee1b54a1382e50bce251c20492a3070e416c598855507861b1c1c9834f1f960c9c0df8b9717ca06a40548de2837f162c59f88db16ce28841519222831b2d445b84189831a062475540bf9ee63ba40c28f38816b008c99f8023017e251ca5f80f5055e52fc26c84c10c1e464405a8a48817f1abc05f8023037e52fc1a180d90196312ca48933f11e22f4c4d98265182906fe011933f055e02fe01180f520ee131426086d5017e1abca5f80d9016a4c446259491179231447fc8c4705a902fe011907701ea13041a780b58686257a011c02300df1b8457a402386a61e5c8f0820101ea249434185e7004603440d7805300de0c7c5988aaf250d01be34190f5179e185c2e48721155d008e1a580f5124a08041a984d90f2e09042f383270d22008c6258b3509121342015cbd1185a22cc13b4023a50212f425f92850f2e4af48f086830e6a014c090813f276e2d3c3a285b107e64a5c01188f1037e0784616864104761072011c3df17a217b411a802b08e20e6401189b310de02a45f24023840a008c05a80bf017234440b78c148047237c011870d04fa1c2435f837917ca01bc05483a90746387a1bccc2d182a0de41d481911e7509061a587970d2209044788c0b027e131c39a8afc8483179c59889610b96270412080d9275d02c61fb843e812312dc5a9887c80e302c493080ae80df01bc03880911a46098c6b0406f9b9601bc6a4441d84da1074042814f1511131e87a8683098e18a4a25420181ea24941a9879704022afc26c942707261dac95e91e10daa13040f58fcb0afa281c25b91e914322d9455b84b7143219ec5b2420181ea249426c942706a61e5c1c9930f0ed64af493b91e10daa1304262814d0d0617b42f3834b03d63f2c193869118ae1cd406c8bc300a604849db8b4f155e1e5442f8605046a4a4424f88af0c82080420e86c50f4e20c47ee46c58d8a3ed41318e068d8b22e436280b91b3a313c71346c59cca1c3413e8b690e163a6480c8efb203e1b14389921898af182c964860897871e5c36a86830e6a03649db8b4f275e18145e1848904821b4c1194c4f8e2620c261ece091dd2064479c4c1f8d4e2ffc59b80fd1cf2366c1318e6e893743d45e7849a983322cc02f431f87ee4cda11dc93910620c7c11d87a6916719ec4594c159b2a34740b68dc0975b2d3c39a4b758b92517a525d3d10e4519363538b371d1e03f45ff45ab8b162cdc353436d8c12182c2f2857a84b309649d6416782ce15120b5c36d183205ac0ba8e3e8acb06a444141f781ca) (ReplayFast.packedGroup 6 0x16a42cb825700ea0d842858ce71986343c64f87410bb90e6e0fd81f9196d06de4e780750a1606da1bbc0750a162fe464a882b19d50d9e5ab8c8886b3122c08e41cb80ea00a489c86b300961bac64e8cb10396343215ac0750a16217443b836711150a8e64a8359194d0626264937e826b24f40c44131826a04c4643425b80ea0e9c1d48d04849b4e9c581423f80ea0d8440141f1928232220f4cce7191205d462141b798ee31fc5f6823f191905a60b48c86831f03bc0834135826a04cc63e408d8dd61cdc0464189990e04a46244039807200dc6264169980205dc67141078fa64e1c631816f185502be63387ae812331c4601816d188501e6001806f012201e4057839f095101e6001809100de01e4057c0e10d024e5409d89ff058618c4938889880f3063c03c409180de000c07080910d0a4e5409d8560812301bc04880d502d201bc048800301c24e5409d82bf05860a7408c8061015e02841268106815f01bc9ca832d012203544ff83f7015e1a9a083c06f0006038409d837681ab03ac3ca409180f24e541574079a2ee4e544af406f80de01e42f386810122034c30b85c919c1024603c806f020e179c06a8acd0d0213444ff80910f49035603c868100de4a6c08385e701aa104a083c0030bce063c08385e703120a1439d418f80ee179c340816102ba07dc262829d058e110c5c5818882e709b404288dc82cf003c1e4407982ce01bc001816902e60a649fc830f0b4a01e45be931f189505a634184cb02d1063606980470c2d05ce037929b02ce0cfc1b540d581aa0fdc30b4169956a322a0b3c06f02d2000c0b384b527fa110c1a9416784b6000c2748561042a0a6434280e105ea138423c86a70dba059c0c6416980de45dc94d833f149102ae29a888c80df063c03780ab100d059e34f869b11d902ae1fe806f27fa0d32037c18f05160a141fe800301c20d0403786810d221a4c0738167084e0a8c9d8889302d219ec2ff80ab04da132c26c8565064a24e20b3c00301c21a0434880e7067a1a4c1a0828b050a46440f8895102e6059c0b094270daa171c4ce8a0909b2423c328854d073606dc36e84ed160a3d7c6ab8f89047e3dea0dbc26d123219e47018fe3081e21d2037c18f06820ff400180e107fe109c1518409056a01bc0b48b0528d216642684169912605a44b5406f85120a142ff86d103d21e140db806f09951026001818f0682016414c833e87ff0d0400180e101ca07c40b1817302ce26741ff82b508121b7413686790cee3fc21ffcaa700b1063e1a783ff084e0ff426884cb0b920f543418411083a1014582818e883b0ff41ff84270006134421c843306a6050417993d70209104634887e106a5102e13688a50ab2229a204c47909c10ffe1fe93fd06a50ff615780ef12bd07c60f8917687eb1cd430443f387e60d8c9ca895c87e74e5413b43bb8b3e165c1dd860487db015c02a85628793014c08243bb8f9618221d7c5e718ad02062f385c9239602021cfc48d090e15221bcc5f716ed0dde19f83508693179c3d94337866a286218fc5c9137a16c216ac28b0b4a167436485730c060eec29442c18d362af212ac8d7143106ee2ce81bb058107a61f984d083bb21ec1d4839f15ee3e2a0e3c69f158d024e249849880df1a0c25f930c80471a0c83c4003800601bc31d85a900460c3c0e393df0b3e165c39d850d0a160e1c03180650af6181c04986470221071e03780230c7616a4184833d0d5e06e62cf87b5050a4d4c3b9409380ea0d849d993df144901be0378003004606e419e904914ae024c94f41b980de008c00181b90d5e309c567822b050a0c3c15091a306a506e635781b9038e000c0ee83f700de008c96881e901a63bac52b8345068225b435384ed06ee2ffa0f4c1b9038e000c0ee83ff07ee0fec03780230d0a4a6c625840b1572182c18785e514b618ac353853103d21e5c8f0857a83731abc037802303ba071c11580030d4e0fdc968828518662744187929b0c16085c0dc857103d2292c16a8b37183e2ffc07e84e714bd08ce05093e712b107a659b8bff035203f420841dd89a2071a049c06500a2018404980d1128e0d220e3c06f004649d40ee806f038d0786824929e83bb01bc0119275000601bc01193830d86137a0ecd28701424f9c28b41c789be2b4c27041898c124e5c2e493b2820f1a149ef8b7104560fb2037c0ef00de008c00181070712034445594a513a2119426f84c5091217941c48285294a034403b81891742029a0c4c6f3028e529493b83f50d4e16ac1918bfe820f041c001802303120cf41a6894700d630841c391cf069e03c43b481e9088e07820c4c6af020f000c0118189067a041a0c4d49b15860d32083c023000607c40c489d1050a041c838835283131cec4ac8386820f008c001807713a20a142e5835309be0a044a38c21282e13143a592a30bca041c305804d1331041e1fa86a703520ac459b4003800618ec0c480230b520c3a001c189004649d400186ae819b165412a89610e0e0772040c0810b61000e001818924ea008a001c189004603340018843027e041c39a82a118960c3a001c02303124b445d580cd23c207640f591df038e0c2c119862b051642c445887230005071e011818923c21e5c1a281c705ab1b0409c8c4b251204620e3c18900462eac1a292d123c207648ef86a72502)) (q (ReplayFast.packedGroup 6 0xe4009803b0f3600d4a548c42806b00e401a8c0302f2339a01ac50d0a1615d42f680750072342c1d4803b00524a1c06489e5046a0a14611812d1886330c01a812f0e1a08141dd8cd4802700ec01c807506c2004c68780ab00fa13ec51240ab89f200ea03ec03900fa300c05580918072024401d40ab8072342c01d80751886118c09a83e109f6341a009c03900ea0d8405880ab144a004a058c50d0a1615d401d8503078a2cd2009c03900ea01f460180ab1a0e0f8401c807d180600ec0098091a10a31c40b88ce6802700e46018d0b00ea310c0488463025e05e400940ab89f600ea009c50d0a1613942878add15b62b8432285bb0d161f943d580ab06fe503412284d7002502ae01c8d0b007601d4680835506d211b43b588ea80fb00e401d89e5294a310c638816f0072339a01dc07d00a6015c01d84af015502be90187a080fb00e4644807d015e00ec03a8361094a4f44901846d01be01b41e08a250161037e03a80390f42343c1d580290a1a14440908143029204f46218cd518be037c104843705a21faa058c03b00724f44644810727b200e44a040af807200ec286850b015e0d9c0b940af815e00e468740af807200ec03a83610a1614342878575015e0f7c512843301c61f2c3af839506ce04c411f826d010a2d9c58880b106aa12841c2807d06d2321a058ccff0cf63332057c039007602bc3e5836704da00e4685867b19a902be01d8039269a2b64286850b0a1e32246858d0700fa04cc057940d0772438c23687c7278a32cc1cd8878815f00e403a803b04da021464483e1180618b431c80af169a123c1b18c71030e4a6c61140af80720fcc475403b816200ec27b80ab894e0fb40218041007e00e42868d0f1966340447580aa807702c41f6859f0b2e180c058803900ea0d84512803b015d02c605884f7016200ee01c8c890282343c03a8d07074e01f4014862d0b3e142c2cb85112696180c35d8d010bde004c01d84b709ae1a5433c8cd525ee0d0462f8661073e330c092937b266a202c11a870c8283167c28585970a1a1f441ce41358a1614349b641078072041c4ae408d8a1a142c2ba803900ea342c6878c4308c60232058c0b109aa04d401c8ce7191207c40bb89df180502c601c8505016204d49ca8429087601d41b0859f0c76142c2cb850d0a22138c87a93fd25524dac03380590af61d0c3c24135807207a2083d2a304ed02c601c8505039e02c401c850511a6135c286850b0aea073c08384a90e3902c6286850b0aea00e49ca871c815f00fc02183ed094e0ad4465850b028202c201cc135015e0ff401c413589ea02be01c800d026a066c01c80af02d313048ae4135826a00e41f6805702d24e740c781fc82d30fb4021803f0a16143425393491112102c4654141928a127446141358072015c27884f3166a02c401e803f11aa13548ae82708163129c1f68043007e142c2868891117e233c38a88ca80cb478437b403980ca00e40014065826a019401c83470c7601643db8885037d01960328135037200e42d4863b0a16144400180b100b224cc0578141061245da0a0c1cb036d02c609a82190372050403280390c5a167c05881ed015e28145a8824c816306e49c08065007204d44e782850161019601c80030372019409a863b0a1614440b480af12660164316859f0b2e180c126c6750d5d06e601c8135031f18ec2858511000609f449982c680cb04d401c87c70f2e143428581350f8e01a403280e30aea00e40c78169050a0e5c05741b7839e15fc316863909821bc426e4135837204d409f80390e6a06dc0dc8135007209343cb939c849b165c2cf86050c8e12dc3169355118a1aba0dbc1b9026a00e4285850d036e15d211fc39b1946081465241b7827e167c2cb83f482d300e49988767140904d60dc80390b3e165c09a857f094a132c30484d90d5d04d62cf85a90a16165c0b4860506a64e0412b823f03da06dc493813506ed08fe2d4859704ae167c302850b0c8e4d245e0895b064a0f220b4c50b0a1a05a42ba41fd8b3e165c3028107069e1abc0e5c33d22ed06e62cb803900ea0d842d3863b09a203bc0018107058647aca5f403989e600e20b4c3bb06a500e62788038811b142c2868a7d084500e627a80390ece102404641358a1a142c2ba816902ee00ac602408d815e00e60dc939503724cc412d84e500ea00a4316859f0c7618cc28585970a1a14443138045026a08fc49980d3049a01643ce80390546180c9aa81fd0d66042c0848c2700d2005411a809b03960f7c23691751196156c046832319290a8e3cc8069021509360dc9331047e167c2cb824d0c0618b42cf83410d2a234a126c1b9266208fc06981410a16167c286857506020e5a11fc5a90b2e0ffc9c08257212209c20dcc1b906c6041a0dcc107008a093412d859f0b5218ec28585970a1a1444260823f12661cec16382350372180c20e936f2106156c20882a2883b1cec31d8341239e05820dcc63b058e142c28681b90ae908fe03a83610b3e142c2cb850d0c1215d4323841d084608fc3a7802b19c605d461f44238a161434546441d8a1a142c2cf85970c1215d46758411991a05d462244098982133a1ffc59f0a16165c28686090aea191c38b43fd80a601440d743f789fe1c8a1e4c075192a145467541fd879208240fe8ca48793335c0fd8cb4873f) (q (ReplayFast.packedGroup 6 0x2cc5de8b630076273403587e30e221684521406b89922d8c4e680fd06462cbc0548bbd016e0b7c2af915512aa160c5d893ad050a448c2d28259176e0fec94d865b00d60584556814f065e194c6e5845d1b8901ae1c08d948077004c2648b2f01522d8c070803b12aa0c942e1838b155a1a1414c92c50cc2121403f8def07a22fea01dc4c9165e02a45de8b63275a0a145e285e50c16096437e835317622edc2aa83fb2536070c83282e5056e16ec32d8bfb0cfe37cc2318d908017054400380b3018a491c86787e70f26441436d878d0eda1e3c3d587570f460b2c26483df09ca027c2f6810b001604942358131050a0964044818101fa1a944c9400b818a0b2c0a892470f1e1e8c3d58793220a433c3f3810b0bda1b6c3c687110eda1d5c226846d07be139409683cf02624eb41428bab023a526c11589d10b46179430583532536025404b8327258a0e0410b855500d6002c061875502461c3c05491f706fe0e840d9842f06be1d843b280210d9e1f0c06e81170d46168401d4131889a05445fe88ff22aa03f4431870f23ee05f41aa81a70e7104b65a489ab0b422872085c10b0d4a2e7c48f41258d4a2a0a085c01301c21a1414c8485258a01fc33083d1021604941428bc513a2182c0e1855525e62f548ad8a54824b25bc4b4891106ca456c05486771bed042e5a48b43126e28749588bc51679027e0a892470f26441404f81110d4a2b1204fc151248e433c3f3878f0eae1e8c165869d013e2f745a4896f158e0e349fc8bdb096a47dc0e185ef25e503160a880b717022c64996878f219e1eac3f382df128605fc9d682850bca182c5bd855522b628aa04fc1510b6e0314226864b248e027c3c690cf0e061d5c3f3855f13560f3c4c180a923ee0cd40d985f504de09a42c782db05ad03160a88b1913724cb484c855e817f17644a940b78c86192c5c040b3800e132427140a18656403a04fc78f21cd00ee8ad89e2800f02dc00340198532006403f803b12ad023633685e9146d00ee08885ef018900a618e8325123900661629034800f0234003803b22ee133c00c82850c161e0c4d14019805202d404f80a1003251fa014c0bf005100ee0468007099e134c01d828513a21e0c305403b899e130425e803b016600ec09a40b38212042c00e80b2823b4eb41428ba713a1041e1918c06816701a41ba408d811a001c1b084cf09a6041c1b085b70d321a745c080b316922b1c58585410e9a2f72083c4b724121aec5bf8b09158a2e8c2e0831d23860df2046c4cf09820444046869d0d3202cc4b6403983ce00e2064c1e715a1001e00380b789aa133a01cc61f007102be14a85908123038c43d80a907c2345468981851a2d001e09684cf015e139426084bd0bda001c11a93ad050a16942f2860b258202444d1812506a62e7c83280c325ee4fe41c08929024623340ee8851004a05d40b7870d03f23c12048d3ad0b4a2e7c14293f913a22eac1c08fd1019205ac048823b04c63d840398f1e800f001c05b80bf82621fb205bc03b023a09045fe88f5064e04d44bd933f07021fcc1a9821f0e064842014c33f016d001e014833f016e001c05a40b7a72a02fa014c03b0bda04d49ca86630216042499f807100ce048400d82a1016e22ec143887b03d600a41d388df1126041c33d899b085e282c3b082e70d6d04d611980b48077004c90e854905324b44339830f224600ea098c325063a2faa01dc03b18960d0402c412d89a6133a092c0c9239642c4a48411da96a0784157410780fe49ac473887b1eea0f841eb40ed8d3a1a645de40df889e12e2060c667046d02be05780de8163289c59c8a8e815f02c40579395099e130426a86990182038c34e80b281c742c445d40b18162037e26784d5022211ca058c0af099e130452e85ef12d902be05780b1099e134c26a84c101be038c35d889301da12dc30c8ba281db1a745858b49158e107c18e8c1c81c71e947ec8b6f2876062206fd3950216042499f8061002a026c05686bb11760a1c449867b096e02ce585841f169102c626784d5011b133c260939501620a649fc830f2396087c35d8111011a22ec34e827511a22c2c5a483250df102c626784c1272a042c0848061002a02b404683810456214a057c4cf09a6133c26084d5015e02d406480b308e60244058836b27ce0d045eb40b3a7f22772057c4cf097e130434180b50166004c06480af069a0d3c1b5821d27ce034c4d8813b001617ac2b58556815f0c9c35d80ae8167032426784c10222024446686bb0eb902c60648091117902be0578c3b13ce2dfc562814f039102be34e85b7158e0e2c5c040ab84a24f9a048c11d289a047a046c8bd022101f6076813680eb4a640dd40658532189201dc80b03bd00e63338420806b2a844ff40138072015c0298013095e00d201cc03900ca343c01a80130076167c2cb80b30c0618141e082890e79019600980af0069011656c869f15c100d601c8d0b002600ec03a802906c218ec2858035141a0194687807d26e64e54152804518be00dc178889d073e4e0466a407d8072342c03a8c4308c602346878361141a167c285851120b624cc33b874116e5019603a836100722894032803a806b00e401d803500fa27940488c0280fb00e40558c031a1601d46218463011a343c03e8677263102ae046803b250e01f62cf89c0806b) (ReplayFast.packedGroup 6 0x916112868d048309ac57d872b0e064834433423f89ea07b2111c0e7023d01d6001822315122d545b6826d067a42345aa8b6d04462a24324910b0ace01d45b38a21169a482c86a407f80fe3822119c5e3214d088e51082230b0248c2111c64304d907860a7841483bf077c533831d03be299c5f48af10466280c14a832b04460bec39581e115de190c32f84d515962b94a29861b0a79088e0ef822514cd07860f085bb0b6e170c5748aed178a24820f0c1df14ce2fa45788233132a0c5c149822315da2b2c197822522961cac0f082448447265412589211596077c533831717d22bc4111866d04822bba111c1df14ce088c2e18be915e208cc18b913709aa0c9c5728157079e1cbc30d823e84972fa4578823303be299c4ca8293062e0cbc8a58fad0e56106c3ab8acb23ee091626a8ae48483280c57582e90b7108fe0ef827f14cd077e5f48af1046608fc576833d260e302488584d50c622b2c57283cf048205448ee81de84832bac5658a03156201fc054833510d108fe34e8aee8477001c282423782c2054a119cae70d3e2bba113c1e70a7242dc2e94209844a199c0f382e2803b0adc082801d0965080e7e887f082a70c740a98f4083fb08b45a241f995fe0eba0f8c64b292a0f9a057caa9170e2cac0578bb283db13c400341e9870a21920f2c69d16c1078605487030eae47dc2fa826e83bf24848dd899483bb197c1b8400b8cd6002a058c0b1096d073e50d81e71681072e102871f05dd001e279800680471aec5f340138026008a0e4c01306f1022e009808a8383004c18f41bf8026519a037c01300dd01e60098078808f004c02341bb802630e20dcc01307dd06de00989b08367004c5be419b8026447a0c7c01327d1063600984ac8313004c2014185802625220c0c01325ad05fe009825282e7004c3b8416b80261f320a0c0130cd104ee009824a826f004c127413580261952024c013009104c60098616825b004c170412580265072091c0130da5045e00984888227004c976410b80261522083c013278503fe009849e81cf004c96a40df8026118206ec01325b1031600983f0817f004c95640b78026039a059c01308f1027e009852e8103004c2d8403b802618fa00cc2f305ea1dba005c5090c42080a003c0190076002c00380b322ee135c26480bf010227cc520831d029e125479f408180261a042648115014202dc5558a770bce44440408495031a02a404f40bf97ea2a5205bc0a115561a7455440b389922a1c0a784c9161e135c5a58a87143e02a41128414803300ec0058019000d027e6da9395185d0066009833d2216132491e84d70d0202cc0f980bf0032179c1599111010215540c6809f016e28b45208a3d08960e1424a85e31f2d02de05b8b85176a125419a9488816f02dc5c489bb066a0ba43bf40b78f8a42ac8c140198032044405b80c38d3a290205fcb1b165a284c5948495066a079c7e040b78b6e02dc5c289c70896045433580fd066a14fc62a9395186d02de2db80b7232e157c47b89bb14f6473a05bc7e50f560cd40f3915b0bde3efa059c33d22162d2c5878a1f16ba025608a85db070a00e601c859080d7286416e84b68077002c26b8151000e00ec0358fad012a4cb43c990cf220a1f9c3528bef05be247448a891305ba240204ac0b7016627b450786fb120501ae26484d702a201ac0708095066e02dc2db869d265a433c3f3832f0abe264205bc32f066a27b2035c151016e01ac996878f0eae1c3c1bf8fcb101e0232059c151017e491c3c991050d4a02ca05fcb0d162e29cc2278ffb0cd6190ca5540b782a201ac996878f0f261d5c3d591050e1e1a9435a89f9070a27c4a568a9c80d701ac50c89ed0fae283a035c06b096e2c5416e8b2080d716dc035838b01672a0416e8a7480d71a7458b403b8026135c0a8868109920f7c272833d221648f40f9806b0bda179c1598fad0102444413a818d013e03fc01d80b3265a1e34867876d0fce0b7c19a890f11de2414089890681670cd4059403b81fe054401d932d0f1e433c38187570fce0b7c054920d23ee1c3c68f8e19044e0e8c932403b807602ce48182cb141d00ee01d85c3126a24ac16e892c813f423490e855d096901ae08884d709920cf491e910b03e6006407f85b7067a442c0a8869d00d64bec31891cf020e1a2c3ee87891ff64cb45914019a11a48748e4834d069e482c2ce85af27fa1cec00c8404812b054404a932d0f1e1e343c9875722121b9c04f85870b6e1a248bf91fb14322ea454e409f82a24cb486787e70f261b9c3c691090f1e1d5c1e786150abe261c4b8898923ee1134308409582a22f9482e80950b0e16dc8bf8a7e812b05443528a75130a037c4f6406b8b6e054404a806b265a1e3c86787570f561f9c2af833512fa0f8c4bb406b82a20cd403540958b6e054404a932d0f1e1e4c86786e70fce157c04f897512fa46ac4bb409f8f561d5c05491f7034217bc08a915b137d02560a8803b00d7283c4b9844d064603f40e0855e8077054401d9247219e1f9c2af89a1134a04540f3920b1da900ee58680df133d002e005800709921aec34b803b16c22cb42ef8a410cca415405f87f3275a0a143d585e50c1607945da403b82a200ec86787f521b20cec8b28a2914b20b2c2f293ad121d00ee9969247162d002e00384c900162f9c00384c90016))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae46e881911e09046611089c4822f010c02085690a9d043e438805500ae1a5c43982410d1a0eba078c385119d039e021803d007e2be2071c0f114f2057206fcd7f1ad209846b140c98bce045a00dc01b0192272c26a801b0192272c26989a9018a26444f483330036270c4bd87f30e061eac06f899b01c610d4112920d04ea444430585e51819038e35d89e881bf1aec2e080c513220ccc4bd87ef2076037c28385090c3a276c4f0831b0bca15a44e088fc81bf0f2c0628991066625ec54b87f2803709b4370826d0192272c5ff85e7130213644e180c513220cac08a866b052a08944d485e301521644139847513c2078c1bf801a819303144c889a9079e26040ab851b21f5011e0ab844f052a0cac023868705f9031600180c5067a26a405484d71386442c4f083850bb6106426a89ca818b27a406289cb02a2436c3f790cd248e26da062c9a913d2206c06281a303da03240a686c2819302a419d8981134e1fd437281a1022a134c4e140c5815227a42f0833b09a6270c4c08467022a1fd4372819e817f032ca5440b7a3ae4a1433780e6815f03ac8eb409182724e5408c829d0585022e1a5931516f1016e28280b327fd00b60d784c902be058407891ce803f06b40d5806c803719b42a940138026006c26a88d68027006c00f8013068a09d4193831d09aa01e437090ff1665006e009831d005a007c0098275064e006c02d869f21fe135c593405ba1fe2cb200dc02d003e004c19e8275064e016c1428afb0e561ca43818719044a09ac9068b29163616fc00d405b80b61bfc81d8afa80b7016c112920d1655016e34e8ec31659011e33588e8805b004c00f8295064e484a00fc013064e00b400f86e1050a011c835869f121d011e34f8a40803f00b40098341068a09d4193805b050a024426b90b10116089400f890914260c6c90680a9008d007e1128157015e0c6c481801f120d02be11285b30a56283a048ca3912160c6c2d98a1480b72864016801304ea0c9c02d408b948228d450d822502ae007a02dc69d1482286c0878a28803f113c00f402d89aa095414290b109b213540098341068a09d4193802d04da242c50a893f0bc60c6c4da80479bae380c37f867b2076383c18c91f300e500b6016869f143500b600990b1050a0d1426c8275064e0894054920d0dfe40ec928869f121e260418d831900fa01cc6eb401fa41a0f3c3c586fe80270d0419e83270026007c4fa869f13f9007e00f89fd0d3a27ea00fc28513fa240411084d713e2179c13a85c313da178c054920d0e021c1400f90b50eb20c844b880ab003627e41c29183057a105c2aa89f7083652f200fc275216227b405484d5182e164c4f9401384820cf41a2801300f242c40f684d5005a1dda00dc66d0bce1a04a198553059215b41c988170391004e19e801313f2418c1a282410036011c26b84d503da14141d8801e808f0cf40b9401ba31a006a016d39509ae07b4122401b93f205cc26b84d50732006c34e801f94fe2a7406480ae803727e435a8a8103ce02a46fa4013868a0cf41a0824121620244009910d28660834491801b1146007c05b83b501bd007e00f8827051a036c023839280270d1419e8341048202442f490b1005a209c42986d1017e016c491929900360464045801302c9016e33685e900b502fe65d866d0bd21474062805b8aa60d6405f808b09aa016c22240c58cda1a0449181bd003600ec08c808b09860592016c21b068a0cf41a08241012242c4141802d0b9e120ca1d86571f96006c08c80b78116059426a80be81170a1c0dd8855131d011e26b80be805b0a0c10d8345067a0d0412080910cda17a48588681011604941dc86571976011c05b802d036e041c840835b09b20f72016c25d045208b40169395114603ac157402d805a02fc26a81ed0726016c20940bf8dc206ec559402d89ae11ec3bd802d0296039407140b787721a0412381370a4a42040b584d7091600b445d404784360a0c32b83b90cda17a4858824106820cf41a28681018a011c09b81d121021ac4245847b017e052a023c66d0bd2090419e868128520974202852306ae06140fe80b7008d031634081b70492031484083d502c2122c20941258cda17a47e581250aa505ce46b91f0824b3f44114825d0d020a0c0c7801b031a0424023408b8bd21a041e18d2901be3f2c0e882290116097206fc2830bd21a0483a85b509ae07b484091bd036e04dc15c40918cda17a4858868101c202aca198553077232ec09280df00b20a6c04885cf1fb21cfc0c08357170600840b9820a8123049415f93950cda02aca1985e90aa60ee465d821b01c242c43c886d10302173428f81bb096e29b4048869f1565024626b84d5072629fc02d8090830314c437081bb1566135c8de4125815650cc33685e90aa60ee465d821b01c242c434081d70a42149c429828d0f221b4437081bb1566135c26a818108be29fc092809114d906ee46b84d703da0ec428240ab841a080a042c08504d9011e1a289ff0f5a06ec02380aa848b12a44ff4085810a01d2120c33d0d1a09044fc882103ce216434689f90d3e213426b84d5108a211c568884884830c743468275064e09141128240848b09d4125882d0d42286414288010b860912125c4d5104616cc4144245844a1a341938245107620cc284869f105a135441185931051) (ReplayFast.packedGroup 6 0xd141a380d703ba064c240815f263a423c10580af032e0744191832511de0a1450c869d0189074635581d0832f057c0cb8ff884170c2c15091d7164907f694281611649064e0af834503fa064c26b90b1250a2c920fec16109aa064e0fe815f068a064c7fc41b9a38e06e20c9c15f103a135c26a90b1250a05840c941fd83ba07f2101ca190d3a28d20fec8f1050a07920fdc30b0542475a0f6c2a71025079635d846a83bb0d140ee815f068e02448588b2483bb057c1a381ab068a4aa415f85610886058426a881d0c25074e34e8151029e2aaa0e6c81d187906de35d837281974a6c21381b70196073496741d19f861aac77c82d11fd507260a788248377361c0b89008836f06a4605891702e234da0d4ce471a9605e4605419f84c64c3c6db418f853a01620c6c2f31e3601620c2cc1304d9060e95987de8303140439a417382be00ca089c32f0ff5033e08980ce82d7140400340938152024a0b4c1510749055e0a88ffa824f27041e193ac82372c2c5de8b8124b22f6a022c0450d3a2b82073c4d500dd0116570811b01ce2b740228a0103ce135c56a80e715ba2b2426a8ad100dd039e56f80e715c21a5c57184d702d1039e570811b01ce2b8426a816881cf2b240378ad515c2039c08dc69715c5039e33683cf089e2b8432e864314024c1c532815729564c2a037c16b01ce2a1c50f806f023615dc49d406f96c209e4073812717e62d8c2f38fad09f601ba0b4c69f00e903fe62581370d79039e0738bf316c5039e07f833d23a642340738a1f127643b45808b5c81ff26bc1918bf316c62d8419e89af143e0ba419a8fe1128e120470480a9161d039e14c80e10d0a0cf4336906f243a039c07f835c824f26bc5438317024e2d8c3328330824f26bc0b5832b024e24ec18987290e32135c5a5811503ba2d82093c31702d2079456b8b5f0b82135c2f38fad13822d2c20d85550cd62c3c1e5812716ba15a45ad8507046505ae03a869f16c105a682881e516bd038e112852a801b00340714167801a08ea00fc00d003d022e006808a82bf003411f4019801a00620aac00d03d9001e00680068283003416a4137801a090a09ac00d0ae50496006845a824700346724117801a2d42087c00d0d99041600689668107003404140f1801a193a002c00d00090196006806481cf00340c140cf801a055204dc00d0c19021e006877c80df00343a1406d801a0dba02bc00d05a50156006843080a700343b74051801a4322026c00d0ea9010e006874680830034398403f801a1c9201ec00d0d9100ce00686c2804300340104011801a01b2007c00f001a179c14c80e10b921a04008866f028204d43b184550246057a008c00d0bce44442e486050c120f0c340833d226e442c93687cf0c5e4b040678011278a0f4c0418814802300341e182990b920b0c02c8217009a2d442bd8fd90f6204040e980210366048c1188086801f004c2f387cf24da00348e4931d01c20a2c00782f505aa14da007c29905860d34a5484fb09ea01ba006c041001a0cf4007805300a200cc0d7834e801f01040298051006606bc01e803f04820dac0b48a48801b00cc00884eb0d1a003c006815d007a014c0288033035e00fc021836b01ce004402b84cb0482136402a84471179010e0298051006606bc007800d02ba010a019c0330081010e0b389fe80671354019800d001e057c01e803f008613cc209405580222244078886a80870034007815f007a00fc1b5868d0022090419e88bd0086233c41b81e7022d00ce029805109f213d427d809b0082210401981050022014c028805500ae23045034033802200cc4484105801a003c0af803d007e004c592409b89aa0102037d08d10b64b2a019c46d001e003401e803f02be138c0198b25067a010e0a8814f1091010600888d511ca004435d4033808600fc7ab8f4f08de3ada008c06f026e004427d803d00860d14087809b0d2e02a43fe84f50686068c0208033007e0fa46db8e2108d237e47128e071c020c8c16883a303f6031c175409b826e004427d806f007a043c27a83430346049447680a908d219ec703406f826e004427a84f9013601bc021803f06761a5c44a9015202211bc77c409b824a004409b8041007a13d402e828504ce0c94406406f826e0044007800d007a00fc26984f502be2c92008c10522ba041426084c300de134c0078105001a0574092803d007e4f8c19283230136006c404810b1756274433980112705026e34b809a829701246ce409b824a21cc04d88b7020a00f48ae81a9015213046f1409b820a0494029805100860104007800d007a015402b809b0b9210d4439815d22ba134c264889728be1f5408980a90bca23641c2883f1be9026e01e810522ba00fc04d84c11491026e0288125020a4574006809b007a00fc0a5880d064a13049f1410580a200340b5809900a6003c08282ae82d700f401f805300aa04941b5833f27f20a14868406f807e01ba0a5c12517560cfa092c125026f00fc0298051035e01ba08bc041007a00fc08b8ea5031636ea092c00d00a2179c26a800f02be00f401f812506d60904888809b099e014c007810505d9049634685e700aa015c27d81250482315a092c4f5001a003c26a815f007a00fc5924117808200f401f81248103179c0404011801e003408b85e50022044c0af93f8824b)) (q (ReplayFast.packedGroup 6 0x136a00ec299003a0c3c02082f3031a010e84285608083013c029873500f10076027829901c216bc118822b045e013400e80db0082050400881db16b2016416380210682039490e401d853216942ce804f00d21e0400e80d906860154008401d8b4a0a64027859d01c2010c03487810ce2007403180ac803b1694342822b03660a642ce8781060e045c35e8353278a02f400e82c6817b0adc15740ad8532013c0c6801080d3013c03480530e6a0d3a034c04f00c60fe40d78019032d01562d2859d00b2085c302404f800a0bd42b0813f02460d4a002c299009e0b0c0a482c7042a0012027c143000a0a648a1818c808308643dd40378cee3fca015c145005500b609c813f005a064401b402d827200b409f80379a4e05bc69d402d829a051409f802d01562f44020813f006e34440b78d1c806f04fc01b918d116634ca01bc121009e00dc0b78d65231a031c6ba404f875a05bc8c68d74806f05bc01280371aca4634102867b1aea013c54c84e70f0e04540d84041827e051c69a816f1aed00b60338069003d00ae0558343026e02f41c480d1294a1bcc03b802d005601040568105116901062e881c502f619f40b08041061100ae09b80bd0de6529421a802b00a902f610680bc819b102426083eb038102f606680ab0179033609b80ab019a04cc0778110826713ec39a40ef805605e409b8133068602ac077805c822345dc2c48a06819b04dc0158179068602ac0668181026604441f441818daa45dc0f583e8819b23ec8f4931d019905e69878137815a04dc38d80ab0b12182c45a8053250e08544d14137868602ac99f80ad026e03fc18688f11816060405ec5890c1502b617b802b815a083401540ad8156083c0568063261e4ed41f440ad843a478410a8063015602b43fc88fb276a083450340ad81560e24a5293db256e42bc0c4822b09aa0792015c21d23c2018c1a180ab0056295c05691e902be281a056d29b015a24c446484510c6a13540e640ad815a074c40f40ad866e1b2c79c402b85ee08744a3834301561fe405e802b23461bd400a8001015a05e419b8c3c82f32a142f89006817b23c447d80bd090211020bbc0530e6904de2ca8773026e4eb2015cc0b13660fdc616802b147d04ce1a1931d03d504ae3898fa5055a3f9a078c3e901e205d46f18f6504c63daa078ce7b1ce2098c6ce40818d762d1a036d3e500d900f63408080806b048c0958285051202ac01a8143007a03c41de83c50b3604cc06b93e68267048c0558285025600d49ec8426824704ac1428289051602ac03c85050bfe10d421d89970bf2014c0bc8123026604040bb4179815600d20bbc34d084e058c04f4133815601e40958505086a0a144cb936b084d04ae05580f68213213c0cd40f782be01e2013c133004e090401380ab1491009e01380f7015605e207bc02700660c140ac8ef3025634fc221834100b20422013c02702ee38ec0198ef315463b2c07b823e82ef05dc019908520ee0d4a0bbc1770ac20d0c0bccaa31d9505de01990851d9605dc0bc8b07071d05e6019928b254505de5cc8ef2826700cc779929b1a7e04ae0bc81771c764214765402780663b7c7798027047a34fc1c48ecb04723b445838aa2804f00cc0ad8ef3033e3b2c013813302563c049ec8e3a804f3bcc76f803302b6067c7658233004e00cc0ad8ef306a6067e84293f7047e38ea013cef3154605dc3cf8d3f1da24f7c01381ff1dfa17d49ae83ad27b23c0207bcedf1b6e0344a5280f704c606d476b40f78ba203dc7798edf23c223840cf8ed704221ee445a8bcd1e05090676f8db704ca3be211fc1791a7d06ee0dd8f5684771a5c90d4233806e2432114c6970035084e0d581ad015604d4305420d89f6000a105cf2d0bea3d4a104d2e728e2182a0fdc45706bd07b619f819683c70cd4104419b82c6066a05bc681016d03be0af80ee83bb179c4e041d189fa05aa0cbc1970695071e18a83b2827704ec0d9419781560d3206bc5c9080102ae05581dc818b1a6c0e340ab8156031406b8347068a065c0c991370c6252a416141978156031412a419385822d545264185863a0c9448040ab815604fc10540ab81560d1c2b081dc817b02bc0fd40ab866a03141a38345017a3f84055910b20c63ecc0f38185050a159c89b92850c623b94161811517221a7c5ce4185868a442c37080c511ae2f1a055c335068e0d1405e8fe1018a02ac8318fb303ce061414290430d421a645e54185818a27e40c2831b177102ae19a8347068a02f47f080c5032602ac94281971dca09b408a8697172502ae1448285068e19c447880e101560afc40887a90a4e1ffa0cbd28524e620120c9c0c50d5d02f619a80c5068e0d1413a80bd032e064c14a914b0e561c0c10681d103c63f4485981ed0bc22ffc4ea41d181ae0742106c0d72216418c0e8c8b104bd064e0c9910b20c6455c4fc419381ae07440f682131fa2064c35741d1931a1a6c4c9419384be3edc09c928503ce00443df89f8817b0cd40c980c5068e0d1418e820d0156024416182bf017a18c40e88ed503ce27e488586af050a1ea42b48a92841b0aa44c6869f13210746168816f1e4203bc0e84197868e0d14048819704bd064e0c981390417031486f4193868a0d1c0c980ab03bb03140014197868e02aa0c9c2d9032639b41688e3483270b3c1668e2e818b) (ReplayFast.packedGroup 6 0x8c012815f010f0294040c0350826058495783530032198483b80f080b70c9c01a838302a202943c98dcd0dce05840ce8e11034605d41a9801920ee3672011c08702be008c052802509ae02041c18a4908260544054832702c6378c02d93e302ea11f40a5408789f2057c01184d7001602041c1815101520cdc02d402389ae134c0114083a31a4a04282407fa61e032a036c0cb0825016e3c787930eae1b9c8fb819d0836068c2824025a72a057c02d814d019600946ce816f1c21009602d814d004a0144245847f02be134c03684fb05da01bc0c18187056101b60368e9902de4002036c40f010d016e245815f09a6016c7a78af301d6475c4e9405b88fe057c02d806d0a0a02bc7a9406d89a611fc012815f09f601b41768f571c8e01bc0c184631e9901b627d815f09a62bcc4af405b804a014420d840f081a057c23f8505027202ac0d18025021a135c269805b035a1a5c32180230c16084c57e81990aaa2ec437186df0b761e8c35491af0a320b7c1b081c312aa01b44d1405b82be11fc28281a3004a043426b84d303321b9c3fb8bbd20aa2902028c4d709a62cbc34b8b2c804b122c23f815f09a6139403f929b15e6020c27d813901a202ac02d81511eae37347a78e471ea63cb41058025025e421c0fa820700a23d62043ce9d02de401202dc083015613ec269807f15e64a6c245847f02be11b427281511eae37347a78f5304163d341d180bb081e016a041c15f00fe4a6c2458ac109a62bcc044847f08da13940b3841b02a23c5c7ab8f4f1c8e06940d383a3004a060c7a6846306aa1ae41b49327079a0e942de909c80ff057c4af80af02be05440d44041863a1b8402b85e70d3e01fc01a82ff029e1cac88287ab0fd2455402085c708e2181452c855501064174520408389b228d48c18a1a80ff0c7457d91050fd2455414a80570dc21a7c4718727010601fc59d8b2308e2078c5a0408389b22cb203fcafb0e561c0c194822504ea004c135910b241a2d0202bc07f010e0b9434f869b09ca064c02b808317c1015e04884e50dc2064c043832f05f20cfc34f869b044a015c402807d022a0c7477440578bca1efc9128057169215a458585e301520a5c5ed40918dc2021c17980e10d3e1a6c8f181eb0bca06f404886710f7e04b402b80f90235024627284e0810f0be40f64083863a16e203fc69f0d362ffc18b882f169101c618e925a80d31824963816a80c7002c25b405b86aa016a02cc66703d100e610e81f9243d002e034803900e2011c08a844f00b21a740058063079e0cd415d406395024c145a0400b80d200e40388047022a19ac23680590d3a14cc0318a81039e0cd419e800b0522006c558807d1da9002e227800b0c962c5a038c069007216dc02c869d1436175c054811313fa0cf4885868f14b100e646b805909aa00e434e8b2c8073235c02c84d50d3a016446b803900e201a45da80a90cda17a497d8aab044a0782038c4d5148100e602c88d709aa030c03483850baa045401c406980b201a446b84d70d3a2c8a034c06911ae01642db869d09ae2a7c08984d5171101a646b80590d3a0cf426b83b1015228d419a806923a60a644a6832500fd01a600d84d7067a442c5ce81e7066a01a49408071233a001c41e40699be2419441a91e31bd2365c1558e0480b31a6434e85b70106068c02c801b0646157c3f386d9010e053403440878d3a016400d88a10106068c04880ed010e2b1c0a786e9038d024634e85b700b2006c2af87e70db20c8c04181a302a201a6374817c80b31a742f68a6100b22b1c04f851280b301a434e8a61017a020c0558299243a4fe4962834300b21614048832504f645aa034c69d14c202f42f688a10106134c5d28069010e2b1a05ec69d0bda228404181a3261e020405480bd09a62e943b580c1022a2982066c31d28e903060af8db6817b02a40a68bbd07061e4c53086e7066a0672041c69d1142020c00d832302be17b404080a9015b3844052d19d0195027e88287e917ba06da041c5ed0d3a22840af8083013e03b40528ac70fae06da052cba514c201f408a8026813f020c25884e281071a742f688a102be16dc2698bbd01020e0c3c790cf0eae1f9c2af801b010608dc563408381c2134c5de8685053202cca51816680d302840db406782d2426c1f24063879e113c2db838501821de423b405b81ea4fb200bd3f7250e005c8f2810680b31a644b740538056065a027c0a914fd01360a8814f15490106020804f148901060268a3109ae010452a404d809a013e34f8a52809b2914529804d1476010426a8a54809b288c24a85570cba0134528804114aa179c236815f142e07a48a88865149e1e341bf866d221202942a9854b28c615b40469307003e03cc40c8838809b1a7452940418d2e294a00cc019000a059c02086dd010901060028019006a312c14c830f02ce1a14066401d9c76062c6ce4019806a0a640028c4b061e182c070868527b20b0c0a48fc902aa016a002c041003a0a6400282c300321382002c04f05320014033818d009a4aa40434005800a04fc0bb4005809e001434280590032001c029819706a600cc08085f90bfe027a02cc01d00821382026c2990099015617a82f30021013e00e804109c501368f0818c8083007414c833d260e119490e81970f824c5431785af05ea00640088b590106))) (q (q (ReplayFast.packedGroup 6 0x1a7c01286bb004d00960128047010a00dc26a8b86808f021402380371432028407d404f812a27e2023c05b010900de042805b008e0214006832702a2055c3c990cf0dce1f9c01b8a19022a013c0d040378c960c7401b4047810a0034193802500b62a7418e80e2806f49242954027804e2eec012806b1745009e0128ba3010a00dc0238a1900fa04540af8026808f279c0128ba30896021419180fd096e12540f88b09099211647474037804a2e8c56280a11431009601180848027015c0624007806a004c357800700e202ac012816701b600dc14c818d051900960098025000e01c44298827008e12aa01bc00b002611ca003c07100260d0400586bb000e06dc01b86d7011e0e2c562408f812e158201bc38d0049001e00584b7013e01c41a080ab000e059c01b8d2903ae023a01bc491006e3fc204fc0130d5d02762b0833e812f4f649fc4071806a002c0098071013a12dc04b90f70156055411d93e2813b01c404b80eb0046047a038c01300e1025e04b86f500160d0405580350f5a27fc44784b701a6001c33c813d14ba086c1e28010812f02ac04b87d9000e01b204bc0ab015d023e00980250a8e12d40c78341243902267fc8e9502de3d22039c04113f901c601a86ae80cf042c5f180ce80b308746298435012e016428240638b9600640028bab27f2182408e94a502be4f9202dc33d0019011e0708685053202ca01cc88300e60802019c08f260d006e19c87ec801f018c007826d00660c8c192801b00722532019c00f04da00cc0d18155013a02b2019c047001e09b40af8ba51646138ca3a8a9f0cb20f1c0a68032808f003c136800d02be1354591809d00b62e22007c04703be003c0208a9e801f13940018805001e1b82023c5c100822a7c59192010ea61d24877904b129a02245d586e0807300e40d18b23008e2e940668a9f27f2053432c83c6808f2c8c01c807d001a0cf4193834325022a7c51a809d063a089428985e31b56380c39582d1097500e601c8155069e011c5d2833d153e0274052831d1c21011e59185df146a41543f7903b0a262a7c00c86ba80730a14031400d82be442c005800d0072011c26a805d03e648f495783370d963d22023d281069d00e6023815f09ae442c006835125ee019c1b58083231a00e43054067a26e019c8bc4047a26e019c26a815f09ae4a040fe400d815613540af800d2216135c83190b101720cbc0388623065e011c04f8fc2808f0cbc0238115165a2ca40f380a280e302ec0388a1281770cbc31140b993f202e44f889f313da16344fe40b9866a079c7b18df1031602a40518a80815f057c4ff400d82be135404786950b4a42349368309032e431483b8c0f0019024600c8102811f0cf4033c631061618c403380910cda065c8f1808f0156057c02e408f8cde12a403381550c6202445244067811e1b84033808f04a9019e00580670cda023c5e380951665028e76a832d25ee3f0433d8fb2813f2c7c0f38a10813b02a4591406780ce19b43378631067a473c4968907129a252c054833503ce02446f891e3295e381433c8e1c8123472c8ce831080cf0274336866f00ce28bc1368b8d066a089c5c7808f8122000a033c15f0cde019c0ef808f067a002c5198b21066a02a40528e1a811f179c01a911080cf171404e866d0cde019c5178b8d0442271458e406787be0cf411a866d00ce076404f84d502be48f40f98035011e037a04fc66d0cde080c00585c5164204645cd4067867a0f7c11a866d0cde18c4048807d156249ac26a8067064a023c5fb4067942228cc0338a2c813b1b8404884e50005024619e908d000a312c0558018810f29bc043869714e1021e04881df013e29ac04e89eb010e29a4531809513f2442c0af80a900b5021e043809f8d3e29ba048ca6f09ae024204ec00b14d9024634f8a6a810f135453540818722221a032c5e70026182202cc3c502920042028c29921ae0192025d015201a118c74a403f807e1544092831107b20f6c010c2a10041010e09f8acf21be524200fc01b0102006c028804b013a25cc11480430122179c04389770896125432e809f092e0f3c8a8805923521e344bc837f221219b4678854b0aa643948df856d02be20640b2801f1071027e00d822909aa010a048c0510036012c04e800b12fd012e00d82290086012c4c68971010e262408a805128c61dd486684d5092e45444c24087810e012c0424087803608a426b804280a3006c114804300a2012c26b808480a3006c1148043135a0144040c69f010901463218975130e197c47480e680971a7c00d404393261d444c1403182562a6a012c00b08e5008e2698023006200d4012815f014a01745248b2509f64abc8df860a806300c402180a900a1010e01880a3004600940af84d3010200c40118035004a135c0af84d309f613e430580a90686054402181611eae3cdc0a9867b1501010e1a18151014600d42f692c5237e0fa41928043115a3d5c75b8f371e4a02e4094867b05a2072a021c32300961a5c02189aa8097010c00d4031804600d4012815f09a611b42728091014a08cc70080c1010e068c27d84f9068611a471280311c0e0eb4063867b040a21b40254091804600d4012815f09a611b402d8091034613ec27c9281068613941198e01018211a47128e0700620eb4063867b040a226c025409189a6) (ReplayFast.packedGroup 6 0x22003c02500720c1401980070092000a003c02500720c140168007006613ec07d803700924ba201cc033007200941a180070066000c14c8561061e04fc39a88a101cd0096023834f001600940258196804b057c01f8023004a02ac87b8044804b00fc01184a902be01348c88025149101360d6834e804b00fc8c8802702be06ac012804d02b6131402780a7077e0172027c021009900fe027815f007e0132027d21d000501360198102809700d407f8343297e42344a34049800a00d400c80e7061e4214028908c804f13ec0af802712be01345b84027801613ec040807d004e015483b4045804e183c5244041805a0e1a01dc00d020500860058011801205cc00484fb09ea134c26a8001002200d4069842b00fe0144592401181d202ac069400989f213ec27a84d309aa1a0c84294a5098600d40d581ad01f600dc2ab80fd00220084339803b154e20740258009008900860d684fb006a00dc0d5815b01f603f426980112582016c26a84c30d06155c0108673007500a6005800e801b00cc26b800d001e02843408161000203840af86910446010427c84fb068600d406281ad035600dc04180e3002252bc00f81850052018c33d803080830584020804913fd01062828081011e030c21340319dce381c0c88f36803f3bcc7a081911c21004605280a30021003e26a8079008200cc01a800f098242141a1804f00a62eb40378037177e0afc018801e80a7028407a93cf0189013e00780330142025c064802b0211010600780350982065c885834f028a421498781ef006a0172007c04f032e136401980410d0200d4050809700ae030403c80950836032410f804f064e1a440078557000600ac06e91e11021003e0d18085006a02e406f813f00020b0c147805313f22fbc34f800f1502150c548404189b202140198040809f136403392f700d6017c03c40418d3e010403a800f00e62a0402c804e80eb1a7c020800f010e2a4455d91a11501017e042814506860654273873500bd01ae940807880cf1364252406396d605c47918f3505a23ad2030c343016101461a1809c808719ec014402d808e00b40018033005a08ac0af80230086002c04f80cf09c61314028820d294a03c420040518456033c0168353128e02eca0b92a3011e059a021c033007305cc081402d80164fe4016815900a218bc115908d000e00cc1c6809f00ce001406380370032018c33881d50f2e15ea016d3f9005a15844ef800b01a100b6115908d0686002c00c402b800200d404f879723c200ac016871b057e0b0c0eb86370202041c09d402d8056000401a809f232647840f587970346038406780af0b2a087c2d6822d03ae06fc01c841b01b21b04377873500aa043c1619427051e18c431e8043016203cc193857b011a0dfc03a808500a600b434f8a80805b068c2f180a9082e1d6c373819d005a05b40b88d9480a7053c181872d0d5a1b9427780930339010e19f881d115100e601a8595019500ae01a813f00861cd42d280ca8003000c000802b02c2135419f4025801600da000c053000200ac0b084c1004a009c83b881d186900960068002803b00d41a740018056058400080b520ee009a000c01d0056058c0b084c5000205fc349833e803b00ac0b084c1000e009c00090af003a002c00180250179007600580da800300ac94d80d503ee1e540b084c1000e4f7c00e8001006d00760158077013201842c4802680032594000888102ea0072000c00112c617cc43f402b80560334059815f010a01ac15786f50fb200e48c6900280d700ac06680b302be021494d8039065a01ac80140b38056033421389ff0dea4a6c01c407181a602ca026c00b011d00ae001802302be13ec01580cd02221a0400684d50d2602ac0d692852502043408580fb006e01c407192e91e82053c0a8804d0392262c1bd8086822300ac0f6410d93ae17d447340cd91e2002c066802b0006042e04f8035015a041e05081ec819b23c400580cd01e6009c60d810581ee27fa081c4df0046138a066c33f0199016635080350171009602c802480c7018c0124035806a0092033c0670049035e06b802481230244012406580ca0092021c043004904061b6802480d301a401240ff81fe0092002c005004903260648024807b00f401240198032009207bc0f7004903f6104802480e301c401240fb8426009207cd461004903d6093802481e7077401240f1823a0092077c407004903b61d7802480df01bc01240eb96ea009203cc0790049039e625802481c706e401240df826a009206dc9c10049034e57e802481a32eac01240cfa5c20092066d49b0049032e9cb8024818f274401240c59f5a0092061c1310049030682d80248137026c01240bd9346009205dc281004902e6238802481674c4401240b1a26e0092057c7c9004902b68458024814b15bc01240a38ada0092050c5e70049027e2e58024812f1724012409588720092047c4350049020621e802480fb10ec01240578c12009201bc60b004900ce0198036808f00d401b4021853e008201bc00b004b00dc012804700ae044c344925a80eb114c04040718bce4442037c035069101ae0e886ec804b009458a405b87b207ea02bc025151d009e0138196806f00940378037008e13540584047804a00dc02d81b6806f00943708074804f001c1a94025896e)) (q (ReplayFast.packedGroup 4 0x5c0af833f103a0222002c005003e48a4004833f0016003a004c005003e48a40058009001f003400740098012057c00a40098012001400f9229002e302c044801b03090056002801f2452004a004c005003e48a400b800b004a4a1c9fb809700f600f400a81850fda0ce419f808902be00242654015801600140129287012e4fdc03d803d002a475c848801f24520cfc0e64025802e002c082401f802e002c0008007020900160058035003e000c00280e6803f007c00580350b4a1674056401f801600d42d2859d002e00a403489fe802f005c0af8017003e002c07b4017804a005c567800b001a009409f80ab0266008c06980e909c500a60058078804b005c9ca929b0825005e0058017272a0094036813f015652a439a8070804b002c00680f90205005e00b939500da007e0038012802f002c00684270022040a002c00500270214009800f801601e401a800f000203840b0879723c202dc0158025032e005c34880bf295204fc56780d9013601940768857012e48fc26683b7003e00a401840178002002c03c802500564784007816101421a0415f8811002e01bc5e886ef0996302c014c043037500968f08797001600d403083430cda022c0764009810a00a40098007801600b401c8389004a0d0c00385790006083401d815f01d6) (q (ReplayFast.packedGroup 2 0x509c2629177001600d4000815d01ca00bc0878145026600dc95380d70042004a004c0030012004a001c00b0032000c004c15f0016007419f8009000a002c0488143004e059a004c009000a002c01a83530032257c4a380408013002c01a8005004e00dc0b3802327fe1ef2002c005003e4fe40058015001a) (ReplayFast.packedGroup 1 0x200140198002800b001c000c00b000200140068078800b0024000c00502c200140008077000a13148bb800b002603bc0084001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30962 : (runProg 6 (evenMask 217) (s30962,get4 s30962 0) p30962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h23 h46 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30962 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4132 u91 91),(R (R Z7750 u46 46) u94 94),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z5444 u91 91) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z6010,Z1971,Z1971⟩,⟨Z2904,(R Z6978 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z214 65),(R Z4574 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,(R (R Z5539 u103 103) u124 124),Z1221,Z1221⟩,⟨Z2224,Z6318,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7123,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z469,(R Z5088 u91 91),Z469,Z469⟩,⟨(R Z1472 u61 61),Z5698,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2495,(R Z6638 u46 46),Z2495,Z2495⟩,⟨Z3539,(R Z7283 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z5324 u91 91) u124 124),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1776,(R (R Z5787 u106 106) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2721 53),(R Z6865 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,Z7456,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4316 u91 91),(R Z7828 u46 46),(R u65 Z34 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5466 u91 91) u106 106),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z2036,Z6082,Z2036,Z2036⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7018 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z280 u78 78),Z4646,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),Z5558,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z6394,Z2267,Z2267⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7168 u46 46),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z546,Z5129,Z546,Z546⟩,⟨(R u62 Z1518 62),(R Z5721 u103 103),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2599,Z6725,Z2599,Z2599⟩,⟨Z3585,Z7323,Z3585,Z3585⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5364 u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1825 4),(R Z5811 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6901,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,Z7513,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4373,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z5485 u91 91) u124 124),Z1098,Z1098⟩,⟨(R Z2078 u103 103),(R Z6153 u46 46),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,Z7057,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R Z4682 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1336 u94 94),Z5580,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u111 Z2325 111),Z6474,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3412,Z7193,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5154 u106 106) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1637 96),(R (R Z5744 u103 103) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2648,Z6764,Z2648,Z2648⟩,⟨Z3644,(R (R Z7358 u46 46) u94 94),Z3644,Z3644⟩⟩,⟨⟨Z859,Z5386,Z859,Z859⟩,⟨(R u68 Z1862 68),Z5839,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6922 u94 94),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3830,Z7600,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4502 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1134 23),(R (R Z5507 u91 91) u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2145,Z6226,Z2145,Z2145⟩,⟨(R u57 Z3010 57),(R Z7085 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4718,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1366,(R (R Z5669 u106 106) u124 124),Z1366,Z1366⟩,⟨(R u111 (R (R Z2452 u79 79) u103 103) 111),(R Z6549 u94 94),(R u111 (R (R Z2452 u79 79) u103 103) 111),(R u111 (R (R Z2452 u79 79) u103 103) 111)⟩,⟨Z3463,Z7236,Z3463,Z3463⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5178,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1712,(R (R Z5765 u106 106) u124 124),Z1712,Z1712⟩,⟨Z2677,Z6813,Z2677,Z2677⟩,⟨Z3691,(R Z7413 u94 94),Z3691,Z3691⟩⟩,⟨⟨Z916,(R Z5409 u124 124),Z916,Z916⟩,⟨Z1937,(R Z5867 u124 124),Z1937,Z1937⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6941,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3875,(R Z7688 u94 94),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4180 u124 124),(R (R Z7759 u46 46) u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5449 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R Z2909 u128 128),(R Z6992 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z228,Z4596,Z228,Z228⟩,⟨(R u96 Z1226 96),(R Z5544 u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u111 Z2232 111),(R Z6334 u46 46),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7129 u94 94),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5094 u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1495 u94 94),Z5704,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,Z7296,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z708 15),Z5331,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1788,(R Z5793 u124 124),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z6879 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R Z7464 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4340 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2052,Z6106,Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R Z7032 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4658,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1300,Z5562,Z1300,Z1300⟩,⟨(R (R Z2291 u106 106) u124 124),Z6414,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3331,Z7177,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z555 4),Z5137,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u23 Z1564 23),(R Z5727 u103 103),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2607,Z6732,Z2607,Z2607⟩,⟨Z3593,Z7334,Z3593,Z3593⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5370 u103 103) u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1833 4),(R Z5820 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6906,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R (R Z7527 u46 46) u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4392,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,(R Z5490 u91 91),Z1105,Z1105⟩,⟨Z2082,Z6174,Z2082,Z2082⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7066,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z361 68),Z4691,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1340 u94 94),(R (R Z5653 u103 103) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2376,Z6498,Z2376,Z2376⟩,⟨Z3420,Z7197,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z592 68),Z5159,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5751 u103 103) u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2659,Z6774,Z2659,Z2659⟩,⟨Z3672,(R Z7366 u46 46),Z3672,Z3672⟩⟩,⟨⟨Z885,Z5393,Z885,Z885⟩,⟨Z1871,(R Z5844 u124 124),Z1871,Z1871⟩,⟨(R u117 Z2782 117),Z6926,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3839,(R Z7643 u94 94),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4538 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1150 23),Z5524,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2161 u46 46),Z6262,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3014 57),Z7096,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4726 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,Z5674,Z1398,Z1398⟩,⟨Z2472,(R (R Z6556 u46 46) u94 94),Z2472,Z2472⟩,⟨Z3488,(R Z7248 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z654 14),Z5186,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1734,(R Z5770 u106 106),Z1734,Z1734⟩,⟨Z2693,(R Z6825 u46 46),Z2693,Z2693⟩,⟨Z3707,Z7428,Z3707,Z3707⟩⟩,⟨⟨Z941,(R Z5416 u124 124),Z941,Z941⟩,⟨(R Z1950 u46 46),Z5962,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2843 117),Z6950,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3879,(R Z7695 u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R Z7778 u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R (R Z5455 u91 91) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R (R Z6997 u46 46) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z251,Z4608,Z251,Z251⟩,⟨(R u57 Z1239 57),(R (R Z5548 u106 106) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨(R u111 Z3256 111),(R Z7135 u94 94),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u15 Z505 15),(R Z5101 u91 91),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1499,(R (R Z5710 u103 103) u106 106),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6713,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7300,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z716 15),(R Z5337 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1805,(R Z5799 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6888,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,Z7477,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4350 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5475 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2067,Z6122,Z2067,Z2067⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4663 u124 124),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1311,Z5567,Z1311,Z1311⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z563 4),(R Z5142 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u23 Z1568 23),(R Z5733 u103 103),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2611,Z6740,Z2611,Z2611⟩,⟨Z3613,(R Z7343 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z5375 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z5827,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z6910,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3799,(R Z7578 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4406,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R Z5495 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2121 121),Z6190,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4698 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R (R Z5660 u103 103) u124 124),Z1349,Z1349⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6514,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3427,(R Z7211 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5166,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5756 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2663,(R Z6783 u94 94),Z2663,Z2663⟩,⟨Z3680,Z7383,Z3680,Z3680⟩⟩,⟨⟨Z897,Z5399,Z897,Z897⟩,⟨(R u53 Z1887 53),(R Z5851 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2789 117),Z6933,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3858,(R Z7647 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4544 u103 103) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u23 Z1154 23),Z5531,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2210 u47 47),(R Z6278 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),(R Z7103 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5074,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),Z5679,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2481 111),(R Z6585 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3498,(R Z7252 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z660 14),(R Z5313 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1744,(R Z5775 u106 106),Z1744,Z1744⟩,⟨Z2704,(R Z6839 u94 94),Z2704,Z2704⟩,⟨Z3713,Z7436,Z3713,Z3713⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5422 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1959,Z5978,Z1959,Z1959⟩,⟨(R u64 Z2877 64),Z6962,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3883,(R Z7723 u46 46),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4302 u124 124),(R Z7799 u46 46),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z5460 u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2003 u47 47),(R Z6062 u94 94),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2922 57),Z7004,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4634,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1268 121),Z5553,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7154 u46 46),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5108,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1508 14),(R (R Z5716 u103 103) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2582,Z6718,Z2582,Z2582⟩,⟨Z3575,Z7305,Z3575,Z3575⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z5359,(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R Z1816 u103 103),Z5806,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2739 117),Z6895,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3763,Z7501,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4358 u91 91) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z5481 u91 91),Z1087,Z1087⟩,⟨Z2072,Z6138,Z2072,Z2072⟩,⟨(R u121 Z2942 121),Z7048,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,Z5573,Z1329,Z1329⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6454 u94 94),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7189,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z577 68),(R Z5148 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1572 15),(R Z5739 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2635,Z6746,Z2635,Z2635⟩,⟨Z3635,(R Z7353 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z845 65),(R Z5381 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z5832 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6917,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3806,(R Z7589 u94 94),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4412 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,(R (R Z5500 u91 91) u124 124),Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z6206,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3000 57),Z7077,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4708,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,(R Z5665 u106 106),Z1358,Z1358⟩,⟨(R u111 Z2439 111),(R Z6536 u94 94),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3456,(R Z7228 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z644,Z5173,Z644,Z644⟩,⟨(R u65 Z1692 65),(R Z5761 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6791,Z2668,Z2668⟩,⟨Z3686,(R Z7393 u46 46),Z3686,Z3686⟩⟩,⟨⟨Z911,Z5404,Z911,Z911⟩,⟨(R u117 Z1914 117),Z5859,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z6937,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3866,Z7662,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4561 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 Z1185 23),(R Z5535 u103 103),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u111 Z2216 111),Z6298,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 Z3070 64),Z7113,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z447 14),Z5081,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1447,(R Z5690 u124 124),Z1447,Z1447⟩,⟨(R u111 Z2487 111),(R Z6614 u46 46),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3533,(R Z7261 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u14 Z669 14),(R Z5319 u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1762 u106 106),(R (R Z5780 u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,(R (R Z6844 u46 46) u94 94),Z2715,Z2715⟩,⟨Z3721,(R Z7448 u94 94),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z976 4),(R Z5426 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,(R Z5990 u94 94),Z1966,Z1966⟩,⟨Z2895,(R Z6967 u46 46),Z2895,Z2895⟩,⟨Z3890,(R (R Z7737 u46 46) u94 94),Z3890,Z3890⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4164,(R Z7754 u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5445 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,(R Z6014 u46 46),Z1972,Z1972⟩,⟨(R Z2906 u128 128),(R Z6982 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4578 u106 106) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R Z5541 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2225,Z6322,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z5091 u91 91) u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1473 u61 61),(R Z5699 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2498,Z6646,Z2498,Z2498⟩,⟨Z3540,(R Z7288 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5326 u91 91),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1777,Z5789,Z1777,Z1777⟩,⟨(R u53 Z2722 53),Z6869,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,(R Z7457 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4328 u91 91) u103 103),(R Z7833 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5467 u91 91) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,(R Z6086 u46 46),Z2038,Z2038⟩,⟨(R u121 Z2930 121),Z7020,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,Z4650,Z281,Z281⟩,⟨(R Z1282 u91 91),Z5559,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2275,Z6402,Z2275,Z2275⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7173,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u4 Z548 4),Z5131,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R (R Z5722 u103 103) u124 124),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2600,Z6726,Z2600,Z2600⟩,⟨Z3586,Z7327,Z3586,Z3586⟩⟩,⟨⟨Z758,(R Z5366 u103 103),Z758,Z758⟩,⟨(R u4 Z1827 4),Z5813,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6902,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,Z7517,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4375,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z5487 u91 91),Z1100,Z1100⟩,⟨(R Z2079 u103 103),(R Z6154 u46 46),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7058 u94 94),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4684 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1337 u94 94),(R Z5581 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u111 Z2334 111),(R Z6478 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3413,Z7194,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z587 68),(R Z5156 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1638 96),(R Z5746 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2649,Z6767,Z2649,Z2649⟩,⟨Z3645,(R Z7360 u94 94),Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5387 u124 124),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5840 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6923,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3833,(R Z7601 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4510,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1135 23),(R Z5521 u103 103),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2151,Z6234,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z7086,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4719,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1367,(R Z5671 u106 106),Z1367,Z1367⟩,⟨(R u111 (R (R Z2453 u79 79) u103 103) 111),(R Z6550 u94 94),(R u111 (R (R Z2453 u79 79) u103 103) 111),(R u111 (R (R Z2453 u79 79) u103 103) 111)⟩,⟨Z3464,(R Z7238 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5180 u124 124),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1720,(R Z5767 u106 106),Z1720,Z1720⟩,⟨Z2680,(R Z6814 u46 46),Z2680,Z2680⟩,⟨Z3692,Z7414,Z3692,Z3692⟩⟩,⟨⟨Z917,Z5411,Z917,Z917⟩,⟨(R Z1945 u46 46),(R Z5870 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6942 u46 46),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,⟨Z3876,(R Z7690 u94 94),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R (R Z7764 u46 46) u94 94),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R Z5451 u91 91) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z6038,Z1976,Z1976⟩,⟨(R Z2910 u128 128),(R Z6993 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z242 14),Z4600,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u96 Z1228 96),(R Z5545 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2233 111),(R Z6336 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7131 u94 94),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5095 u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1496 u94 94),(R Z5706 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z7297 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z710 15),Z5332,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,Z5796,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6884,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,Z7469,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4342 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2053,Z6110,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7037,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4660,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1302,(R Z5563 u124 124),Z1302,Z1302⟩,⟨(R (R Z2292 u106 106) u124 124),Z6418,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3333,(R Z7178 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5138 u103 103) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1565 15),(R Z5728 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2608,Z6733,Z2608,Z2608⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z803 96),(R Z5372 u103 103),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1834 4),Z5822,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z6907 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R Z7535 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4394,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,(R (R Z5491 u91 91) u124 124),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6178,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7068,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u68 Z365 68),Z4692,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1342,(R Z5654 u103 103),Z1342,Z1342⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z6502,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3422,(R Z7198 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z595,Z5160,Z595,Z595⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5753 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2660,(R Z6775 u46 46),Z2660,Z2660⟩,⟨Z3674,Z7368,Z3674,Z3674⟩⟩,⟨⟨Z887,(R Z5394 u124 124),Z887,Z887⟩,⟨(R u53 Z1874 53),Z5846,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),Z6927,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3840,(R Z7644 u94 94),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4540 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1151 23),Z5525,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2162 u46 46),Z6266,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7097 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4727 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),Z5675,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u64 Z2473 64),(R Z6562 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3489,(R Z7249 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z655 14),(R Z5187 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1735,(R (R Z5771 u106 106) u124 124),Z1735,Z1735⟩,⟨Z2695,(R Z6829 u94 94),Z2695,Z2695⟩,⟨Z3708,(R Z7430 u46 46),Z3708,Z3708⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5419 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1952,Z5966,Z1952,Z1952⟩,⟨(R (R Z2857 u87 87) u103 103),Z6953,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3880,(R Z7701 u46 46),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4278,(R Z7783 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R (R Z5456 u91 91) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1998 u47 47),Z6054,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R Z6999 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z258,(R Z4609 u124 124),Z258,Z258⟩,⟨(R u57 Z1242 57),(R Z5550 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,⟨(R u111 Z3257 111),Z7139,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u15 Z506 15),(R Z5105 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1505,(R (R Z5711 u103 103) u106 106),Z1505,Z1505⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3568,Z7301,Z3568,Z3568⟩⟩,⟨⟨(R u15 Z717 15),Z5339,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1813 u103 103),Z5801,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6889,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3741,(R Z7479 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4352 u91 91),Z88,Z88⟩,⟨(R Z1070 u87 87),(R Z5477 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2068,Z6126,Z2068,Z2068⟩,⟨(R u121 Z2939 121),(R Z7043 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R Z4664 u124 124),Z334,Z334⟩,⟨Z1316,Z5568,Z1316,Z1316⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6434 u46 46),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3351,Z7182,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z564 4),(R Z5144 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1569 15),(R Z5734 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,Z6742,Z2613,Z2613⟩,⟨Z3620,Z7345,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z819 1),(R Z5377 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1848 68),Z5828,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z6911,Z2753,Z2753⟩,⟨Z3801,Z7579,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4409 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R (R Z5496 u91 91) u124 124),Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z6194 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),(R Z7072 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4705,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1352,(R Z5662 u103 103),Z1352,Z1352⟩,⟨(R u111 Z2428 111),(R Z6517 u46 46),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3430,(R Z7217 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z609 14),(R Z5169 u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5757 u106 106),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2665,Z6787,Z2665,Z2665⟩,⟨Z3682,(R Z7384 u46 46),Z3682,Z3682⟩⟩,⟨⟨Z899,(R Z5400 u124 124),Z899,Z899⟩,⟨(R u117 Z1903 117),(R Z5854 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6934,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3859,(R (R Z7648 u46 46) u94 94),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4552 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1155 23),(R (R Z5532 u103 103) u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2212 u47 47),(R Z6280 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7107,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5077 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),Z5682,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2482 111),Z6602,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3505,(R (R Z7253 u46 46) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5316 u91 91) u103 103),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1750,(R (R Z5776 u106 106) u124 124),Z1750,Z1750⟩,⟨Z2705,(R Z6840 u94 94),Z2705,Z2705⟩,⟨Z3716,(R Z7444 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5423 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1961,Z5982,Z1961,Z1961⟩,⟨Z2878,Z6963,Z2878,Z2878⟩,⟨Z3884,(R Z7728 u46 46),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4304 u124 124),(R Z7808 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z7005 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4637 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1270 121),Z5554,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7158,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z543 u91 91),Z5109,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u62 Z1509 62),(R Z5717 u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2585,Z6719,Z2585,Z2585⟩,⟨Z3577,(R Z7310 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5360 u124 124),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1817 u103 103),Z5807,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2740 117),Z6896,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3764,(R Z7502 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4360 u91 91) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5482 u91 91),Z1088,Z1088⟩,⟨Z2073,Z6142,Z2073,Z2073⟩,⟨(R u121 Z2943 121),(R Z7049 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1330,(R Z5574 u124 124),Z1330,Z1330⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6456 u94 94),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3357,Z7190,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z580 68),(R Z5149 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z5740 u103 103) u124 124),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2639,(R Z6754 u94 94),Z2639,Z2639⟩,⟨Z3637,(R Z7354 u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z849 65),Z5382,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z5834,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6919,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3808,(R Z7592 u94 94),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4418,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1126 u94 94),(R Z5502 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u106 106),Z6210,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3001 57),(R Z7078 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4710 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1361,(R Z5666 u106 106),Z1361,Z1361⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),(R Z6538 u94 94),(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,⟨Z3458,Z7229,Z3458,Z3458⟩⟩,⟨⟨Z645,Z5174,Z645,Z645⟩,⟨(R u65 Z1698 65),(R Z5762 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z6796 u94 94),Z2670,Z2670⟩,⟨Z3688,Z7400,Z3688,Z3688⟩⟩,⟨⟨Z913,(R Z5405 u124 124),Z913,Z913⟩,⟨(R u117 Z1917 117),(R Z5861 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z6938,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3868,(R Z7674 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4562 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u23 Z1186 23),(R Z5536 u103 103),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u111 Z2220 111),Z6302,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3071 64),(R Z7114 u46 46),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z453 14),Z5084,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1469 u61 61),Z5692,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u111 Z2489 111),Z6622,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3534,(R Z7274 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5320 u91 91),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1763 u106 106),(R Z5782 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u124 124),(R Z6846 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3722,(R (R Z7449 u46 46) u94 94),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z978 4),(R Z5427 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨Z2897,(R Z6972 u94 94),Z2897,Z2897⟩,⟨Z3891,(R Z7739 u94 94),Z3891,Z3891⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4166,(R (R Z7755 u46 46) u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5446 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨(R Z2907 u128 128),Z6983,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4580 u106 106) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R Z5542 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u111 Z2226 111),Z6326,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7126,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5092 u91 91) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1485,Z5701,Z1485,Z1485⟩,⟨(R Z2506 u128 128),Z6654,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3542,Z7294,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z706 15),(R Z5329 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1782,Z5791,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z6870 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,Z7459,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4330 u91 91) u106 106),(R Z7838 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5468 u91 91) u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2040,Z6094,Z2040,Z2040⟩,⟨(R u121 Z2931 121),(R Z7023 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),Z4652,(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1288,Z5560,Z1288,Z1288⟩,⟨(R (R Z2289 u106 106) u124 124),Z6406,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3317,Z7175,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z551 4),Z5134,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5724 u103 103),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2601,(R Z6727 u46 46),Z2601,Z2601⟩,⟨Z3589,(R Z7328 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5368 u103 103),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1828 4),(R Z5815 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6904,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3782,(R Z7518 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4380 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R Z5488 u91 91),Z1101,Z1101⟩,⟨(R Z2080 u103 103),Z6162,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2948 57),Z7062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4689,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1338,Z5583,Z1338,Z1338⟩,⟨(R u111 Z2336 111),Z6486,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3415,Z7195,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z589 68),Z5157,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1640 96),(R (R Z5747 u103 103) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2656,Z6768,Z2656,Z2656⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩,⟨⟨Z871,Z5390,Z871,Z871⟩,⟨(R u68 Z1864 68),Z5842,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z6924,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3835,(R Z7633 u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4512,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1137 23),(R Z5522 u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R Z2157 u46 46),Z6246,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3012 57),Z7087,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4720,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,Z5672,Z1394,Z1394⟩,⟨Z2454,(R (R Z6553 u46 46) u94 94),Z2454,Z2454⟩,⟨Z3465,Z7239,Z3465,Z3465⟩⟩,⟨⟨(R Z651 u79 79),Z5182,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1726,(R Z5768 u106 106),Z1726,Z1726⟩,⟨Z2681,(R Z6819 u94 94),Z2681,Z2681⟩,⟨Z3694,(R Z7419 u46 46),Z3694,Z3694⟩⟩,⟨⟨(R u23 Z922 23),(R Z5412 u124 124),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R Z1948 u46 46),Z5954,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2833 117),Z6944,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3877,(R Z7692 u94 94),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R Z7772 u46 46),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5453 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1983,Z6042,Z1983,Z1983⟩,⟨(R Z2911 u128 128),(R Z6995 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z243 14),Z4604,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1231 u87 87),(R Z5546 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u111 Z2234 111),Z6342,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3211,(R Z7132 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z493,(R Z5096 u91 91),Z493,Z493⟩,⟨(R Z1497 u94 94),(R (R Z5708 u103 103) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6682,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z711 15),Z5333,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1790,Z5797,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6885,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,(R Z7470 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4344 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5473 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2055,Z6114,Z2055,Z2055⟩,⟨(R u121 Z2936 121),Z7038,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4661 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1305,Z5565,Z1305,Z1305⟩,⟨(R Z2293 u124 124),Z6422,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z560 4),(R Z5139 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R (R Z5729 u103 103) u124 124),Z1566,Z1566⟩,⟨Z2609,Z6737,Z2609,Z2609⟩,⟨Z3595,(R Z7339 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u96 Z804 96),(R Z5373 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),Z5824,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z6908,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3791,(R Z7568 u94 94),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4396,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R Z5493 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6182,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7069,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z366 68),Z4694,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R Z5658 u103 103),Z1346,Z1346⟩,⟨(R (R Z2398 u78 78) u126 126),Z6506,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3424,Z7200,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z5162 u124 124),Z599,Z599⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5754 u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2661,Z6777,Z2661,Z2661⟩,⟨Z3675,(R Z7373 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z888,Z5396,Z888,Z888⟩,⟨(R u53 Z1879 53),(R Z5847 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z6928 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3841,(R Z7645 u94 94),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4541 u103 103) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1152 23),Z5528,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2189,Z6270,Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7098,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4728 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1418,Z5676,Z1418,Z1418⟩,⟨(R u64 Z2474 64),Z6570,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3493,(R Z7250 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u14 Z657 14),Z5189,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1736,(R Z5773 u106 106),Z1736,Z1736⟩,⟨Z2698,Z6834,Z2698,Z2698⟩,⟨Z3710,Z7432,Z3710,Z3710⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5420 u91 91) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1954,Z5970,Z1954,Z1954⟩,⟨Z2859,Z6957,Z2859,Z2859⟩,⟨Z3881,Z7707,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4286,(R Z7787 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z5457 u91 91) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2001 u47 47),Z6058,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2918 57),Z7001,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z264,(R Z4612 u124 124),Z264,Z264⟩,⟨(R u57 Z1248 57),Z5551,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z6362 u94 94),Z2245,Z2245⟩,⟨(R Z3259 u128 128),(R Z7141 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z5106,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1506 14),(R (R Z5713 u103 103) u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3572,Z7302,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z719 15),Z5354,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1814 u103 103),Z5802,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2737 117),(R Z6891 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,(R Z7484 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4354 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z5478 u91 91) u124 124),Z1076,Z1076⟩,⟨Z2070,(R Z6130 u94 94),Z2070,Z2070⟩,⟨(R u121 Z2940 121),Z7044,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4670,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,(R Z5569 u124 124),Z1322,Z1322⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6442,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5145 u103 103) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z5735 u103 103) u124 124),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2623,Z6743,Z2623,Z2623⟩,⟨Z3632,Z7348,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R Z5378 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5829 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),Z6912,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3803,(R Z7584 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4410 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1123 u94 94),(R Z5498 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6197,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z7074,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4706,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1353,(R Z5663 u106 106),Z1353,Z1353⟩,⟨(R u111 Z2430 111),(R Z6518 u46 46),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3451,Z7218,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z614 15),Z5171,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u1 Z1663 1),(R (R Z5758 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6788,Z2666,Z2666⟩,⟨Z3683,Z7386,Z3683,Z3683⟩⟩,⟨⟨Z901,Z5402,Z901,Z901⟩,⟨(R u117 Z1905 117),Z5856,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2809 53),Z6935,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3860,(R Z7650 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4554 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R Z5533 u103 103),Z1182,Z1182⟩,⟨(R Z2214 u47 47),Z6286,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u64 Z3057 64),(R Z7108 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z436,Z5079,Z436,Z436⟩,⟨(R u96 Z1432 96),(R Z5684 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2484 111),Z6606,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3530,Z7259,Z3530,Z3530⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5317 u91 91) u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1760 u106 106),(R Z5778 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6842 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3718,(R Z7445 u94 94),Z3718,Z3718⟩⟩,⟨⟨Z970,(R Z5424 u91 91),Z970,Z970⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u64 Z2879 64),Z6964,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3885,(R Z7733 u94 94),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4310,(R Z7813 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R Z5463 u91 91) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,Z6074,Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z7007,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z277,(R Z4638 u124 124),Z277,Z277⟩,⟨(R u121 Z1271 121),Z5555,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,Z6382,Z2264,Z2264⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7159 u46 46),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5112 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5718 u103 103),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2597,(R Z6721 u94 94),Z2597,Z2597⟩,⟨Z3579,(R Z7316 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5362,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1818,(R Z5808 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z6897 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7508 u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4366 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5483 u91 91),Z1090,Z1090⟩,⟨Z2076,Z6146,Z2076,Z2076⟩,⟨(R u121 Z2944 121),Z7053,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4678,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1334,Z5576,Z1334,Z1334⟩,⟨(R u111 Z2322 111),Z6462,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3359,Z7191,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z581 68),(R Z5150 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1583 96),(R Z5742 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2645,Z6759,Z2645,Z2645⟩,⟨Z3641,(R Z7356 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),Z5383,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z5836 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6920,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3809,(R (R Z7593 u46 46) u94 94),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4480,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1127 u94 94),(R (R Z5503 u91 91) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,Z6214,Z2138,Z2138⟩,⟨(R u57 Z3002 57),Z7080,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,(R Z4712 u124 124),Z387,Z387⟩,⟨Z1363,(R Z5667 u106 106),Z1363,Z1363⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z6542 u94 94),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3460,Z7232,Z3460,Z3460⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5175 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5763 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R Z6808 u94 94),Z2671,Z2671⟩,⟨Z3689,(R Z7401 u94 94),Z3689,Z3689⟩⟩,⟨⟨Z914,Z5407,Z914,Z914⟩,⟨(R Z1919 u103 103),(R Z5863 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6939,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3873,(R Z7678 u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4563 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R Z5537 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2221 111),Z6306,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3072,(R Z7118 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z459 14),(R Z5085 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1470 u61 61),Z5694,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2491,Z6630,Z2491,Z2491⟩,⟨Z3536,(R Z7279 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5322 u91 91),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1764 u106 106),(R (R Z5783 u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2717 u124 124),Z6850,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3724,(R Z7451 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5428 u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨Z2898,Z6973,Z2898,Z2898⟩,⟨(R Z3962 u124 124),(R Z7743 u94 94),(R Z3962 u124 124),(R Z3962 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4178 u124 124),(R Z7757 u94 94),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5447 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2908,(R Z6988 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z225,(R Z4586 u106 106),Z225,Z225⟩,⟨Z1224,(R Z5543 u106 106),Z1224,Z1224⟩,⟨(R u111 Z2228 111),Z6330,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z7128 u94 94),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5093 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R Z5702 u124 124),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3543,Z7295,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z707 15),(R Z5330 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1787,Z5792,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6874 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z7463,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4334 u91 91),(R Z7844 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z5469 u91 91) u106 106),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2044,Z6102,Z2044,Z2044⟩,⟨(R u121 Z2932 121),(R Z7027 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z290 15),Z4656,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1299,Z5561,Z1299,Z1299⟩,⟨(R Z2290 u106 106),(R Z6410 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),(R Z5135 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R Z5725 u103 103),Z1553,Z1553⟩,⟨Z2602,Z6731,Z2602,Z2602⟩,⟨Z3591,(R Z7333 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5369 u103 103),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1831 4),Z5819,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z6905,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,(R Z7522 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4388,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5489 u91 91),Z1103,Z1103⟩,⟨(R Z2081 u103 103),Z6170,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2949 57),(R Z7064 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4690,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1339 u94 94),(R Z5585 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,(R Z6494 u94 94),Z2346,Z2346⟩,⟨Z3417,Z7196,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z590 68),Z5158,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),(R Z5749 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,(R Z6769 u94 94),Z2658,Z2658⟩,⟨Z3671,Z7365,Z3671,Z3671⟩⟩,⟨⟨Z882,Z5392,Z882,Z882⟩,⟨Z1865,Z5843,Z1865,Z1865⟩,⟨(R u117 Z2780 117),Z6925,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3837,(R Z7639 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4536 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1146 23),Z5523,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z2159 u46 46),(R Z6254 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3013 57),(R Z7091 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4725 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1396,Z5673,Z1396,Z1396⟩,⟨(R u64 Z2471 64),(R (R Z6554 u46 46) u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3467,(R Z7244 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u14 Z653 14),(R Z5184 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1729,(R Z5769 u106 106),Z1729,Z1729⟩,⟨Z2692,Z6820,Z2692,Z2692⟩,⟨Z3696,(R Z7424 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u23 Z935 23),Z5414,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1949 u46 46),Z5958,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2834 117),(R Z6949 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3878,(R (R Z7693 u46 46) u94 94),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u91 91),Z7777,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6996 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z248 14),Z4606,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1235,(R Z5547 u106 106),Z1235,Z1235⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7133 u46 46) u94 94),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z5099 u91 91) u124 124),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1498 u94 94),(R (R Z5709 u103 103) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z7299,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z713 15),Z5336,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1799,Z5798,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6886,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R Z7475 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4346 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5474 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2056,Z6118,Z2056,Z2056⟩,⟨(R u121 Z2937 121),Z7040,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4662 u124 124),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1310,Z5566,Z1310,Z1310⟩,⟨(R (R Z2294 u106 106) u124 124),Z6426,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z561 4),(R Z5141 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R Z5731 u103 103),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2610,(R Z6738 u94 94),Z2610,Z2610⟩,⟨Z3596,Z7341,Z3596,Z3596⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5374 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z5825 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6909,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3792,(R Z7574 u46 46),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4398,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R Z5494 u91 91),Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z6186,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z7070,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4696,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5659 u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z6510,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3425,(R Z7205 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5165,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5755 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2662,Z6782,Z2662,Z2662⟩,⟨Z3677,(R Z7379 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z895,Z5398,Z895,Z895⟩,⟨(R u53 Z1885 53),Z5849,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),Z6930,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3854,(R Z7646 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4542 u103 103) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1153 23),(R Z5529 u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2198,Z6274,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z7102,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5073 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1419 u32 32),(R Z5677 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6581,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3495,(R Z7251 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z658 14),(R Z5191 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1738,(R Z5774 u106 106),Z1738,Z1738⟩,⟨Z2699,(R Z6835 u46 46),Z2699,Z2699⟩,⟨Z3712,(R Z7434 u94 94),Z3712,Z3712⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5421 u91 91) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u64 Z2876 64),(R Z6961 u94 94),(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3882,(R Z7708 u46 46),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4298,(R Z7792 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5458 u91 91) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2002 u47 47),(R Z6061 u94 94),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2921 57),Z7003,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z270,Z4620,Z270,Z270⟩,⟨(R u57 Z1250 57),Z5552,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7148 u46 46),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z517,Z5107,Z517,Z517⟩,⟨(R u62 Z1507 62),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2581,Z6716,Z2581,Z2581⟩,⟨Z3574,(R Z7303 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z722 15),Z5356,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1815,(R Z5804 u124 124),Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z6892,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7491 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4356 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,(R Z5480 u91 91),Z1082,Z1082⟩,⟨Z2071,Z6133,Z2071,Z2071⟩,⟨(R u121 Z2941 121),Z7047,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4672,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,Z5571,Z1328,Z1328⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6450,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3353,(R Z7184 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z574 68),(R Z5147 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u23 Z1571 23),(R Z5737 u103 103),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2634,(R Z6744 u46 46),Z2634,Z2634⟩,⟨Z3633,(R Z7349 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5379 u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z5831,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6913 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3805,(R Z7588 u94 94),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4411 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1124 u94 94),(R Z5499 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7076,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z377 68),Z4707,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1355,(R Z5664 u106 106),Z1355,Z1355⟩,⟨(R u111 Z2433 111),Z6526,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3452,(R Z7223 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z615 15),Z5172,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),(R Z5760 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z6789 u46 46),Z2667,Z2667⟩,⟨Z3684,(R Z7388 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z908,Z5403,Z908,Z908⟩,⟨(R u117 Z1907 117),(R Z5857 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6936 u94 94),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3861,(R Z7656 u46 46),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4556 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1183 23),(R Z5534 u103 103),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R Z2215 u47 47),Z6294,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3069 64),Z7109,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z440,Z5080,Z440,Z440⟩,⟨(R (R Z1444 u91 91) u124 124),Z5686,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2485 111),Z6610,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3531,Z7260,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z666 14),(R Z5318 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1761,(R Z5779 u106 106),Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z6843 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3719,(R Z7447 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z973 4),(R Z5425 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1965,(R Z5989 u94 94),Z1965,Z1965⟩,⟨Z2892,Z6966,Z2892,Z2892⟩,⟨Z3886,(R Z7735 u94 94),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4314 u91 91),(R Z7823 u46 46),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5465 u91 91) u106 106),Z1023,Z1023⟩,⟨Z2033,Z6078,Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z7009,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4640 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5556 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2266,(R Z6386 u46 46),Z2266,Z2266⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7165,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5114,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u14 Z1517 14),(R Z5720 u103 103),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2598,Z6722,Z2598,Z2598⟩,⟨Z3583,(R Z7322 u94 94),Z3583,Z3583⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5363 u103 103) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1822 4),Z5810,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6899,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R Z7512 u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4368 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R Z5484 u91 91),Z1093,Z1093⟩,⟨(R Z2077 u103 103),Z6150,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2945 121),Z7056,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4680,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1335 u94 94),(R Z5578 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u111 Z2323 111),Z6470,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3373,(R Z7192 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z583 68),(R Z5153 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5743 u103 103),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2647,(R Z6760 u46 46),Z2647,Z2647⟩,⟨Z3642,(R Z7357 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),Z5385,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z5838,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6921,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3823,Z7599,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4498,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1128 u94 94),(R Z5505 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,(R Z6218 u46 46),Z2140,Z2140⟩,⟨(R u57 Z3003 57),Z7083,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4717,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,(R Z5668 u106 106),Z1364,Z1364⟩,⟨(R u111 (R (R Z2451 u79 79) u103 103) 111),(R Z6546 u94 94),(R u111 (R (R Z2451 u79 79) u103 103) 111),(R u111 (R (R Z2451 u79 79) u103 103) 111)⟩,⟨Z3462,(R Z7234 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5177,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1706,(R Z5764 u106 106),Z1706,Z1706⟩,⟨Z2675,Z6809,Z2675,Z2675⟩,⟨Z3690,(R Z7407 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z915,Z5408,Z915,Z915⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6940,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3874,(R Z7683 u46 46),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4566 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),(R Z5538 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u111 Z2222 111),(R Z6310 u94 94),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3076,Z7119,Z3076,Z3076⟩⟩,⟨⟨Z464,Z5087,Z464,Z464⟩,⟨(R Z1471 u61 61),Z5697,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2493,Z6634,Z2493,Z2493⟩,⟨Z3538,Z7281,Z3538,Z3538⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5323 u91 91),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1765,(R Z5785 u106 106),Z1765,Z1765⟩,⟨(R Z2718 u124 124),(R Z6852 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3725,Z7455,Z3725,Z3725⟩⟩,⟨⟨(R u4 Z982 4),(R Z5430 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z6006,Z1970,Z1970⟩,⟨Z2901,Z6976,Z2901,Z2901⟩,⟨Z4126,(R (R Z7744 u46 46) u94 94),Z4126,Z4126⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30962 ok30962)
