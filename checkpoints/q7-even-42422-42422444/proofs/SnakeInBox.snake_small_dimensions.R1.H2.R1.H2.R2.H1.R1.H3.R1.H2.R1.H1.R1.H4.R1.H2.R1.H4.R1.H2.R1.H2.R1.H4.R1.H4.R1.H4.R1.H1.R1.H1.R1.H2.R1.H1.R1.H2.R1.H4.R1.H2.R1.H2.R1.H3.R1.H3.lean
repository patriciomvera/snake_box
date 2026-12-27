import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s29802 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182333963) (lf 90117) (lf 90117)) (node (lf 1333091880732491784) (lf 8486421102795223040044) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886822541) (lf 1130494775867523092) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 7969849206241004863510) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 1026938369496236039) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 8486511180285328752694) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1130514568956166192) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711431637323710524) (lf 7969903258232626429990) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10403111059) (lf 8412616103305648078876) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 9150548940839411433544) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 8781397851398063046664) (lf 52232909905947) (lf 52232909905947)) (lf 3162411)) (node (node (lf 6375596059) (lf 125351036928040) (lf 6375596059) (lf 6375596059)) (node (lf 126458200129730) (lf 1008923971389489238) (lf 126458200129730) (lf 126458200129730)) (node (lf 59930162520133) (lf 6494019602851450667020) (lf 59930162520133) (lf 59930162520133)) (lf 3391845))) (node (node (node (lf 1335435) (lf 94567328858156) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 1035922479141044268) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966989007) (lf 1130507970141470742) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 6494019610548032061466) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 1117019160754192486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 954875276826345530) (lf 12282388627) (lf 12282388627)) (node (lf 14564384979) (lf 1130522266477199422) (lf 14564384979) (lf 14564384979)) (node (lf 3219847) (lf 936849889374634032) (lf 3219847) (lf 3219847))) (node (node (lf 954848892909928580) (lf 9150539909450900865052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644392003) (lf 954875278302806092) (lf 6644392003) (lf 6644392003)) (node (lf 6241820701) (lf 909828288926007304) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 1843357) (lf 963886874261880872) (lf 1843357) (lf 1843357)) (node (lf 1712329) (lf 8486529217773582450784) (lf 1712329) (lf 1712329)) (node (lf 1612353544697692198) (lf 7453367388276404027404) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 100062672109579) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 1008906378532044854) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 1130525562596212762) (lf 14027448525) (lf 14027448525)) (node (lf 1126035161941164210) (lf 828753601907441700) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695883) (lf 7379472334386467536924) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 117654858416186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 6051162634893771505672) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 972885284000301124) (lf 3244301) (lf 3244301))) (node (node (lf 153937533648916) (lf 8486529180390187106332) (lf 153937533648916) (lf 153937533648916)) (node (lf 55531042021381) (lf 8486529206778466173004) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087583) (lf 8781623031379431981064) (lf 6376087583) (lf 6376087583)) (lf 3244363)) (node (node (lf 12013887651) (lf 1117018059967332392) (lf 12013887651) (lf 12013887651)) (node (lf 58829174300739) (lf 138002266234954) (lf 58829174300739) (lf 58829174300739)) (node (lf 1892553) (lf 828755799856988180) (lf 1892553) (lf 1892553)) (lf 3187075))) (node (node (node (lf 4899086345) (lf 109960491647048) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 918834386655871030) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1130517866820010022) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 8191327236412815376420) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187977) (lf 8486322014807327686684) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 136347495776314) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509781) (lf 7969669054559328321544) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195163) (lf 8781650092559614853200) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 94565113888808) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321433) (lf 6272568601973985820684) (lf 15101321433) (lf 15101321433)) (lf 3359067)) (node (node (lf 56628540153895) (lf 94564040261676) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355929156955920744490) (lf 7010456384819777716246) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 9328459783)))) (node (node (node (node (lf 286727) (lf 9328869416) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 954857685043019820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 1130507970007253012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 7969876227838769135638) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 24740957921293) (lf 125353654517850) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450159) (lf 9150611981338590085174) (lf 1450159) (lf 1450159)) (node (lf 121510599237781) (lf 1130534360165761072) (lf 121510599237781) (lf 121510599237781)) (node (lf 16779149532) (lf 7969786166841337839658) (lf 16779149532) (lf 16779149532))) (node (node (lf 7748434236364146507923) (lf 918820091930968092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292335) (lf 1117002666804461640) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955625000986) (lf 7674611221371986198536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326251)) (node (node (lf 1302683) (lf 954873077803057192) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 9150621006130030886998) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076771388835266596) (lf 7969759128750899150860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539301))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 8486511174787770613804) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714443) (lf 1130525562327777302) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 8191120065332397817882) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 85765799608348) (lf 647185) (lf 647185)) (node (lf 12416491669) (lf 1035940071326974010) (lf 12416491669) (lf 12416491669)) (node (lf 14564384919) (lf 1130534361507938372) (lf 14564384919) (lf 14564384919)) (node (lf 3293443) (lf 7969849220534656024624) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 8486466129995403804700) (lf 5838921751) (lf 5838921751)) (node (lf 15235326147) (lf 8412679180088710447180) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 1071957875511640072) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 2617548835) (lf 1117009263874179112) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 9150621011627589025888) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 8781559983183671934988) (lf 1958119) (lf 1958119)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 112159514787898) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 7527172402059630149686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556937) (lf 1130500274499485732) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 7010528450110397169700) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354318986) (lf 8264916049926136627228) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015777091735) (lf 126450683035706) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 7231754255613330292744) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 999913478834339920) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 9150620974244193681436) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111478853827) (lf 9150621000632472748108) (lf 117111478853827) (lf 117111478853827)) (node (lf 123160269340878) (lf 6124985642184786214924) (lf 123160269340878) (lf 123160269340878)) (lf 3178833)) (node (node (lf 55528357437477) (lf 7379517379178834346028) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 1130485978969063432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711983305) (lf 882806691967041556) (lf 16711983305) (lf 16711983305)) (lf 3416479))) (node (node (node (lf 9664798852) (lf 1008918476045942860) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130500274902138922) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7453250308979743342630) (lf 16577650871) (lf 16577650871))) (node (node (lf 1712273) (lf 918820090991296540) (lf 1712273) (lf 1712273)) (node (lf 33539064422427) (lf 8486421118188385828936) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930391) (lf 7969687068957837836296) (lf 136904298930391) (lf 136904298930391)) (lf 3326235)) (node (node (lf 10478164998020038557708) (lf 918834384642424872) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412670170696942895236) (lf 1026937270387376212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 7453160222693544607756) (lf 15101272273) (lf 15101272273)) (lf 3490139)) (node (node (lf 88859811120685952419553286) (lf 94565114003500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1130488178260787212) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 828752501456273430) (lf 7315742765) (lf 7315742765)) (lf 85771235573788)))) (node (node (node (node (lf 548883) (lf 136347495235595) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 954857686116761644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130534358286712852) (lf 5436465227) (lf 5436465227)) (node (lf 1958065) (lf 8781623039076013375510) (lf 1958065) (lf 1958065))) (node (node (lf 81000834017446539126980612) (lf 136347495645195) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450129) (lf 918844280247222330) (lf 1450129) (lf 1450129)) (node (lf 990910679573217428) (lf 138002669437008) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7449862207) (lf 936849888971980842) (lf 7449862207) (lf 7449862207))) (node (node (lf 1946329093) (lf 918820093004709916) (lf 1946329093) (lf 1946329093)) (node (lf 1564857) (lf 9150593976835685220424) (lf 1564857) (lf 1564857)) (node (lf 6510321755) (lf 7010555456314998652936) (lf 6510321755) (lf 6510321755)) (lf 3244337)) (node (node (lf 10671579287) (lf 1117002666804314152) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658452036) (lf 123152416637018) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15906676933) (lf 7969786150348663422988) (lf 15906676933) (lf 15906676933)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 900819990360948790) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 1026915280154820652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 765696606900404250) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 882806692369694746) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 85767947091996) (lf 647215) (lf 647215)) (node (lf 11946721428) (lf 1008922871206674490) (lf 11946721428) (lf 11946721428)) (node (lf 14967038103) (lf 1130534361910591562) (lf 14967038103) (lf 14967038103)) (node (lf 3514795) (lf 8191327243009885143088) (lf 3514795) (lf 3514795))) (node (node (lf 100066162565266) (lf 1026906483659063324) (lf 100066162565266) (lf 100066162565266)) (node (lf 14161633475) (lf 1026932871938129996) (lf 14161633475) (lf 14161633475)) (node (lf 1008927826794610844) (lf 7674728314962298044424) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3547567)) (node (node (lf 6644129827) (lf 123151745499176) (lf 6644129827) (lf 6644129827)) (node (lf 13490495625) (lf 1117019159479009382) (lf 13490495625) (lf 13490495625)) (node (lf 16040911075) (lf 6272568606372032331796) (lf 16040911075) (lf 16040911075)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 125351036928011) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 8412616117599299239990) (lf 3288719403) (lf 3288719403)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 8121147447) (lf 828759099465662500) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 9150359765465805717532) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 1035951066443415610) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288981) (lf 828743704423596040) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 7969876249829001691198) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 900814488306286632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 8412679184486756958292) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609909481630) (lf 7010429357724455305228) (lf 122609909481630) (lf 122609909481630)) (lf 3375445)) (node (node (lf 15369281699) (lf 8264961094718503436332) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 1130496974085505032) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930565173323) (lf 7453367392674450538516) (lf 59930565173323) (lf 59930565173323)) (lf 3539325))) (node (node (node (lf 13422952585) (lf 116557561413716) (lf 13422952585) (lf 13422952585)) (node (lf 16040452267) (lf 8412679167994082541622) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1130514568553513002) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161204) (lf 882806693175001126) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 1035913683047759900) (lf 1812111379) (lf 1812111379)) (node (lf 11584834534455804051482) (lf 954873078205808712) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136903762026697) (lf 7010501413119470108680) (lf 136903762026697) (lf 136903762026697)) (lf 3522845)) (node (node (lf 10537312397) (lf 100062672109608) (lf 10537312397) (lf 10537312397)) (node (lf 14430101705) (lf 1117009263874359380) (lf 14430101705) (lf 14430101705)) (node (lf 7181492323) (lf 6493947545257412608012) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 126456052375714) (lf 900814489514475564) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301387) (lf 1130500272888872972) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 7453250300183650320406) (lf 1941733) (lf 1941733)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 900814492802809900) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 963864885371519020) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130496975025029142) (lf 7449731147) (lf 7449731147)) (node (lf 1712305) (lf 7453223280784909303834) (lf 1712305) (lf 1712305))) (node (node (lf 112711552835717) (lf 1117015860944044043) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499315) (lf 1008916274136809530) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 1130511271360757822) (lf 1761367) (lf 1761367)) (node (lf 1720439936224313406) (lf 7969849217236121141290) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14295408787) (lf 8265096193911231774748) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 954875277229064268) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 7969786148149640167432) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 14966841503) (lf 1026932871938015272) (lf 14966841503) (lf 14966841503)) (node (lf 14564270277) (lf 1117018059967332442) (lf 14564270277) (lf 14564270277)) (node (lf 1062975421309026468) (lf 936849886958714892) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 100064886997046) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 1116987273641803820) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 1130507970409906202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 999900282681540634) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 85769020833820) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1117009263874179130) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1130525566756962392) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 999903583229689918) (lf 3211529) (lf 3211529))) (node (node (lf 1543675913) (lf 8412724189696705167388) (lf 1543675913) (lf 1543675913)) (node (lf 46734412161093) (lf 8412724216084984234060) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 7969903241739952013320) (lf 6510338135) (lf 6510338135)) (lf 3457353)) (node (node (lf 15235063971) (lf 1026943867054456872) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 137999716098084) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8781325800401094754324) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 319495) (lf 136347495383051) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 918834385582129206) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1130500274633703462) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 882806693040783396) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 7822239228152575868956) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 125351439925306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 6272568599774962565128) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 8191291228506517274698) (lf 3293463) (lf 3293463))) (node (node (lf 86871888846986) (lf 94564040146984) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111478853765) (lf 1008922871206723668) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 7969660049559096819724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490133)) (node (node (lf 15369281669) (lf 900814488306401324) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 8781623037976501747732) (lf 61030076604459) (lf 61030076604459)) (lf 3441023))) (node (node (node (lf 352267) (lf 1117009263874179083) (lf 352267) (lf 352267)) (node (lf 8781505959783715651750) (lf 1026920777310224438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 1130534359763107882) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708208312) (lf 999900283486847014) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659219) (lf 7822320292945868685340) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 9150539933640156676168) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570696) (lf 828753600028393480) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 116553870164008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909059) (lf 117654858448982) (lf 15503909059) (lf 15503909059)) (node (lf 15504007363) (lf 7969732107153134878732) (lf 15504007363) (lf 15504007363)) (lf 3473761)) (node (node (lf 22542605918217) (lf 7822338316140471222316) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1130517865075179532) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 882806692101259286) (lf 15906676909) (lf 15906676909)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 155653) (lf 100064886702120) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 918828889097732140) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1130496974890811412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 8191210135125922136086) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 117657073172566) (lf 1663115) (lf 1663115)) (node (lf 1369121227842879504) (lf 1008906379203444790) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785989) (lf 1130517867491098672) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 7969930279830390702118) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 9150485866255372320796) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 1008916274136957000) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 4228112407) (lf 7114014760) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178888) (lf 9150593984532266614870) (lf 126458200178888) (lf 126458200178888)) (node (lf 13134604257418382426180) (lf 828755799320117260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613))) (node (node (node (lf 1597579) (lf 1008900883859898412) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 94565114265644) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1130514567211335702) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 828755800259641370) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 136347495776267) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416606373) (lf 112156226453562) (lf 12416606373) (lf 12416606373)) (node (lf 14967054551) (lf 1130525565012131902) (lf 14967054551) (lf 14967054551)) (node (lf 3227907) (lf 972878686393663536) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 963856088204754972) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 9150539935839179931724) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 936849886690279432) (lf 6241755165) (lf 6241755165)) (lf 3440955)) (node (node (lf 1843345) (lf 116554273030184) (lf 1843345) (lf 1843345)) (node (lf 14027399305) (lf 1026943867457142880) (lf 14027399305) (lf 14027399305)) (node (lf 16040911075) (lf 7969876222341210996748) (lf 16040911075) (lf 16040911075)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 100064887128118) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 1026920777309962294) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1130534358689366042) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 7010510435711887654948) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 7527046286976412385308) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1117010363385823290) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 6272523563778688778248) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 936859785516154954) (lf 3260685) (lf 3260685))) (node (node (lf 153937533648904) (lf 1026906484061798428) (lf 153937533648904) (lf 153937533648904)) (node (lf 97926090784102505085681668) (lf 1026932872340865100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105784551419033653416149022) (lf 5534689831825006821388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 15235113123) (lf 1117019159478976552) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 138003608412254) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999689) (lf 7969759133148945661972) (lf 16711999689) (lf 16711999689)) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 1008916277022687304) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 9150503894947532996662) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 1130522264866586662) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 8781650068370359042084) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 819740901202378780) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 7822338331533634011208) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 8781325793804024987656) (lf 119311441764553) (lf 119311441764553)) (lf 3244315)) (node (node (lf 33537051025421) (lf 1116987273641295912) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670172896167502018) (lf 8486511196778003169364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 6493929530858903093260) (lf 15101321425) (lf 15101321425)) (lf 3391835)) (node (node (lf 88858040197222780681601030) (lf 1008900880973905964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 1130534357481406472) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8191048005539336503318) (lf 1941613) (lf 1941613)) (lf 85771235426332)))) (node (node (node (node (lf 155659) (lf 123154631229480) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 8265096202707324796972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1130514567077117972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7674755344256643710998) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 126453166162010) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1035927976967716918) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 138001461477438) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986864223) (lf 855785095679164458) (lf 7986864223) (lf 7986864223))) (node (node (lf 1220629) (lf 8265060165114212745244) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 8412724213885960978504) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955624935450) (lf 7969759126551875895304) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3457325)) (node (node (lf 1302679) (lf 109957203165224) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 1117010363385987158) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604257418382180388) (lf 828759097855049740) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359079))) (node (node (node (lf 873787397950750852) (lf 1116987274916986924) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59926672416781) (lf 1008900881645305900) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 1130534358420930582) (lf 1827023) (lf 1827023)) (node (lf 13651122103079349665842) (lf 8781415875692177211418) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647175) (lf 900805692213231644) (lf 647175) (lf 647175)) (node (lf 12349489316) (lf 1117004865827602490) (lf 12349489316) (lf 12349489316)) (node (lf 14967038163) (lf 1130517869235929162) (lf 14967038163) (lf 14967038163)) (node (lf 3318163) (lf 7969876242132420296752) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 963856089278496796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1663171) (lf 963882477557563468) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 7969849198544423469064) (lf 14832804045) (lf 14832804045)) (lf 3211583)) (node (node (lf 2885984291) (lf 1008923970718318632) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1117015860944126048) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 7969930265536739541004) (lf 16040911015) (lf 16040911015)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 116557561364538) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 7822320307239519846454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 138001058660388) (lf 14027432137) (lf 14027432137)) (node (lf 991351) (lf 7453250307880231714852) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 8412490002516081475612) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 7114276922) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 7453115184498247565320) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 1071971072872398928) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 1116978477548781596) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 1117004865827848268) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926440472734) (lf 6272559594774731063308) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211601)) (node (node (lf 55528357404677) (lf 7527091331768779194412) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385855918090) (lf 1130488177992351752) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040009) (lf 936849887495585812) (lf 2040009) (lf 2040009)) (lf 3441021))) (node (node (node (lf 109960827576452) (lf 112159515033676) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 138001058709546) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 828759099599880230) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14027202705) (lf 954848888547131420) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 918844282260521032) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762043081) (lf 6272631650169745866760) (lf 136903762043081) (lf 136903762043081)) (lf 3375389)) (node (node (lf 10537361557) (lf 100061598367784) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 7674521151578461880332) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539291)) (node (node (lf 88859811120685952352403462) (lf 1116987273641410604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 1130493675819008012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 828753600967917590) (lf 7315693645) (lf 7315693645)) (lf 918820095219302428)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 95669055742090) (lf 9150539918246993887276) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 1130488178931875862) (lf 6376005711) (lf 6376005711)) (node (lf 16040730801) (lf 6272631660065350516762) (lf 16040730801) (lf 16040730801))) (node (node (lf 112711552868493) (lf 136348770959450) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 954873077803057210) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 138003206307928) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 210014640652382) (lf 972878685991010346) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5704491029) (lf 9150503880653881835548) (lf 5704491029) (lf 5704491029)) (node (lf 1564849) (lf 9150611991234194735176) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 7231916385199915925512) (lf 6241869909) (lf 6241869909)) (lf 3309873)) (node (node (lf 12819095707) (lf 954875276826345512) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061188648968) (lf 1117015860944044122) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15906676901) (lf 855785093665898508) (lf 15906676901) (lf 15906676901)) (lf 3539303))) (node (node (node (lf 2483101701) (lf 918834388870463542) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 9150611975841031946284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523156041) (lf 1130496975293464602) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 909828290133966874) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1008892084880736284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349374612) (lf 1026937269984591930) (lf 12349374612) (lf 12349374612)) (node (lf 16577650839) (lf 1130522267685158992) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 8781650074967428808752) (lf 3547567) (lf 3547567))) (node (node (lf 117658348609682) (lf 1035913683048022044) (lf 117658348609682) (lf 117658348609682)) (node (lf 15235375299) (lf 1035940071327088716) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 11208532131) (lf 125351037190184) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 137997837049864) (lf 14564335817) (lf 14564335817)) (node (lf 15504007335) (lf 828744804740546580) (lf 15504007335) (lf 15504007335)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 125353654517818) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 900819988146356278) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1130525563267301412) (lf 14027399313) (lf 14027399313)) (node (lf 974951) (lf 7010555471708161441828) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 819740897981153308) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 123152416636986) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 7010429355525432049672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 7969930296323065118788) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 918828887084204072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907840344261) (lf 8486466160781729382484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930565173291) (lf 7674728321559367811092) (lf 59930565173291) (lf 59930565173291)) (lf 3359103))) (node (node (node (lf 1138699) (lf 1008922874092453972) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 8486466144289054965814) (lf 12819226791) (lf 12819226791)) (node (lf 51133264076869) (lf 1130517867088445482) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 85769020981276) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455803985946) (lf 8265096218100487585864) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1008925627905638600) (lf 7231862342004387381256) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162407)) (node (node (lf 14832345237) (lf 1116992771199516712) (lf 14832345237) (lf 14832345237)) (node (lf 15503843529) (lf 1008923970718351446) (lf 15503843529) (lf 15503843529)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779)) (lf 3342687)) (node (node (lf 126456052433063) (lf 8265042159511796252716) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724082829) (lf 101164465954828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941709) (lf 7969759134248457289750) (lf 1941709) (lf 1941709)) (lf 1026906486276390940)))) (node (node (node (node (lf 1335429) (lf 918828891312324652) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130500273559961622) (lf 7449862223) (lf 7449862223)) (node (lf 130857723101360) (lf 6272640667264605274138) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 112711552966797) (lf 1117015862219309152) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1026930672914726970) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130514569895690302) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 8781650071668893925418) (lf 3162371) (lf 3162371))) (node (node (lf 10537312389) (lf 8412670146501176623132) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 8265096220299510841420) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 8781442887394336833544) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 1302685) (lf 1035940071326973992) (lf 1302685) (lf 1302685)) (node (lf 1646789) (lf 126450951569498) (lf 1646789) (lf 1646789)) (node (lf 1892455) (lf 999900281742016524) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 1008906381418037302) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 900819985864540214) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 1130514567479771162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7969849208440028119066) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1116978477548240924) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 117653784674362) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 1130534362850115672) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 1071961177267748926) (lf 3227913) (lf 3227913))) (node (node (lf 5972877333) (lf 8486511165991677591580) (lf 5972877333) (lf 5972877333)) (node (lf 55530505183301) (lf 8486511192379956658252) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338127) (lf 7969930263337716285448) (lf 6510338127) (lf 6510338127)) (lf 3490121)) (node (node (lf 11476983971) (lf 123152416636968) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 138000521404464) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892581) (lf 828753600833699860) (lf 1892581) (lf 1892581)) (lf 3473785))) (node (node (node (lf 1122313) (lf 136348770959418) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 138001058676774) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 972878685588357156) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 819740900128636956) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 1117018059967332410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 828744803935240200) (lf 6510288969) (lf 6510288969)) (node (lf 3424537) (lf 8781587038866296668234) (lf 3424537) (lf 3424537))) (node (node (lf 85772310036618) (lf 1008900880973791272) (lf 85772310036618) (lf 85772310036618)) (node (lf 125908377247941) (lf 1026937269984641108) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 8191020978444014092300) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359063)) (node (node (lf 1026915284114751620) (lf 918828887084318764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1130514566271811592) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 6051225692985136201750) (lf 58830516477995) (lf 58830516477995)) (lf 3473791))) (node (node (node (lf 614411) (lf 1117009265149542484) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 100062672404534) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 138001058758704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 1071957877524906022) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 7896107269240841109532) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 963880277460566088) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454554312) (lf 7010510420318724866056) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326247)) (node (node (lf 1302559) (lf 117653516009512) (lf 1302559) (lf 1302559)) (node (lf 15503909071) (lf 1117010363385856086) (lf 15503909071) (lf 15503909071)) (node (lf 15504007331) (lf 6272640659568023879692) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 26940786663433) (lf 918828888023990316) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 1130525561656688652) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 909828289865531414) (lf 15906480301) (lf 15906480301)) (lf 94560953106439))))) (node (node (node (node (node (lf 286725) (lf 9328607272) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 9150503889449974857772) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130500273425743892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 7453367393773962166294) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 1117010363385823243) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 9150593966940080570422) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510330785941) (lf 1130522265537675312) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 8191327237512327004198) (lf 2056413) (lf 2056413))) (node (node (lf 14161207443) (lf 7822338307344378200092) (lf 14161207443) (lf 14161207443)) (node (lf 4228341791) (lf 1026930672914874440) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 828755799051681800) (lf 50033349713947) (lf 50033349713947)) (lf 3260715)) (node (node (lf 6375596055) (lf 136347495383080) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178882) (lf 1026938369899003990) (lf 126458200178882) (lf 126458200178882)) (node (lf 13134604257418382426148) (lf 7231889365801174908940) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381))) (node (node (node (lf 1335443) (lf 1035922481624170540) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 1116987273641672748) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695947) (lf 1130517865746268182) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 7010528444612839030810) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 136348770959466) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606357) (lf 1008918473160097850) (lf 12416606357) (lf 12416606357)) (node (lf 122610110881943) (lf 1130534361105285182) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 999900284157935664) (lf 3252619) (lf 3252619))) (node (node (lf 3691175955) (lf 8265105201110486532124) (lf 3691175955) (lf 3691175955)) (node (lf 13624713411) (lf 963882476483821644) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 972878683709308936) (lf 15101305045) (lf 15101305045)) (lf 3473723)) (node (node (lf 123155906789520) (lf 1008922871206674472) (lf 123155906789520) (lf 123155906789520)) (node (lf 1777865) (lf 9150612004428334268512) (lf 1777865) (lf 1777865)) (node (lf 1892579) (lf 8781532961585907662860) (lf 1892579) (lf 1892579)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1116992771199516683) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 100062672142390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448521) (lf 1130494776941264932) (lf 14027448521) (lf 14027448521)) (node (lf 958565) (lf 7969741127546529169444) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 7822194192156302082076) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 123151745499194) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 6493884492663606050824) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 999910180299456586) (lf 3293453) (lf 3293453))) (node (node (lf 153937533632520) (lf 9150611967044938924060) (lf 153937533632520) (lf 153937533632520)) (node (lf 97926681079912863791333380) (lf 9150611993433217990732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162959) (lf 5682263784414951669772) (lf 123710025162959) (lf 123710025162959)) (lf 3440973)) (node (node (lf 1351717) (lf 136347495776296) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1130480481410842632) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040037) (lf 7969786154746709934100) (lf 2040037) (lf 2040037)) (lf 3375485))) (node (node (node (lf 4899282953) (lf 954875280517398604) (lf 4899282953) (lf 4899282953)) (node (lf 11879702699) (lf 7896161326730020814902) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 1130525563401519142) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 6494019617145101828134) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940553) (lf 9150404801462079504412) (lf 14026940553) (lf 14026940553)) (node (lf 2039993) (lf 7896125307828606435400) (lf 2039993) (lf 2039993)) (node (lf 136903762043093) (lf 6272586614173472079880) (lf 136903762043093) (lf 136903762043093)) (lf 3277083)) (node (node (lf 10478164998020038606868) (lf 100059450884136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7822338331541218279556) (lf 1008922871877861460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 7010438364923710062604) (lf 15101305049) (lf 15101305049)) (lf 3440987)) (node (node (lf 88859811084653856798556166) (lf 1026915279751823404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 6272631657866327261206) (lf 7315742821) (lf 7315742821)) (lf 774704907143184412)))) (node (node (node (node (lf 286731) (lf 125353654517800) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 1130517865612050452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960177) (lf 7969903249436533407766) (lf 16040960177) (lf 16040960177))) (node (node (lf 80999653353768227677749252) (lf 9329000538) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450157) (lf 9150620988537844842550) (lf 1450157) (lf 1450157)) (node (lf 121510330671253) (lf 138002266783818) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864191) (lf 882806693443436586) (lf 7986864191) (lf 7986864191))) (node (node (lf 1946329107) (lf 8412634117704157593628) (lf 1946329107) (lf 1946329107)) (node (lf 105015575691422) (lf 8486511190180933402696) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765561280206010400794) (lf 8781415865796572561416) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522861)) (node (node (lf 1564831) (lf 1008916274136809512) (lf 1564831) (lf 1564831)) (node (lf 48933166948361) (lf 1026943867054456922) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789605) (lf 7010555458514021908492) (lf 15369789605) (lf 15369789605)) (lf 3408231))) (node (node (node (lf 1089541) (lf 100059450884103) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 9150593961442522431532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1958095) (lf 1130493676758532122) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 828759098794573850) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 918820090991149084) (lf 385055) (lf 385055)) (node (lf 12349489300) (lf 963886874261880890) (lf 12349489300) (lf 12349489300)) (node (lf 14430134423) (lf 1130522267282505802) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 9150548916650155622428) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 9150548943038434689100) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 8781505937789120135176) (lf 14832803997) (lf 14832803997)) (lf 3309887)) (node (node (lf 2886000675) (lf 1026938369496236072) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 9150621013826612281444) (lf 14564270277) (lf 14564270277)) (node (lf 2023655) (lf 8781587004781436207116) (lf 2023655) (lf 2023655)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 9328869434) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 900819987072614454) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 1130507971080994852) (lf 15101206733) (lf 15101206733)) (node (lf 8121147495) (lf 7969759141945038684196) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 8486276978811053899804) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 136347495645242) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 7674476113383164837896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 999917876880851032) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 819749693805658152) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 963886874530332756) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269340830) (lf 6493920523659648335884) (lf 123160269340830) (lf 123160269340830)) (lf 3244369)) (node (node (lf 11611185315) (lf 7822239236948668891180) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1130493675550572552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136354878750920) (lf 972878684514615316) (lf 136354878750920) (lf 136354878750920)) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 1117004867103031372) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 963870381855916086) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1130507971483648042) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7969786164642314584102) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 85767947239452) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 9150503904843137646664) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622493385) (lf 6493992579054663139336) (lf 123709622493385) (lf 123709622493385)) (lf 3440925)) (node (node (lf 10537361549) (lf 1008906378532012072) (lf 10537361549) (lf 10537361549)) (node (lf 8412670172896167501956) (lf 1035944469642133588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 6051225687487578062860) (lf 6913040483) (lf 6913040483)) (lf 3211615)) (node (node (lf 100067236438178) (lf 7527172396562072010796) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114897932) (lf 1130494775330652172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 7969741119849947774998) (lf 7315693613) (lf 7315693613)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 963864884297777196) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1130493676490096662) (lf 7449747535) (lf 7449747535)) (node (lf 1941713) (lf 6493992588950267789338) (lf 1941713) (lf 1941713))) (node (node (lf 95118293049477) (lf 1026943869671735392) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 963880277192015930) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 138003608961118) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652350) (lf 999900283755282474) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5704425477) (lf 7896161312436369653788) (lf 5704425477) (lf 5704425477)) (node (lf 1515697) (lf 1117002666804592712) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 7453277314084833198088) (lf 6241869901) (lf 6241869901)) (lf 3326257)) (node (node (lf 12819095703) (lf 112156226453544) (lf 12819095703) (lf 12819095703)) (node (lf 1477229061658451976) (lf 1035953265466703962) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15369543845) (lf 882806691430170636) (lf 15369543845) (lf 15369543845)) (lf 3359083))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1035922479409578028) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 1130500273828397082) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 936849887898239002) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 1026906483658653724) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1035944469373550650) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1130525566220091472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 909831590682116158) (lf 3383707) (lf 3383707))) (node (node (lf 117659959222418) (lf 85769021243420) (lf 117659959222418) (lf 117659959222418)) (node (lf 1613893) (lf 112157300310092) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 8781532959386884407304) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 11476967587) (lf 7114276904) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 137998105485324) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 7010438369321756573716) (lf 16577847527) (lf 16577847527)) (lf 3408249))) (node (node (node (lf 73735) (lf 126453166161978) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 9150485880549023481910) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1130534359360454692) (lf 15101206673) (lf 15101206673)) (node (lf 974935) (lf 7969786163542802956324) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 7379517370382741323804) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1117015860944044090) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 7969660047360073564168) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 8191327254005001420868) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 954857684640038952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342661) (lf 963886875604074580) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690051161) (lf 7453151215494289850380) (lf 53332690051161) (lf 53332690051161)) (lf 3424597)) (node (node (lf 15369347237) (lf 819749697295401004) (lf 15369347237) (lf 15369347237)) (node (lf 113263389532298) (lf 138001058430984) (lf 113263389532298) (lf 113263389532298)) (node (lf 59930564976683) (lf 7674755343157132083220) (lf 59930564976683) (lf 59930564976683)) (lf 3383707))) (node (node (node (lf 106507) (lf 1026937272601968724) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 9150548930943806783542) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1130522265135022122) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307144792) (lf 936849888703545382) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3422773267) (lf 1116978477548388380) (lf 3422773267) (lf 3422773267)) (node (lf 11584825526706189451290) (lf 8412670170690432434248) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570708) (lf 7969732104954111623176) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227943)) (node (node (lf 14832345229) (lf 109955995090984) (lf 14832345229) (lf 14832345229)) (node (lf 15503909065) (lf 1026938369496268886) (lf 15503909065) (lf 15503909065)) (node (lf 15369789635) (lf 7010501415318493364236) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 1035927981531652258) (lf 900814490588217388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 1130507969470382092) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7969786155846221561878) (lf 1941677) (lf 1941677)) (lf 85771235967004)))) (node (node (node (node (lf 1597573) (lf 954857688331354156) (lf 1597573) (lf 1597573)) (node (lf 33538393350187) (lf 1008900880974168108) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448523) (lf 138001058545686) (lf 14027448523) (lf 14027448523)) (node (lf 974965) (lf 828753601236353050) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 1117018059967332363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 109958276907066) (lf 1466515) (lf 1466515)) (node (lf 12618104422856315822162) (lf 1130517868430622782) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3187075) (lf 882806693846089776) (lf 3187075) (lf 3187075))) (node (node (lf 14295474325) (lf 8486457122796149047324) (lf 14295474325) (lf 14295474325)) (node (lf 6644342851) (lf 8412670172889455689804) (lf 6644342851) (lf 6644342851)) (node (lf 6510321693) (lf 855785093397463048) (lf 6510321693) (lf 6510321693)) (lf 3522871)) (node (node (lf 1843359) (lf 112157300195368) (lf 1843359) (lf 1843359)) (node (lf 13490495625) (lf 1117019159478976602) (lf 13490495625) (lf 13490495625)) (node (lf 1612353545167495266) (lf 7453340366678639755276) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539307))) (node (node (node (lf 4630683653) (lf 1026920777309929483) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 963870381587251254) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 1130517866014703642) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 8191210137324945391642) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 6715389547731715719196) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 1008923970718318650) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 1130534363252768862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 909834889216999492) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 1008892085552283676) (lf 5972877321) (lf 5972877321)) (node (lf 55531042054213) (lf 1008918473831350348) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 8781587002582412951560) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 12013854883) (lf 1117015860944044072) (lf 12013854883) (lf 12013854883)) (node (lf 58829040083011) (lf 138001460928574) (lf 58829040083011) (lf 58829040083011)) (node (lf 15504023753) (lf 7969741118750436147220) (lf 15504023753) (lf 15504023753)) (lf 3506553))) (node (node (node (lf 2751537157) (lf 918844284475113544) (lf 2751537157) (lf 2751537157)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1130507971215212582) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7969849213937586257956) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 8264961085922410414108) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 126450951569466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 7010438362724686807048) (lf 8120967257) (lf 8120967257)) (node (lf 3490073) (lf 8781623067663315697738) (lf 3490073) (lf 3490073))) (node (node (lf 86871821664394) (lf 1026915279751708712) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289221) (lf 116555346821204) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401323098192) (lf 8781316788803793485836) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424599)) (node (node (lf 1368103) (lf 954857684640153644) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 1130517864806744072) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535475786) (lf 6272586621870053474326) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506559))) (node (node (node (lf 1155211) (lf 117657073041494) (lf 1155211) (lf 1155211)) (node (lf 26941055115281) (lf 1116992771199811638) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 1130507971886301232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892989) (lf 7969849215037097885734) (lf 892989) (lf 892989))) (node (node (lf 12013707411) (lf 900805693421453340) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 8265105225299742343240) (lf 4094009373) (lf 4094009373)) (node (lf 52233044189211) (lf 7453232278088559411208) (lf 52233044189211) (lf 52233044189211)) (lf 3408169)) (node (node (lf 2080595991) (lf 6040272936) (lf 2080595991) (lf 2080595991)) (node (lf 117661570236610) (lf 8412724221582542372950) (lf 117661570236610) (lf 117661570236610)) (node (lf 1035953273856082082) (lf 828753600296828940) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795)) (node (node (lf 26940786647049) (lf 8265060173910305767468) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 1130534357749841932) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999)) (lf 94560953106443))))) (node (node (node (node (node (lf 548869) (lf 116557561364520) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 7896161321232462676012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 138001058529300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7674728322658879438870) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 123154631229530) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702701) (lf 1026920777712959542) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941725) (lf 828759099868315690) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 7896125283639350624284) (lf 12013756563) (lf 12013756563)) (node (lf 11732412989545260630046) (lf 109958277054536) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287955625001034) (lf 7231889363602151653384) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309867)) (node (node (lf 6375858207) (lf 918844280247222312) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 9150611998930776129622) (lf 1646665) (lf 1646665)) (node (lf 13134568224772871192612) (lf 7453250294686092181516) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3506533))) (node (node (node (lf 1597587) (lf 94567328989228) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1130522263792844822) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 774704900767809564) (lf 253969) (lf 253969)) (node (lf 12013838485) (lf 1026932871938015290) (lf 12013838485) (lf 12013838485)) (node (lf 16577667287) (lf 1130514570298343492) (lf 16577667287) (lf 16577667287)) (node (lf 3260675) (lf 1071957878195994672) (lf 3260675) (lf 3260675))) (node (node (lf 3691241495) (lf 8412679153700431380508) (lf 3691241495) (lf 3691241495)) (node (lf 14161584323) (lf 8265105227498765598796) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 999900281473581064) (lf 15101305037) (lf 15101305037)) (lf 3506491)) (node (node (lf 1335331) (lf 1026937269984591912) (lf 1335331) (lf 1335331)) (node (lf 1646729) (lf 1035951066711900256) (lf 1646729) (lf 1646729)) (node (lf 15504007335) (lf 7674755338759085572108) (lf 15504007335) (lf 15504007335)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1116992772475125814) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 1116992771199549494) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206735) (lf 1130496975964553252) (lf 15101206735) (lf 15101206735)) (node (lf 958549) (lf 6494019616045590200356) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 774704903854850076) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 125351037190202) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 828739306377019400) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 972891881070067792) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1035913683316555804) (lf 1269787) (lf 1269787)) (node (lf 112713432342723) (lf 1035940071595622476) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162911) (lf 6051198665889813790732) (lf 123710025162911) (lf 123710025162911)) (lf 3490125)) (node (node (lf 55528357404707) (lf 819749694074175532) (lf 55528357404707) (lf 55528357404707)) (node (lf 99739700883462732043010058) (lf 1130484879457419272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876169) (lf 855785094202769428) (lf 1876169) (lf 1876169)) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 112159514902604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130534359494672422) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1450129) (lf 900805692213379100) (lf 1450129) (lf 1450129)) (node (lf 34638710399003) (lf 8265060189303468556360) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 828747002958528520) (lf 123709622509769) (lf 123709622509769)) (lf 3293467)) (node (node (lf 10478164998020038606860) (lf 900819985864507432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412634141899923931268) (lf 9150593983432754987092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 7231799293808627335180) (lf 15101305041) (lf 15101305041)) (lf 3473755)) (node (node (lf 88859811120682653817520134) (lf 1035922479140782124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 1130485979237498892) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 6493992586751244533782) (lf 7315742797) (lf 7315742797)) (lf 819740903416971292)))) (node (node (node (node (lf 286739) (lf 9329000488) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 8486457131592242069548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1130525562193559572) (lf 1695823) (lf 1695823)) (node (lf 1958097) (lf 7969930271034297679894) (lf 1958097) (lf 1958097))) (node (node (lf 81000833945388945089052676) (lf 136347495645191) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 1116992771199942710) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217476) (lf 114361558278224) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986733119) (lf 909828291207708714) (lf 7986733119) (lf 7986733119))) (node (node (lf 5704425491) (lf 8486421093999130017820) (lf 5704425491) (lf 5704425491)) (node (lf 12819308721) (lf 1008916274808094792) (lf 12819308721) (lf 12819308721)) (node (lf 1810525) (lf 828759097586614280) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 1826975) (lf 1026930672914726952) (lf 1826975) (lf 1826975)) (node (lf 48933703852041) (lf 1035951066443415642) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909316706469) (lf 7674638245168773726220) (lf 125909316706469) (lf 125909316706469)) (lf 3424615))) (node (node (node (lf 872488965) (lf 100064886734902) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 8486529189186280128556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453277323980437848090) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 954848888546983964) (lf 647199) (lf 647199)) (node (lf 101167016476820) (lf 116554273030202) (lf 101167016476820) (lf 101167016476820)) (node (lf 16577716439) (lf 1130525565817438282) (lf 16577716439) (lf 16577716439)) (node (lf 3449251) (lf 7969930285327948841008) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 1008892084881145884) (lf 118209782210711) (lf 118209782210711)) (node (lf 1859779) (lf 1008918473160212556) (lf 1859779) (lf 1859779)) (node (lf 14832738461) (lf 7453367386077380771848) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 3422904355) (lf 1117010363385823272) (lf 3422904355) (lf 3422904355)) (node (lf 119310502109321) (lf 1117018059967381604) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 5682272796012252938260) (lf 1892519) (lf 1892519)) (lf 3539315))) (node (node (node (lf 11074183301) (lf 123154631229498) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1130514568150859812) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 8781415881189735350308) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 774704904928591900) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1026943867054456890) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 7969624018563054534664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1071978769453793374) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 94561892663336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 8265105231896812109908) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269275294) (lf 828743704692031500) (lf 123160269275294) (lf 123160269275294)) (lf 3342673)) (node (node (lf 125905692565667) (lf 819749696221659180) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1130494775062216712) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084331) (lf 7969849205141493235732) (lf 61030211084331) (lf 61030211084331)) (lf 3506557))) (node (node (node (lf 13422895236) (lf 963886877818667092) (lf 13422895236) (lf 13422895236)) (node (lf 12819226795) (lf 8265105215404137693238) (lf 12819226795) (lf 12819226795)) (node (lf 963886882651390098) (lf 1130511270018580522) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264583256) (lf 855785095410728998) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1026906483658801180) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455804051498) (lf 7896161336625625464904) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930389) (lf 828752500516749320) (lf 136904298930389) (lf 136904298930389)) (lf 3490077)) (node (node (lf 86322065875085) (lf 1026920777309929512) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430052547) (lf 9150621005030519259220) (lf 14430052547) (lf 14430052547)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 126455515504802) (lf 7822320301741961707564) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082885) (lf 1130496974353940492) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 6494019608349008805910) (lf 7315497005) (lf 7315497005)) (lf 85771235835932)))) (node (node (node (node (lf 1138821) (lf 94567328596012) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 8265105209906579554348) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1130494776001740822) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 828752501724708890) (lf 1941681) (lf 1941681))) (node (node (lf 112710479093893) (lf 123154631311456) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959840787) (lf 109957203165242) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573102740) (lf 138004682702958) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640521278) (lf 7453340383171314171946) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10537312403) (lf 954848888949997596) (lf 10537312403) (lf 10537312403)) (node (lf 12752191664) (lf 7896161338824648720460) (lf 12752191664) (lf 12752191664)) (node (lf 6241869853) (lf 7674638242969750470664) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 14966579351) (lf 1008918473160097832) (lf 14966579351) (lf 14966579351)) (node (lf 14027399365) (lf 125351439925338) (lf 14027399365) (lf 14027399365)) (node (lf 130307497435301) (lf 909828289194442764) (lf 130307497435301) (lf 130307497435301)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 963870385144250422) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292552) (lf 138001058578458) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056403) (lf 972878684917268506) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 1035913683047612444) (lf 1302673) (lf 1302673)) (node (lf 34638307680295) (lf 116555346772026) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1130534362313244752) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 972881985465417790) (lf 3178761) (lf 3178761))) (node (node (lf 117659959279767) (lf 1116978477548650524) (lf 117659959279767) (lf 117659959279767)) (node (lf 55531042021443) (lf 1117004865827717196) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338139) (lf 7674755336560062316552) (lf 6510338139) (lf 6510338139)) (lf 3408201)) (node (node (lf 12013838499) (lf 136347495645224) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 137998776573974) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 7453160227091591118868) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 188423) (lf 9329000506) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1130496976098770982) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974903) (lf 855785095276511268) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 7527091322972686172188) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1035953265466703930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 5682272789415183171592) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 8781623064364780814404) (lf 3277079) (lf 3277079))) (node (node (lf 711654513434574986) (lf 963864884028997672) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377215173) (lf 9150548947436481200212) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 7674512144379207122956) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)) (node (node (lf 125905692565637) (lf 9150404810258172526636) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 1130507969201946632) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030076801099) (lf 7969903248337021779988) (lf 61030076801099) (lf 61030076801099)) (lf 3408255))) (node (node (node (lf 221195) (lf 116557561544788) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 1008906378532306998) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 1130525563669954602) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711884985) (lf 972878685722574886) (lf 16711884985) (lf 16711884985))) (node (node (lf 5570256915) (lf 7527172387765978988572) (lf 5570256915) (lf 5570256915)) (node (lf 11584834533905444192282) (lf 954873079279550536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117012018962530504) (lf 6272640657369000624136) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3260711)) (node (node (lf 121506572181645) (lf 112155286781992) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843523) (lf 1035945568885227606) (lf 15503843523) (lf 15503843523)) (node (lf 15369789603) (lf 7453223273088327909388) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 26940786663461) (lf 9150485875051465343020) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 1130514566540247052) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 855785094336987158) (lf 15906676941) (lf 15906676941)) (lf 1116978477548142603)))) (node (node (node (node (lf 1204363) (lf 963864887586111532) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1026915279752085548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 855766400424722454) (lf 1712335) (lf 1712335)) (node (lf 958547) (lf 7453232287984164061210) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 1117018061242564708) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 1117002666804314170) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 972881980969123902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 14295408773) (lf 954848890023739420) (lf 14295408773) (lf 14295408773)) (node (lf 5570650179) (lf 8486457149184428113996) (lf 5570650179) (lf 5570650179)) (node (lf 6241820749) (lf 882806691161735176) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 1286289) (lf 1117004865827602472) (lf 1286289) (lf 1286289)) (node (lf 14564335817) (lf 136347495776346) (lf 14564335817) (lf 14564335817)) (node (lf 13208400242012121219110) (lf 7969849200743446724620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1026920779927552054) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 100061598400566) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 1130522264061280282) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 6272640672762163413028) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 774704901707366428) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1026938369496236090) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 5460866824533992112136) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 936856486981271620) (lf 3195149) (lf 3195149))) (node (node (lf 5972860937) (lf 9150593952646429409308) (lf 5972860937) (lf 5972860937)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087631) (lf 8191327221019652587528) (lf 6376087631) (lf 6376087631)) (lf 3195211)) (node (node (lf 15235080355) (lf 125351439925288) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 138001863581764) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040039) (lf 6494019607249497178132) (lf 2040039) (lf 2040039)) (lf 3539321))) (node (node (node (lf 2751602697) (lf 954873081494143048) (lf 2751602697) (lf 2751602697)) (node (lf 4228243495) (lf 8486421108292781178934) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 1130514568285077542) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 7969876235535350530084) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 8412535038512355262492) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 1117019159478976570) (lf 1515703) (lf 1515703)) (node (lf 8120901705) (lf 7453160220494521352200) (lf 8120901705) (lf 8120901705)) (node (lf 3162395) (lf 8781650089261079969866) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 1035922479140667432) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1117009263874228308) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321437) (lf 6051207673089068548108) (lf 15101321437) (lf 15101321437)) (lf 3490135)) (node (node (lf 30239321546787) (lf 963864884029112364) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928820162635) (lf 1130522262853320712) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355938164705535475754) (lf 828747003898052630) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539327))) (node (node (node (lf 1269899) (lf 1008923973604081750) (lf 1269899) (lf 1269899)) (node (lf 11215841098488869093392) (lf 8412724203990356328502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 1130511270421233712) (lf 119311307530437) (lf 119311307530437)) (node (lf 761917) (lf 7969876236634862157862) (lf 761917) (lf 761917))) (node (node (lf 14161191059) (lf 8265042150715703230492) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8412679177889687191624) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 7969741112153366380552) (lf 51133398212635) (lf 51133398212635)) (lf 3457321)) (node (node (lf 4228112411) (lf 123151745237032) (lf 4228112411) (lf 4228112411)) (node (lf 126457663258818) (lf 8486511197877514797142) (lf 126457663258818) (lf 126457663258818)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 1333088032240467976) (lf 8412634126500250615852) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121509793800333) (lf 1130488178797658132) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960551) (lf 972878684648833046) (lf 7449960551) (lf 7449960551)) (lf 94567328481320))))))
set_option maxRecDepth 524288 in
private def p29802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc341888fcf059e16ac30481ef081e108c21780251fc24014380830d059e307402b8c6b1922094406b8282a0c7289429e8a1aa0c309441298c56a08f105c823505f8a7a30a27fdc0fb1fc101be034806f017617043044fd3832a3f4a7a8c27704a601647fd840f0c12166c7a8901ea06700647944c479ea640ca5f5cc4717d62fba1dbc0e5076e01c282ecf5318e1416e02c82570d3b02cc364869d20b31c3c1425057810209bc10982191ff541563d886f4a0a7034c0678bc4a0a307dc0fd8bcc988f089c10f8c468d771ec435d504f9ea62f6a826c5d918bd412e06c8068a0931064823cf5318bd402e02b80b3201604aa822c0d701651c7e3ea871ea007034c06790031fb22f12821c0c506192fae10d8beaa08318e4316818d06220b64186503f8f861afa81ec2b51f913bfe31586811dfe1e9a3e9c6970d023bfc3e95039a06a32d2816d03517f53f6e2c2862b1fb61dfa352c04b01390e8e03d86a500b2065481a8c7703020e8c7e246a58196035c06980cf18e62f4481c8bee8747065481a8c770a06060403d80591f8e086435080b30196035c06980cf18e62f445f7902f074640b2350c21900f6016436586cd0d421a94370873f0dea07a40f282b5001e004c7db830d02a20f1c05f815f07b2022c0518beea0771f0c381503980823c82804d0090de940de02c901ea06b10ac80d503398be2f6c80f80d31ea140c636487c10d7940be03e8041013940b6035902b8d0a010402181789fb310747ec46ad81661ab436950298d9a02ca813c1951f8e0c3415a82850e1e1a7436486f3016607a40a68c2ea04b109c2a85023834e085a810c3111929407e0d681e49fb301f47ec501d84de085a80dc4b10aa1406620c90179ea63202004c079043e033c00450159ea630ea809c0451e4140460218068a01f020c20e80c8a01b1ec436a500b8daa40263d886cc9f7309cc7dc871383661aae2d781ee850702cc36882830d561c4a803cf150c351c063808c41030a304a380c17d030230a2004c25704fe3f14387800900ae1a7460c87011ea608242ec8c22a00b01dc03c8c32a007035c0698bdca00330cc0be8c189f7f01f40b88fbe9fff1e7c3724fb98c723ee416382aa9f7309cc7dc4ffd856a3fda7fdc25300b23f127eecfdd0de53f067e08fc5196e3ef47e64ff982da3f8a7fbc27f1e9e078a7fac7c10de53fce1898fee9fe31f0c3704fef8d063fb6124824d010209bc7f44feb849a3fa60da82169fcf02cc7f2c6e10f861b2a7f1c07f02b13f860c98fa89fbf03e409846f78dae1e7c37b4fdd8f821ada7edc7d50f4d3f3e0408fce9fb30fcc1ea4f3781063cda7ebc6ab0df13f563eb87978f921e5a7e9c2c902613f4637c80b30d561b427e7c26f04253f3678a8cbc9f970c4464b4fc780fe3f1a7e4c1ad03c53f1e080815c9f8b09fc7e1c0b30e1e1f043644fc181ae09fc387869d0d9202cc2088fba9f7f012404e4fbd882e3eee7a98cb09f7306341864fb7816e3ed605c830c9f6709cc7d8c1b303d93ebe1398fad836607ba7d5c64b0d2a3bb43374fa980fe05727d3c42b0aa13bbe3258eee9f4b18dc316837f070210ac25a4fa386a21c76295848e8d671acc38e4fa189ca19e27cfc1bd037e19027cec12903c237b2358c4790eb219cc35887bc9f3714742ad4f998296059235ac7b30d6a1f4c7cbc64b0d2d3e5614c82ac85c7198c17186789f27188c34b4f91836e00aa7c7c55b0c8e116c3bb875508f13e2623284e51f113e3632b86969f1711942968f89823a124238bc7d50e2d3e1e2ac8f858ea61f243ba4f8382520afa7c0c52f1eff17cc34447ab8f5618aa376c6ed0eab1ee43aa47618ec21f5437546dd8d621b727bec065099233827bdc04f03b53de63b4877d0e4d3dde3ea87609eeb1d843ea87b28d5f1abc38d82be9ee71d447b8c7d50eb53dbe148828901913db630586889ed70094013857c9ed319742628f678252127a107c26f041d3d9633785591ec71edc3dc87769ec3006401383649ebf368c1138eaa9ebb12c425581089eb7038c0344f578a4a3d5a7acc5271eaf06940c683169eab0cac1e84f538106109419583d69ea30a047a7c6f30f821c3a7a6c0bb018a06927a5c37f0cca0df27a4c0e100d53d1e2128f4586fe3d0e2d28f418b5a190279fc0c100553cf634087830f721f2a0dbc1b70372190279dc42506f93ce60418be11e6f109c1eb43b581d20ed40354f35885e0322799c0ff08dd3cc629384089e5f18bc31d84b49e5b104421e4f2b83160692794c0e100d10ebe07083af00d53c9e78a8f169e4b03e40904f238a4e1032790c3b700d93c7e2fd86889e3b038c0364f1b876201b21e8c083084a0f4278cc5670d113c5e5ed850317c13c4625a8665072d153604183251e210e5e20f839706460dfa2a4c54d018a152278ac18f0ac610842a74f1381ca0eac0354f1187de10741e84f0f883e0e8c1be4f0d88d611b431f82ab1e1707640e8802a9e13194426e86729e0f18dc782c52f0d113c0e28a83bf0bce3c0628386810ec23bfe3ea87c49dfb190c33885851df71ed43c0c7c90f011c2e11686810e161e943e64ef98c6e3bde2fd8ef58a4e1a22779c515077e1432778c5110a113bbe33886951ddb1ecc775c7d50fa53ba632184d90ce93b9e32186510ce53b96233846900553b8e288853508c2141a337c6430cdd) (ReplayFast.packedGroup 6 0x32f2858c5d9195d42be1318c78a15b030c7d850ab818a030c854c5ab0c113ef620d8fbca01340240f4509d8d2231e27e3d0a517cd324e20b8f53184531ee63e82b91835301e1348fc680bb019484e81fb03f201746258c7b078231ac31c862d0626322c16a90a9183a0ae409c813d180e324c8558c27186d42ae17583a5147542a631c818b0262429e07c82aca1471b4410387078ee21c1a02ed09d03f207ec02e824f04be096484b90a306263132851c3c1062631b284bcc4918d23fa60408fe880bb017484e46738ce6310a1e0c1b5212d01760fc81fb00ba017c0328315078119ce1758c78878331241e0831118f90f0602a868505fe0aa4602813f0272321460d8f27031630d40bf83c1010206d410a8217047602e45f88179034a058485182df09ce04da1e0cf27186a3014342868318d2426c0d683c117e205e40b088e7075a0ecc63f840d19060fa447443c1980a3c9c61a80f100ee01f406d8673029e1b8c37086e50f621f0c3cf86a30d961c1400a80b3041a0c6420783c107ae3202339c18b02be044c0d282df026e139c3398a928e5b05fc03b872c8e6b1ec439a509d98b642741548315188a07f462c50a580fa08dc109509da13a316a396c307029e1cb43b886e6a147239c18082df11a9428681880b2a13b300409c8c17027e4274631509f8d9602ca84ec18b05be12a409b4fe585d602cc7f2814ea13731a41758c7ca13302046075097810208d410a50958272301a849c6bb0d8142461758206a107144423085350a1141fe03c8206a0e70c54124506f8c86420a0accac100fe0c0c0c4815902d621027c9cc050272306a5ffc683049a092c13282168e431f243904ac19f262b045ff46c78e9e1cbc36346c58e0e1dc4362423d80fa037411e86a4a0db0c4c61a506b808a3ca2356c6ad0e9d4046815904a9f27042c4208302981f06ec1368216908318e416f82ac8d531dc435446ff84ce07b2272c671094b1a043da87c90f8d0c163d286fe86070c0c272830120e50c0e181884314f640447c9830517fe06247d48159004a06846038a83062a14dc6028c0f03f6153c60080c703d90c1683983031f2604e409f907b062a0c146098c3f186a062c0fd8131026e30bc01284a503e216ac8354305908629ec79381891f52306c0ac802503f6068460b8a8303da14dc063854f18510c0e836907309ca0c14181884314f621045e58f2703123ea47fc8bc902b203b45e281a1150614dc5ea8be1062a153c2a48bd3081e1264067900aa0db4044070863900d2417e02282b0a0232b04613c07f20fd2b067c98ac117962ede0218f28958330dc18a8c3503fa0aa4616475b816e4042272d06f09ca304c3ad8ab781f21d8e0c581308eb741bc2728c130d0a18dc5ff87631882065c3ad8ad30a9212942488c3f09a22ada3adc75b156e19cc09b475b83421d6a3b1c4e517fe2b2c29e853715822b4c33981a1156e1d6e08988f28ce71a1431b906c89cb215c272818902b113960b5906f1e4e291434286370ec612442728ae1096e2edc32b8acb0ce61ecc3ea875b184e138456084610a7a127a613cacb15a614dc61484a30a91139656584e509de2b042a4905e8ec73c9c5228f93156e309c0f08add20de41ec565851308ba2edc522865720e60b9457084d70ce61ed43e487630a121a442d48c2a984f2adc793906f0c72305c15682b105ca06cc57081f109ae068461384f506ea13ea358c64308ba135c28986b0a11f099c7d8506f948a215c565863920de06240ae815901f606841568ad305ca14dc2888ae10c861374784908d9ec6156a837d073148a0ae461b8c2f062a41bc844c2752111422e31c82b0a107192c3385073a0ea420c154831120fa41cc60450838c720aac1889082a11316ac0f950838c720aac1588c3900fe420a843c7d7210b1f243b15073a0e604e40228bd6a10741fc1888c38a0ff03ec0b5815aa0eb18e483a8c8aa0e704e47948bd69f2741cc7c98c39062230da7c9d07320fe26d4407818902ba056400c80fb0342067c4dd80690a6e14447c9855b027a04ec5e34f938a6e1dd43bd87c90efa1d8c3ee8f931de141ce83f8123130618e431682ff060225c483982d68f6f1ee43db507fa0fe41ea840c6d1016541fe4c19073062241f661c8f27184141ce1809072a0f7307483ccf27186d41de3af877d0fb91d4e3e48752a0eb0ab47fd8c36a0e70b7c4b85071842e31b2837cc430d061a448038c40a0db1384248506b988641a63488c40a04701647e481e3204630ca833c68320cb113430d50618caa14e434b4fe1993610646524fbf80fe3efa7e3c19306193efe10a8213004a030c7d44f2783223f1a0b7c07f01f605bc0ad47fd852a0c0417847fb81b63efa380cc0302723062037cfcf04f618e4341831100de3f2c12b8701129e25644b087fd0ff618047a9861b1fc23c9c8138ffb05593c9e0a68fc501a63c9a813cc330bb230ea7f0c63901c2404c155470180de3ee41888c5b03ee07ec6258bd501c209ec34190130c3501be18882770e023f8462d81f703f6312c5ea804500dd3c5e78b8bca9fc33f3c0c6862d0c7209dc18683110e020b647e3900520c2253c4ac87ff0ff63f8430480c90b36032c0cf81a3204e229c2a7853f029631027f0c40f0852108c2178c911f8a035c65a8cab0a0630f2648c14d0a823102380c277031a)) (q (ReplayFast.packedGroup 6 0x183c85990dd04ee437a86ec68321ee020c21483d50d0a0f5c19290dd081943e610d806ea1ef42cc2818c9b06223232879c313190d436603b80090d060bac63b8081181e09c410990cd042e319465781a7036a097c62981f921e6436465a50f380aa03542088c4b0b3610b430450dd8012436e06d80c8a167140c0a6807700121a0c17590dd0102303c1388213042e069c0da90cd2166436620f80c90c26433e06f824ca19b02041388217005210a41eb50b380aa32ac62f8c4f085a0354209825f03f218242cd8c4aa12f02cc0fc803300c31b3435d80668013062484b80d3019a03540048c3517d230f47ec86132199002600480c5018606340c78f53216642a48678061194632bc65e82eb0505018686790b31ea6063486c8acb00c21a4486d4061a166436406180c50012425c06a90a9031630ac65b80611576126c29c8cbb0ad22b12030c0092166062c06180c5212e03548548cb7031e18b431b84b5073e018454b50d9831a002484b80d301aa433c1758c9d2132186484d50cf8186031400490a9031e063484c90eea16703147a9818f031a002406190df215243a48768503212e03540c78cb501a6186464350978012031406190971ea642a486650978312002484c900502f603140618055212e062c0c6818f21c642cc05986cb0f861b84381873f2152433c0a890f321b1433e7a990ef21ea43c4079815505f60bac1768bbd1946326c2ec83cd0796004c18f83210a461a2c8678208a1eb30ac65280f305d60552879c15102a603cc1758c20a1e3308461190c5079942c634890b0a1df435463646d38da602ca84bc18900124264802817b018a030c02a818b031a063c86f90e321ba42cc17580b30d961f0c37087030e7e425c7a990e921d643bc079814ea1df4344876c691195d434628b82eb0bb2140c28290c5041608341e48bc30d1a0bf486850eb9852140c61150e9997a140c7dd50e79856106461150e5a13242a487050e3a1c6096c12e90a91949438e84c8c6d215242ba870d05d083231e286bd0af21ad42ce06280c321523ef48598c92a1bf328c7a985031935437682e850318ed436e2ec8c9aa1b303cc60c50d798da097465250d5a16a31e2869c48b09f543460d881af219f17bc77f50cd801242640c490cb82b2409c62143cd8bb20f32857c25b215d32561878c94a1931aec3a650c785fa3bfa862c25b05d600440098155078a083285ec691190d42d63488c76a157086c636509d8d9202ca84bd0ab001141c685a825518d900260c58008a047105c80a4fd18c2230d27e3cfc704c2098c62e4fc798ce097c6524c939ea632ba51ec21905011b4635b90c485771a4463642b785760adc77f42838bb22b2a004c18f001206240bd80c3017a01546098c17185201dc1418c930da2306410b8029036a30540fc8a3d185609847e88c4b01a603347e38c1a9fa3031431686370b363f061c2837f18f70e9425a4a3d80120624609818f185202f406280c30da2306410b8c17036a30540fc8c93050601dc0bd80550c12166c7e08c4b04be28f2625cfd103c91b46004818f1852324c60b82830312304c03b817b018a030c02a8259189630ac304859b18f6079437c87710da202cc7e0c0d301aa306c3098c2498f707ec3088c1a989700240c78c2901861a4451ed04118410a0e06180bd034e06b410b8c18801318e431681230506002417f82b905ba312c8118fc1031e31ec07982b904be031406180bd00aa28f4175904703d2078c2cd81a70c12085c84e504782f61be43b886d9025614e429e819d14ed3f0614180090572048c31c862d05fe0b74625902304be015406990471f82063c65e807704be41c463b82eb12c941c60bd80c5018602f410b8213005208641eb8fc5083232ba7e0c05504be0ae462580d3208e408c03b818902f6030c05e8a3d0d223f0433982190425411e06280c30c12166c7a781e8a047097c0c480c3017a290481186f30f821c3c3488c430c2230d40698284989706240fd8c4b186e0c5461a4c4b83f207ec15c825f031e312c63dcc95062a321a625c0c3147a0bac84b8c45862a31ac1e08c4a947b28f451f40098506411c00481fb19160c5463e40098312411c61c8283024618e431682dd0186063c62290bd0012322a352c5d918d900260c48c3900ee41c40bd80b7018602f402a819b062a31ec0698253218e329420d8fc50432084c636800904362fd43528c4ca18f094c06280c30c12166c0f28f4f9e9e0a12862c37f070e019a861c11d092943063e490bf8f5218aa85ed07101e601dc0bd8055217a078c37c87710da21b64095813d19423d4c64d84170a0602cc06a8539193a15a453b50bd818a030c05e86850d06094c12c826118fa31b46528217214a00a45fa861307ae32742048c9b07c225a2823c12301864102622d041194529060c78c40947b03cc03b8533024605ec31686370a7e14dc29e900b148228f425a84e700c228ea141c18f18ca411c0618123208231740c48c2f00ee05ec05e8055188a315c1098219051a316406982550505311606181232082317412d818f18ca411c0cd8c4518b242ee18a8c5a988b0624617807702f602dc05e805501a60a0c10c821f04362fb43528c44860f0bac18350b98d761c42838c0c3017a069c0d69070a16f31e41e08c54a16b096c1288c7ca167031406184192152) (ReplayFast.packedGroup 6 0x1b840bf80771f7632548628ca8a0b731943488c6699673d4c36587c30e7e31146598ca98d961f0c39f86e102fe103c05d80c1029201dc7dd8c95078e0bac1ec83db07c2054c6548bfd02be013404f4cb382fe103c06380c1029201dc3489097195e0f3463b4c458d961f0c37086c90f821adc0bf814900ee0154003801100ce05540fc82eb188906be0128132829305240d78cb301a603547968313195932ce87e9101029214cc65991031e2a01dc0048c61190608740fd8f5302fa32ac20c905a996732cc0d790ff0da1441630786d0a1fb3ee487e5103862643f2880c4310d06440487e83130c35440665990ffa1fa408613b9020a1fb05240048cb30aa206bc87bd0350946308409e8ca0a1b33c547d2c6830c353cb678a8c9c87af020c1eb4cb388560522612c25704c231620d7c149001206bc06580d3019a03546568c2505d632cc03e842b1e5a3d4c78a8fa4a16f0ae42ec8a449f4b0bfc29986390c5a32ac81c821d18c20b7415c8611148a176465b4f2d84ce0322659cf1517f132b678a8c82984b3c545dacbf9029a31ca0d7cf53035d28f620a868d99223eea282c38b087113fe04183d7064a0f5434182671786032406e8f22835f052400481af081e154427f90350946141461144ff829206bc2088009081e1544299800909463c5410e813d196506be51e825b02fe052403b800900aa02cc36587c30dc21c0c39f84ff035e40d42158c230aa2128c282c13d195913fe51e825b0292002421585510932082c6488c1509fe06c481a8c228417002421585510416128c09e8cba89ff0524004842b0a9e154c2a88499147a096c03b817f00aa02cc36587c30e061b243e0874905d614cc60a81ad041a0efc0d8820b1e5a183c10ed0391849082e81a8c2a836305fc03b821c835f0bac12d817f00ee141427f90c50bb20f24106885704160f642f7800f035606c40d782190d1a053c0af82fd01163bfc5da8bb900960292631c7d70d2528f67a98149216e28f420a84191e2a32aa51ec149001228f484c9035085630642a884a3027a31d251ed0b70292429487b814902fe01dc51e8c15801240d42158c170aa2128c09e8c62947b0204131805501661b243e0870f001243f40638551206a128c60d81fb182a28f410a4c158d9a1ec437a86c90f821adc02a8029034e06d40f281e30b360ae47d28c15070e436260dcc85027a306a87ec08100121a0c1098217036a093421590daa1ef02040a4800904ca43ce21590d181ce0322852c26300ee05fc0048c57206a10ac8528c18a16f05246298cb1216e104478a8cb6a16f31e40408c0f18ce0bfc7e3817f00ee002481a842b185642962a880f3057212648054c958d9a1ec437a8c790102303c63382ff1f8e002402a90b704ca07e40d4821703c6009415a82b9026230aa648c2752151314e004842f0aa240d4251827f0de731d409e8c188d3f095412f8c58877710bc2a8849902fe01dc81a827f18ae087460c427f84e2408210ec0f30572402a0a4cf53043a05240698c8701aa186465a414d84ca42920a4c14d043a32f465784190292328c13f8c770bb20eec7dc8c648777053410e8cbd00ee051c64a8c8703f6416c648898284ff002402a8081181e09bc7e78c65042e0c3410c8261034e06d415a8c5303f2078c37987c10e1e09fc8794149829a087465e841900ee01540bf826301661b2c3e186e10e061cfc0a4909918ee176417590d1041a003c0a74149829a087465e841900ee05fc02a826301661b2c3e1870318ca052463b85d905d606b41064149843a31940a68cbd083201dc0bf805504c602cc0a48c8703f6098c34e414981021b2c3e1869f0d921f0435e821d00ee015413290a50426085c5fd8219034e00bc15b808d0776052400a50d98066019a652c31118b52f0e041841d01d60322368cfcb194908767a9821c856f00bc048421d8a0605347de818100ee32c410e82b7193609cc134850121ed0ade281814d056d140606990d8843b05342818cb1043a31c412e8fbd030201dc02a85010166034c6408313178514060a6850319620874638825d00121b343d886f5056e326c18682b50a023ee462f421d829a140c6588fbd030201dc87e821d0da143f606980cd190242945fb50f798be3204859c1fb20b52f0e3488c9a8da301540408c0f042e317c01481a7036a098462780b303f200cc3648c4b0f82166c368450180aa3f240fd90d8856f1a44658421d818205342818cb11f7a060403b800900aa303c10b8c5f004a069c0da8261189e02cc0fc86cd0f621bd40f182b502620c3487582b9193505367a9860f0a0232bc27f85051786053403b8055196a035420890b3049e09ac13a827704e2321c6328ca318ee07ec0d6817f01661b2c36687c30f621c0c37a8fc5041a3f24110821d0bb60ada86fc1fb1e9e3f2284bc055181e085c63281b504be425c62945018c1e14025e0c0d3019a2fc2280d0b304ee437c859827504d6093c27e85010a0606040a6807721ee3d4c5e0406180c202ca87dc7c10e9210ea5e0c055178232ac6408c5f01aa104c0d681fb0166312c36486cb0d9a1f043e187b10e1e1c0c37a8281041a078c2f4821d0ae20ada87bd0b304e2140c82e50dd8b56410286cc3131901433e34180810426085c06481b5219d42ce21690218b5218220a6c14d216643648108ca2a167))) (q (q (ReplayFast.packedGroup 6 0x328422b84990946154c2a18ca28d1702042cd87a88b0f0aec3458c67182a161a51ec0df01391ea6625869d834e085410c8fc48d17017415d83df00ee01547e380b30d921f0438783dd01ed0bb602a82ec87bf05fc7968c9485770f7c30780f700ba052463082bb19390f7e30780f700ba31846398c9d04be0204138821302fe08641ef40f780ba06bc0a48009190603dc3458c89202e107c3468c690bb226d41d08065160d1a3613790ce81ef01740d78c830d16107c63e80f719111a2e0d7805d0c1e320a02ec149001218e4316805d081e10542088cb31f7628f48108f53206a326c62f8c5305ba308c339c2eb057228fa15dc1fb0575017621881af0d06017430d45db83f632922c3c69118c90f7e03b822180aa07ec7e240f7a17a00242a884b10946306a02ec05d085a408202ec05d01eb10b4648405d801210b402e817f02fa1a2a02ec5db085a052403b805500ba31747a9827f03f6094c64d8c6d01661b2c2d487c30c121b8439f80bf01723f1410c821f04362fd4626804b014202741ec815f079608140a9405d8bb617f40a4807700aa095405986c90d961f043e186b70dc21c0c1ef82eb159601740aa838b001e03dc07a82070442086c2d48ac90ae2194c2ce878b0f1a1f543e4877f0f52161c3158ac7177216545df43df8bb60954216827f07bd176e2fe81af029201dc02a8c7d177605fc7a9842d04fe32046488c6921361a7c56585a90166176c56486cb0ca61f0c2ce86e10f1a05543e480f701ea42fa27fcc7d217a322202ec14900ee01540aa800300ba019a1efc07700aa02cc36487c10e1e315c1eec1fb05090c7e7e38c251f950bb60fd869c85770bac4be41af829200240d7909904ce0aec20782ed21ca42a47de83dd0da2106418f80eb0192180444643dd9f7a052400483dd05050c7e65a8cab09fe153a176c40f082a104434642bb86260bb40d78267213205240048bbd215219cc1ef831f057519ce64e86d101d62f0c33980c885770aec63c4bbd885610b45de8ca919731a441414ca9883e32725dec42d083e32da379c0b319761b2a18fc2eb109a1a4406480eb196d0bb6004831f05da05fc0be83130d17325480d8c2085db0c4c18f81af04ce052400482ed19220f7c3688ca31ea643cc339c20b19350f7e133909902920024141855106420f76175884d21e50c8625884a30de50a0e63b8cbd1ea60bac1418cae85db01dc02a831f035e099c87180b30d961f0c39f9099029218441908bbd18da1b447a982ed19350c8618f81af04ce42640a481470012039c064884d0d2219ca18fc313063e10ac64a431f835e426430890d7029201dc02a80b30d961f0c39f8ca9177a31b43688f530856326c65182ed8bb243f456583cb063e0c8417682e90d160f741ef8efe995306bc84c861121ae01dc02a80b3029232a43488cb905d62b2c2ff85af159132e62158c76992b05fc0c08ca2988b190c77741af862606ba352d00901651a3e12c8fc884170204352888c835f06bc10586191939082e0a480090c7218b43478c450c223d4c81a82dd21ce082c82482b90c0229ea622c6111f7a32f420c8c928d1f1a3c60a868f035e10ac00486111f8e154424c853303623c5410e468f8c22416c0d7868f0c223f1c0a48f53188a325417590b1159532560048691196a31dc0758cb8988b05fc03b805501661b2c3e1873f0e061b840a48cb7192a3eec07582eb035a43141e3884d02a6081c1ec808b02be08640518bfc8d1f06bc308841f196a1a4465b45d5878e17542ed868f0a4603dc07a90c6835f31140d78009085643dc2a84cbb8f861cfa622cc45082a10443088fba988b05fc0d7814900ee002402a8c450aa212643088fc701661b2c3e186e10e061cfc1058c151ea640d40d890f12202429265cc08104ca03221eac08307a9311621581af8862052403b8055035e32cc6228ca318ba06047a98c9b0c223f1c36880b30d921b2c3e087c30d6e1b8439f90fd0632004c876838706fe166c0328c4a9967104c2088c92988b06bc3088fc720b63d4c03b817f00aa02cc36587c30e7e0524622838f197232cc84b817f00ee052436587c30dc20bac0aa80ed001243d465d84a9026532e61c3807702fe015405986cd0f621bd436587c30dc2052418c801100260dfc65c8154988b3d4c36587c30e7e052403b8c45220e425c64bc315192d441e7a98cb38d961f0c39f814900ee32cc64a510184ca4402881c05501661b243e086b700ce001462551018102084c14780c8a1ff039c0d241af829201dc02a80c1018e103c0d78ca3177a06047a9842d19363f1c36880b30d921b2c3e087c30d7a1b84381873f21fa001c0088013063e0c840aa815105f643fc63682ed0bb208241e5868b0bde0f7477f50ff829a084c5fa821907c2024287ec3cd078e31b41f0814d17e943b67a98c9b029201dc02a86850d060c6400380110636019c0a88c9903f2057c626839b0b2a014c11e840906cd06be207814900ee01540bf842d1f8e02cc36587c30e7e3d4c65481af1966425e1e690ec99671a446578c77078e05341f08bfa835f01540a4842d081e01dc0bf8fc7016632a400486cb0f861b8482d8cb3071e0e1c36687b10dea0c64008801302aa0bac0d78499070232e62cd830103d506be20780c7018206c43488c2918ee32e410b84a9035d32a636587c30e06) (ReplayFast.packedGroup 6 0x5247fd8033001209cc18682c7212a00cc0048273061a0b1c008907a829300cc058800904e60c341638011186d02c601986390c5a02c40a48f270746301c18782d88293034c019801120d902c601980b1049e05247939040829300cc0088c2f04a641b2058c149006600440ac80b10c023f2a058c149081e02c40198f2704ee43743044149816200cc0a4826f035e01e403d8c70835f00440ac805f006602c40a4826f04ee13fc7e580630bb242cc62f41499e4e410401940b180be00cc17f8011186a30ec61780b1083210448828c3c816307ec0088c3b00f600cc00480550166415c366831f18661ec413b86f5207a0c3202fc0330022002431c862d04d20c34187907905b100ce008803320fa30e403f8009016100ce7a982ed0066426418f807f0012057407d8f2702920bb40199099063e01fc004815d01f63c9c00881592132017a019c2ed0066004434183df00660bb47e381af00fe00240ae80fb1e4e05241768fc7006606bc1e58221082e10642088fcd196d08867df807f0012057407d83a31e4e3e4c13f807b04410f2e1ee83ca835f00440048c43063e30d461d8c2f00f610640d7818300ba140681a8c12835f07ec06980810022015405986cd0f621bd40d78c1305721a740f141af8022002481a906880bf087402f85d9035d087610e8c2a89ff320463485d91911088610c822087bf401c02e42ed885a3244216800907be153c01982ed03423f8a1efc033085a0bb403f8f270012057401385a90c5a18dc7e042ed8d3e00440048c3b185e0bb42a884b10946304c09e8c3e85db004403d8c3501a60174620902305d90e8e0048ff9178109fe60b81391801082e2d581ee806700440048033187241f403f80b182ba03ec09c8c0880673d4c30880330022056400483a300fe3c9c0ae80b101f60994105827f18e20f7603f800902ba03ec793801102b2176438043cb80fe00240ae80fb1e4e082a1d1c0110012310c18f808104ca43cc834431f8022432a019c0110066031c060861100120c7c20f8c3c8067031c060861100220024215805d07464264857803302ba009435543a3802210ac02e86111f8e031c060800900660c7e793815d004a03ec10b8f5300220564380820b04ff17640a4403381aa103c06380c10022056402a8c431ea6409c61d83c1029a084c03d8c2d17d20864059803307c240c4048421d8bb23062105cc2b035f04e46084149984604e460540f784be315a058c07f21a1018e7938c1900fe00240ae80fb00bf04e4601405d8306061c6148f271881004e05990fb0d91004600481490022032c06980d50026017c5e08c8300fa3f6428080631f96107c3468c690bb201744da406384ee108c064405f8626004a02ec06307422c1a009c01101a60354009805d195a13fa02ec1490022034c06680d5002618646418c9d196e2ed41758acb0bb20c7a009c05d0846184c00880d30012052406a80f7002631f202ec01101aa03340698149190632745da801385d625f402f8011829200240d78011081e02c410580131f963ee413f83a320921a3487081fb0795004e30781af00ba00441058013081e02bc0a480771906324463081fb1ea225f410289b4802717f417f840f001203dc8828012841700440a4820b043a3ef41d183dd05d62b2c3008fcc87bb004410e8f531fc10876307821c879b087c4f0421d84160044207805d0292002431c862d193a32441758c611ea632ac20b821d20720ae416e8a3e841700441058fbd07463f3420c8f1519250e8e008805d196e106418fcf53195509fe80c8c8884170044105905d082e314c63b420b881e09fa07bcc8318d209c48674011835e052407b801104163f2c7dc831f0746176c1e5c05500b625f44da85ff040a176462343a3835e00441058fb9063e3f2c07b805d029201dc0a3800900aa004c1e5868d18ae07ec4da85ff20ba0e8c80080b30d423f121e5c01100ba03dc20f801398e609bc009420b80ba082c30780f518c1082e07b820b04a20024008832184ee0c3415a82bb80aa437a105c01104ee03dc02e860f0027002418682b500aa31cc0408c0f1f9e085c6308219034e07ec1298ff6802303dc02e81af029201dc004805507be0aec84c907101661b2c3e186e10e061cfc1ee83210d1632743688f531936082c2ec83cd0796004400983d902a208240af8219043e2fd406f80a28d1741c41ef807705d621340aa81531f4a003c07880f302be081c10c821f04363d4c34590f10d2240d4141468b98222ff462a804f14790c861ee805d057642640a4800918f231b45de83210aa232e22c3c3a10b5e0e0a190cc7902920c8465c43dd80ba0f7c03b805501ee06bc15d909920e202cc36587c30e061b8413a85870d160f7464e468b80ba052403b82eb109a05540a9800f01e2057c1038219043e086c3078c0d17f23144648804f017602722c3c275213231cc1eec42321510aee02e83df01ee052403b805505763f1c05986c90d961b343e087c30f621c3c39f86f50b0e0f7464e8c5d0da23d4c0fd8c9b203e0f342cd831b072e32621eec1491f8e0bac5658f5307ba4134633458780ba0f7c03b805505763f1c05986cf0f3e1dbc36587c30e7e1b243e086b701ee06bc0a480090b0e32746548c5d18da3d4c86781fb193602e43458397193200d418d8067078e0e1c1c683d90706)) (q (ReplayFast.packedGroup 6 0x2562056c2710c1101ae022806c802300b400890d900d5021e070808120d60564034406b802200b434f817f00ee00240358bdb18be3204657906b00b23ef462781f702a6017c5fb406b805a004403580ad01620204341808701720534835824d029208520a9c227019e3f120a6c00902a502b60a6869f02fe01dc0048be3197a41ac7de80ad00be2ff2056cc55019e089c056414d810200245e980e120d605340acc01b00822ffc10a414d801201a45e9406b802201ac058c05f02b101ae016806b00220884877406b80122f4c634806b035d02b66338c5500b207dc7e2408781021a0c7f58212802302b4341802d002202041388213042e06d412680db034e1a7c31c862d018a062c30482dd0b36021c103818f031600245e78be120a22f2402c81e501e60ae482340ad8d0600b4008808104e2084c10b81b5049a036c21680c8810f006c004808717a500460bf86390c5a004406180c50c12166c0568c5f18e2062c0c782dd184602c465740ad802203140618609016e062c0c7814d032e081c0564197816e00241038bd0829b00b40a68221015a01ac0cb414d8d06092431c862d05ba00245e88c6918ae31dc60c8503057205344e742078082021e2e0806c802300b434f817f00ee00240088bdb18be31c402c81ad05d6017c6388c8100122f6c342868304922fdc10f80cf13c2081c38187c30d9602cc29f8caf1e2a32ac20489db08660fa44ec839d194d004601680871e2a0c7c035822100be3c54016869f02fe01dc0048bcf015a3c5c5f08059035a105c00887c30d961cac05982eb02fe01dc18382b5026203b40aa86e50f3e1c14103827d12f90886175802d0d3e05fc03b868304920c84110821f019e278440a89e90a060f0c63280b3035a428a190c0091e2e0f345e2406b85d603a478a80090d0618dc5e98c870a0621348358247189227841118bf1008202843fd806b1e260ed47d18c0518fe321423a8aae863f3c5434f817f00122f446348c5718ee016420b850300be00245e88f1518ee03a403b8bef019e02cc367879f0ede0c7c0d285530ad2150c63a84990936306409980271e1d0c7e8158f2883631b3c0594087805a021c0d88c5705d6017c62c8c5718c21a14341824908122fb41f0821f13b506c60168087035e017c0d84283882241120d8c42f0aa212642a785530a661a7c34286830492102414182eb0362320c5fc821f13d22784176c3bf13b506c620882ed17e2035c0d8902d17cd0bb620882eb01c201640bf807701a20f8405989db0d92087c11187c118921d240228439070e01aa141c69f18d22fbc63980cf08220eea0d7c05f032f1a1434182490812065c1758221035e320c65a821f0a062782110c68304922fc45fd8503029a27820d7c3e113b62a8c10f8503190d065e341824918d22fbc63b8c730a060f844fd814da0d62faa043c69f02fe01dc0048bcf17ba2f445e9805901ae104417581ad01661b2c3e186e10e06081c10c821f04362f145e6807d00961fec06d8bc7013a03c40af814e805b00b40438c39029a310c3488a40829b09ec7e84087805a021c0048bd7016e18e4034875b20bd03de0228f5a810f00b4308808719621a440c78cae810f00b40c786390c5a03dc16e8611005a030c05e8087042e06bc0ac4087a1aa0bac0438a45147e176487440f7805a065c3088159016e03ae1d3807081630ae4079825f00b20bac0d68a3f03d614f407b86f8805b00b40048221179500b6016800904422f5a016c0770c2200b40408265042608640a683c102fe03ac11080b084ff0e9c03640b1801202c45ed40eb81d6107c0644221805a020413281af042d02c60048be308322f3c02c80b0843b108406441af81c605220acc00917c6054e3488be08293006c03440b180122f3c5ee8bcd178a097c01c83e101a2018e8508090805b00b430890cb02fe05f464a8033a06a3082016d00500c6184486580b1005a0c54645402d8c7218b416e803305d600b462f8c23196201640d680f30572291434885ff195e07ac21585510df2126407bc7710db204aa016c6390c5a0b7401982eb01ee038c01690bb05720c5460e4087810e0a0c3488c96810f140c87582b918c900b6175882d105e28fc52283c30a0608742ec83c501e6319c65e842b035a154424c81b102561b5c36a879f0f621a9c38286e3002a081c0a7802d010e08640af809d17f903de0048bcf179242dc5f140b18c22432c031803318da31c462b8c1918f2106485a842b0aa212640d88f1500122f4407186850d0631cc0688bef008202c478d84028163010403e80e32022027a056c6390c5a0b740048bcf17922f5c78b867280c7018c30890cb016218e431680ac816300245eb8bdb17c60bac2ec8acb206a3c5a056c31505aa029e819813080231cfc38186e10a0600245e78bd7176606b417590c5041a00440aa85d502a5018e308903521dd017e020904a806700cc12d825918b900ce07b8c6c8023081c00781ad02aa317c2818c64801300247dc803280133d4c0198009014e01fc0ae8025203a029c004805f006600440ac80ad1f9613fc7fc8fef00de018c2ec821f17ed02b60198f2704ee4102053c05f0162029c05680330022002402a8c2f186a07ec0a480811f9e09bc10b8219061a069c7fe4149802202c405380ad0066002418f8321186502c67a980330162) (ReplayFast.packedGroup 6 0x1baa5e5c4a50cdd2f2630f8680978f06d41084bc580f601e45e04bc38f6e19ba5e0c56f0bc12efe14a830105ed2ef603d84190e752eee03e90da97730c8c1cc837c976b013404f4bb387aa0f5c1928f22955f2ecc0be8aae97672ecc6f081851c792ece0c1817f030e378a557c18102fe380a520c0d5019a034c6c74a3d947a34441318d1a843b063c074821c947b095c12a8d2c942b010404f49cf82021d8a416c1910202055a40ac5fb08151f56083815681c7038c3e8c0471e351f3e0b581568f9b076c14d82ac8c1b183434445b5804e03f407f83850b6316c42da86408f9715f432042ed8f9604e417647cb9b6e04f46eb47c38a5a1a22196c32f065a1902120c7fb009209043e1425b80f2096c7f247c98a4e100a3e3cfdd03c91f161fe8175013d1f0e0bb8688840f081c75a47c1883e0dfa3dcc29905551ec621583848f5f0e6c1bf47ad882a36a23d5c01700d11e960cc87a48f53048407e82aa8f4f138c2328fa28df7180c36b86fa8f4b09dc79a47a387d2023a3d0c41f06f91e7e20f84568f371854344424384861a220bbc0df02ee0ff404f47958e3e1afa3c8c02906cd1e3e2c681da8f1706dc0ed478586460e123c1c6bb00cd1dee3bd8130808b011403443078e760c1a3bec32307360da23bdc10305590ca607481a4864f0ca419386408ee7060439d47718d961ce42ac476f81d2115a3b4c13305b719a416a42d385a618cc16d406380ea018a3afc05918951a9602c86a48577094c15d475d86563d1a3adc0792121141606a85048eb314bc7ac474f8a5a3d5a15bc075056d019e02a80668b1319142c4414f80ee053a0f1c05903c5024603a8090841301e4104415180ee05420aac07702a9023603a808c879301ec1e441e780b2079a0f5c05903d5079602c81e483d301640f4412b80ae04aa1e3c07b078d023e03a808e88fb191c23e447b8c8e11ea23cc64708f1083603c820c8ce3190c33846758c8619d223bc64708ed162e322858a8b0719142c145858c8a16123a3c7b90f551d0e3dc878e8e7f1ee43ae471b8f721c6a36dc7b90db51cf63dc87828d931f2436440158f62005239dc7c121391a6e3e0869a8e631f0439e47298e621ca2386c7310e191bc639886f08e731df43bd472f8efa1da2395c77d0ebd1c163be87588e071df43a347018efa1cea377c77d0ddd1be63d2879a8deb1e943c846e58f4a1ce2370c7a50f091a863ea86a08dbf1f543ca46d98faa1e2a36bc72f0f451b5639787728da31cbc3a746cf8ee21e82366c79f0edd1a063e886808d971f3c34046c98f8e1a0235fc7c50d011aa63e686808d4f1f2c340462b8f5e18aa351c7ad0c551a863d3862a802b1a8c00a469b8d360052347c0590d1d161e20f85868d3f14b47c4469d8cc23e82107c081041d029603e80a4814301f405043d381060f4a10bc081042d084604082108427020410942158102085204fc07d013d027603e809c814701f4051415780fe055a0adc07f02b51a361dc81588d170024827467386563cea309c0451e39176e0729012875f011c1d745d580122f8a2d5c00917c114060048bde89ff00245ee447580122f6a219c00917b10f7e0048bd287bb00245e843cd80122f3a1e5c00917990f0e0048bc8878300245e343bb80122f121dac00917950e8e0048bd6873b3bdc0d243218bf6091a053c18b014d0c7e2fd8402860f1d2421e42ed827e3832141c18f0ac20692110c18f0aa1081e73982b91bf506be29c8a1482bb1cbc3a14159862600420a9c44b0805052635e80b38f821b7a058c075019e089c01c808c806f005435486f8802302c4008807f001206240ae80191e522f6c5eb807b03123f8c0b5815f1ff23c9c0048bd31792414c5e28bc704aa015c0c180370292023435f87c30d960a0c0598bdd082e3c545f041498012086410f8fbf17a103d6013836a816300440c48fe302d618e418a82ac810f00245ea40118022426404380f52195021e0588011010e31f40048bd701c242646368c9b0d0a1a0c8358069189a091c02180412056011c10d8c0917ea052464c40878012021c5eb40b1816203840a6c63920d601a402182b08163054c17580b102b205320cbc1b3032d05660088197003605620a6c0090d062f8c803814c82b342640ac80db00fa00245e9868304ea065c0d98bcd048e086c04e89e103363cd478b419784ea082a0acc00917a62f6c342868304922f14190821f1e2a27a44f0840905d9054e0089099016200245e880e118e231a4342868320d601a41238043008240ac0238c0317de2fac6378149881605841f288c281630044019808781ce099c7ad801b03de1704038405d83160322019c009062a2f52016c1b303b500460168011187600cc02e90cb0012021c5e5405d985e30e434f818f085e153c61a8f15187a035c20880091796038402c807b187206848358c2d03ee01740c1850080bb00245e58fc502a608648178be88067004461d807b005a30e4617869f1872017461a80591882408c0048bcb20d630b40fb815300be2fa2008c02d0d06004464d8033200e02c2019cc5d18fa00245eb80b1031e3cb4019906b189900ce2178077029205f4019414983ee06a406b841104a601641418c4b0d92166c3e086090e1e09c4855828081633174651850318fa00245eb906b189a07dc0438c7d189a1a0c63682470436)))) (q (q (q (ReplayFast.packedGroup 6 0x864010801703b602fc0f6807d00e601fc2eb87e310061f844078c9b0396071c404814b1ade377470d8e270112049c09283c5002a38ac13084192051326e0408311195d175e2f6808101061a1c05f802103da0be405a801700fe07247098e4b1c7e393c40585d70b0a1e24386822d04f607ec6758f210c351e566508c8518e60b9442d88070c8617f43ca8eef0432008400b81db017e07b405a808100fe0bfc65b81c90fe620fc03488890296326c70d4cb7802e18447948d108f2b0be43f18803101a0a542f687951ada0bd23cac50f0c861e52651c64306023bba650c315190a31cc172885b100e081440580bd016a01f403f8ca119460aa43fa81a50a4a149c43b886b0226022c6a24c8598e60b9442d821910ea005c18a83111e52321465a8ca1196e328a65ac0bf004207b4040807f1bba386c7108e2519ca0ae46784c85802e3ca41888315100e02fc01081ed0102321465a8d111ae234b467b81fd1cc935c63f18d6d82962022696c1f903ee340a688c0bf004207b40408e3f1c8e32bc6758cf183f6200a65ac689002e008410c8cb499af01f40408d8102c236fa642c311062a086403e82eb19ae32dc6424cd78446086c6c64cb78d12005c0108cb58be2076a658c7eb0296219a650c07d00fe088c10d8d70990b35d410f8e5297bb08146184bd3810601f42268408912b15bc2c24875817e02f4041830d0021202e64287f4900f068405a801700d202fc01081ed05f2020c03e807f17a632d4297817919420c54188810b023a004434485e30bee201c5ee883b101632c444a4807817e00840f68807106a21d4658c1c919612f7628c8bdc97a702fc01081ed05f2190c2f78cb717a614b465e831119ae133c671c6a719bf1edc33a4cd78106020441d888718de225a5e9ccb70bde0be4321807d00fe05e4085811d197a2f7441d84d717a61a9a5eec643099e1b2c353870517b932f6321883510e632e62528f08996f01f403f850f0a3e146c0bc811d10e532d617c864300fa01fc41988691e121edc65986a70a1e14640bc811d10c932ce2f4886a996302046518caf05d6390c67881fb1ca532be7248de5057238fa656c3bf0a0d32ae22e8478994f329c09e82b91b79329e669813d1b9d324e32e8f82913f116c25f847890b731cc42d8c93113e1fe40a58892994b148432e8129097e044c24f8f7308f1326600f80170241227e42380bf0042227c0f68ca100fa02043438c9920e620aa64cc8930a5e21b4041808106222294637c205077e329474b489f993220ac63786870a1e14b4297852910f621b4449889b0c8e11746538ca90216134415884770c7a0cd419f8599113d32a622e84d108f1329e2f782f917f932966f882b91cd131be64c882b05f2020c03e807f02f20c440d0810b0022226c08e868910f6178c323851909a231bc44945e18ade08141df85e0994701f4040807f1ada384c10f8e14994301f403f82a902f1326603e8081062a0912649c08100fe326464988a5040a0c447124c9d99ca07e470d4c99993220aa64dc2b919ae07e46ed4c9980fa020418a8c969863020403f82f518621e5264bc5f504911c9637c872499270c044234c918116219a645c6a90dc2160a644c3011071321e17c81c2990b052c4464c818ca23202641cdcf02c2367a357c6af0fb1320615f866f0f7f1acc3df4c7f8bd2210a63ec5370a1131e641a84cf107531de040807f1c6e3a4c1758eb698eb198433c4c73803e02f40984c718e8e1f62637c45d17c32f843534c6d97fa11da634c6431795319e13681bb03dd319613381b30b76076a133c2671f59318602680a09313269c4c9833b13111c7e2f485ff0d921f5c62b41c38bd2081435f871f05dd07060e081c30c81317e03c825121011ebe19187ae98bb01ec20b873a98b30f6c1f48d9c98af194c34a4c55831a0322629c0e7031e0322628cec107163b1a627cdcb07163722626c42d0705312e132821098933bec3384c478ade1622621c3e107b6354a176c2ed188604e409f8e110bb237ca621cc43027a36c42ec8db89887370c2ec8dd89883356409e8d42987f41ac1584c3da10e142261dc0e901b6355a3d6c7ad1b5a10646d34c398a060f1a362c21f0d8930d61c7838b1c111eb620887ac8d8b0234362907e8b6f16dc0fa4c3382fa03cc0a74c2f8e721b2a616c08104de0322615c27303d930a667185d919bd0a2e14585fb01260922612c5990bee17e40524c23894610ac1c14c07884a301a300c1730d1114fe29f86010d2530861808ee71dda1a5a60eceeb0d25306e29c867f09723e3a60cc56d0b09305e22d84b908f11b6636c877e982b15b47ed4c138cfe12e429c90611823156c39c87dc981f1d543ec4c0d8a4a1a22605c525091d055e07d8156981342143ba855a980f0cac1bf4c058bea1a22601c73d0f310db65fe847c86c70d8c00e836c980301341fa832506c92ffe31e859897fb1c143654bfb8a6e14442ad4bf98f6a41ba5e2c5e517892fde3a987810b06189c23b4bf58be21a225f8c1d505612fbe1ad849497db11942494beb88ca12425f4c35b0b31142e29b850a97872f0c3bb4be78e0a2f8e3de866e97c31d5423c4bdf8f6a19ba5eec7b708f2188c3374bdb86b6430a5ecc5770aea00aa5ebc4310ab12f56218855c97a71edc7734bd1838a2f3e08e82b0979b178c34446eb8e3e) (ReplayFast.packedGroup 6 0xeae041807d0046005c2e28369080a1854205422f844a01cc423822f075620e2274c63f05590eae03e807f07561f9c3d584e88ba730bc2ad44e987561f9c41d8511102631fc17c807d00fe20d432384e9106e174c0bc810b17fa305a2e9c83b106e14d441a845d0c8e14bc4198f03108513a641a883b018202d4011801718ea13ac41884e90a5e20cc22b83650ba310d419c8ebe89d3191c2888c7f05f201f403f817902162ff465443ab817a02d40af81a4845f01cc41c81a10fce052c117881285cf13a463a422580e60b9c1d585d3044a17443f345d78c9e175a3f5c5271019174641c814b045f020403f8e23040a210a112cc7310ea01cc17383ab0ba608bc2e887eb044a303444342258c8602fc03e8081004201fc28b814b052a0be47118d731bbe0894340872905e20ae40f68e1c8fd70b9c1d58c7300e6174c11785d1052a0be4321807d002e01fc2f187eb0a2e052c3408c311ae6377c394821f04460bc47168e170572319470e47eb80e60b9c1d5822f0ba617440608023110e1fac27084ed06f91fae03e87eb18ee137c265886110fa11946448fa31922364a3f5c0bf017a0c322e8c7f10fde14942e8865105f2190c40687eb0a2a13923f6c7b50ce108be17383ab00e6174c11787ed0c86201c40588730ffe148c40688648fff0a543ff480b840a17a414a82f900fa007c00b80810a4230c46c1816102423702403c3ab112e0b9c1d580730ba608bc3f6807d00fe2034435808b101635ca3f6c7f10fda201c40687ea900f0a54321851f0fea1ffe1808c86845f01cc17383ab0ba6020c040880f0a4e1ffc102822f0fde201c3f5422f852a190c10285e90a1e0be4643868118620bfc386822f19611ffe17383ab00e6174c407852710d6202c3ff480f8a1e1fc4443814b112e0a5417c85e917b9174e3f081a1010602042e9852f10d2221c44b8205100f0efc74746a38d461fa638284768ba70684439883b0ca201f403f817902161ac444343ab85ce01cc2e987e907560be432187e10fde144478487b50d9217462f487f4875701cc3f483ab0ba2146428888708ba3154c17c8807099e1742403ccbd0bd221da2e8c2f90c86020c03e85d10e7215742188ee70f6a1b242f185ef1966200e2978408875701cc3f68519099e174438287391006133c28c808300fa157421887ef08ba11dc19a840507561faa401c7ed0a32133c2e887390e0a1a1c3f685190aa6020c03e87ef0a62117423b833517aa101a3f9c5ef19651fa62a982f90c8631fc3f387e118f220d428c86cb0e0a1ce428c808300fa15743f4852f106620e422e83ab08ed1fa628c807d00fe05e40858ca91071174e0af85530f2908be18b808b04f608ba2e8c2f90c861ef43658ee718fd0b9e039887510260b9c40e87e90fca148417d82950ca217442e9881d10361fcc41f47ff810601f4011801700fe35cc71983e507c238c471a845106c9174e411852105f6149c5e6880e8ba3190c0418081099e19bc3da86c9100e430441385d10ba63a3a3f4c6510342208c40384cf0a32020c03e807f0cde1ed43de87530e7211e423b810b0aba05e4297881b07570fa41ed8d9685cf204c0398c7305ce14b4292879485cf2084041807d00fe0b9c3f2814b1ae638cc6ef8129103e11943ca84e1181638dc26f813d1032339c7d183ab10360f8471a4795817a02d40d242e780fa01fc252407390ea0b9442d80730f2a0f1440980bf004207b418a82e70fca200c17d87ff0106005c010807f0fd2208c3448821029620342f8881b104e076c1df8e1f1c3207dc717483f85f61484407c8210296190c404480d8be62f4a3f4c51d179a1fa2401c7e505f61944321850f1006207429588211036052c3f988098d021ca43fe48038fca135c2878be70226200a403c45d10410b9e40986510c8606843f08823103a1464267866f0f6a1ef43a990850e720c442ae880905ce201c36448098a3201f403f8179021632a441042e7810601f4297881b1042209c22e8ef308ee0b9c62c48078bc61a2429787f31035200e65588208fe7179c41347e98c8632e23f1c4ed091d1e560398817078b01f4040828d192d072e343824880e70b9442d887518e602fc0108073105e07b40e581a1109e1e543f087b5078a212a3f0c07d00fe1eae29684a5823a05e21e2c7530ca2020c03e807f0f2a146426787bd0e72213422e86b108ee042c0bc83110a5e157442483db07d231646b482b91afd072e1e286430fd20bf40e5884f0a3a12943cac6510ce10f162f4885683971fa41e28c991096072c42645d7897a2f2a0e5c1cb0d12149c424808b010601f442b8113077e35521e2c525109a1a240e5c8050432020c03e8017004217c42f9885710a6076c42481c901160efc6bb40898a4a13845f5407385ca216c6398807190a328403980890fc6005c18a83111e5235b465a4089810202fc01081ed017a02d403e80890552071c18a8311034a32d4293880b1962072c0458cd7198607ec6bd41cb810602043f38c6f0fdd02260e580bf004207b405a8017010238fc18a8e4703f6022467541cb817e00840f68081038e072c67b81fd062a39920e5c081062a34b20e3c0b50f5502262e3806c80e732846428c7305ca216c40380bf004207b410c80b5002e020403f81db0f2a01cc40687f3107e326c034888902963272039c0810106)) (q (ReplayFast.packedGroup 6 0x32f63648bf8997315bc65bc64b1df932d67f4824c9967133426784b9160132c62ff8ad08ddb1484376475b81aa1d6a001c2550005308632b8c2084b705fc12d4caf88520f5a654c0e100e1329606b82848b6b10b42da42bb81a60aea63cc5e518f12f8e17d8be290e300e443848238302208a3fac5e50fe91e8e06887a28a17144428547e38a4a1f8a161c1bd05852ff60298bfc97a710445e948378a5e20da650c18b0265311e2f28c468b6f09d42db4c178a32305a3e2c0db0f890ade06682b68013002479c4c9d80ee01ec80a4c9b82b6009c7f180c507ae064c0084177809205da648c42b09462ee2647c4ed0ad532262778678990b0cd46054c8389c6123a37ec1c90bda30620ffc1c90bda07fc60c87810df90b0e16181f098ff06cc0f84199885e06642a7481d835a207263bc51318ed31e619f8c4698ef148428f890898e7320c71d4c6f8a4a124262cc33f067a261a618cb6f067e2d22617c4ab1f4d30760d4825f03c5285606c8a1497fb08d42ca8bef836a076a5f3c0d1082a018a5f1c5171f312f762bd802a909b192c4264bd386360f6c1e34bcd8b521b125e5c1011fa50cce14c8332914b013404e489b897e13142658b66912f17ac2c1480d8c9a15b44068670911b17ac77e488b8a5612520b6c16d013d2226289845d08ed217e0d4885e90ff185478c472b9d9e3b142ec8e94893b193c24e872b17c521f61fe879a81e300f4078487b8c76125243bc4fb09f214ac232849490eb3c1c297849490e3089c048486f8b2a0ac2200c3ff08021a22436c64f0cdd21ae188801090cb06b43af486384b240da430c6b520dd079682a81e490bf07dc0a4485ba1f20f7242bc68d08e9215669b83e51999214e2898caa909b19bc60e87b2909719bc35087b2908f15bc2f285849087185c344483f8ada160a41dc4650a562fba41cc64b0d2520de2fd809b081920d629690c29067121c344480f8bda203a418c38b027237e2417c5110fa520ae22d84768def07dc0fc8d18850342e4140412b83d61bdc095482783f607e4728482597fe0aaa40cc12105650526129875e81e303440c081610a061e8c0a480f08f0706a413081e48eb710e43c1874c8083010440c4707803a008c0148ee509251b9e39a87408d8b10b41bf414f817602e430440f181e205840a8408d9f3e07b2001c2eb043e02340a78003001e1b12046c6e71ffe1c1c361875b000a0232411c50302a91b1612886c4904305f4079812a903f015c0c29080866711ac1998640903b09640f5481b830604aa40cc0d900d91b5e10487090dae180a3b3c6f90ecd205e0f78021019120363da87810b05201e23288058cd219023f5c5eb0fd51fe60218f488feb0cf43f7c56f0b051fae19d85828fcb063461647c7867a2fda238c62708e21622381c7030f0d1eae14e811905611e5628885370a0d1c7e2fd809b04911bb60b486ed08f503d600c80f48ba30134052454b8bfe167a1b2c1e1045f399c73985d91cf508961e280be81831f1c03340bf80e6030440b882f18e602fc00b802103da201411281e110aa16ec42981db039237a441780bf017a0ae41868e56844b205c041807d002e02040108e671afa39cc10f82231cd6390430b861903b616542038e751ce20f6c42440c180e631cc117836503420894173854b103e174433c80c1104d17463f28083003e005c03f84ef0242207422d8113025232946d78db70a062082060c0c1017e02f432f88250c120c342ff83011d75152e03981a1017e02f4040854b0fea081418683011d15152e03982e7018202f403f854b0296154471c85d1040a14f444145d1810201fc711454b80e60c042a582051119152e05f80bd01020c3474544a58a42044c44f422586ca0684112807310561fe43f5807d00fe21b404585d111250d96112836500e608bc14a854b094a224c415807d00fe1c7c3d587f88e3f21b403e807f011617460a58d72894b226c45288930a2220ac2f482050a56224c17c807d00fe30c40a584a50ff1152e1128365113608bc43d882b114a0eae28c86470ffd0d9603980c1016a01f401180170fde1c7c3ca854b101a31d427584b70756115c1b285d110e6218c44388690a26117419c84771b2a1d447bb85070fe70f8475f45d180e6203427587ef0e3e1e542a58023002e31d41d58365018202d422b87f305f2207440c85d110351fce039880d09d61fbc38f87950a96008c00b8c7507560d9406080b508ae12dc43a88230fe6174440d8cb3100d1fce40c87f3100d208e40e885f10e221943f984350a2215643ba8c8f0d91204e19e80651a3d203e0e4858a901b01cc3f7871f0f2a152c43a881f10fe21bc17c87f309a2201a3f9c5e31e0a1fca403c5190c8e174a2a5c0c1017a01f4040807f0d3a207c2a58d9b1c723a54175821f1d720c4c752471f817a02d438f81a48fcf052c711471f900e14bc296850f00e61f9c11785bf0e3d17862f385e08e3f31cc05f80bd01060c34103880d101e2084644887111160be4323871e901f0efc29b8868901b225c29b888c900f21d44038688901715b43228efe900f01cc05f80bd0c2e0c3418b44eb89d631d23f8c7f11ad60f6c6b347f187c20f9470343ab8a5e0eaa3f7c499045e01cc06080bf017a152c18687ef06023ae23f7c5390a7a221a3f3c0bf004207b21d5c08300fa0eac1d983ad0809) (ReplayFast.packedGroup 6 0x29aa700d0571c01416e5a7853d16b1415e09c8d2a9f4b13447d250539cd6209c687504f82ea1a22826cab9159a2aac56a8f75153d412e53e8a6314d629547ba8a84a093198c82340fd81fa03fc320501d8c964072823c2a105a941162978814a08319dc75f5039886a40e281ec9bd03c22ea26dcc5151b7140e619c84cd1da5363e6c78838a05f135c81750378c9631225aac4d716a940be2658b4c9e6340bc26a84bf16010f3e7988bb3079e3cda4f7c4d709be27ba81ac4d709be2bda818c4d70996281a5aac4cb16a93cf619e8f3ca05f2d5c2648af8a05b284c25f8a1a9d9f197423083bf0a2a14f480f8ecf0a0d3e8e294835108923e8c24b84670a5215ac0b88f3708093b761df8edca057194c5c4502786460e022eec56f0bb9407e29e901ea04704a46ff50218ca2312280fc4611ecd311e62388889ebf3d7c72f4f7d9efa1afa80ec6550cae29d280dc0bb0aa1406619d880ea02f11742308b569b63132c5be87a71b6140562898b8c9de7132c5be47678ece3bca809c4c316a14046533851314ed402628a8b3c97bb1994320857917b9054e2f9835102a5401626b8a0aa00314f450b4f13866a3c4a7fec6511c653fee1a584949ff311945f5849509c63fde02983671fd700a40ed4fe9a0ee127a7f2c6290a1138ce2b785e51c651ad632586b49bc7378c2c24fe18a32268a66fd06119be1f627eec495066a162a44ac5e511293f6e2718bea9f7f11847df4fd980a61e2a7eac5f308193f462f685e514711cc639886bc8e7b1cf47e44f9d81ae095c7e24d9397062a144de8ba91b263e7277dc5ed0bca284244ac66f1df622527dfc65d025214d47df4d9389ae12fc5c14c799b2631e27dfcfbf0a1136062798b4f15e626946c08a66988f364c62346cd83621b342a14c3d8caa118429e8c3d0d2d3f364cb8515136130466088696981314442628c091dc537d609c8df48b130cd42c44fcb8a3238320d7c537035d3f262b785de9e7b3cf43f74fc78a3214445ad4fc18a32144457841ff83c207fa2cfc1e10b3d3efe767849e9f7b1d9c2ee4fbb88f6364c3f74fb9864e0d9a3f4c4cd0fd1381e6fd8e069ddf118429a8eef21053e9e25a842b0a9d3e9626d84c515dd3e8629988609f33135425f8afc9f27136c57c4f8f818a115a7c4c42707a93e1e23586409f070ee419a84029efb3ddc2844f75867210d42668f8711113d8e3b2875511113d6e7a3804d02f13d6623085351ed13cee19a888898c71b246314733884e0f4a34dc69b0e660d12396c2630e5938b67168f3a9eaf0ce44444f519ea217bc2f38a109ea32c842f489f89e8f05e406d80a09e773cec28d851116313cee58d851516b13c5e78b85e70bd227ea63ec45d18f93cd679a85e70bd227f279acb3d0bde28aa799c4d109aa2c42788ca85099a29526bdcab71e2132ce28c85131725130653384d3149d12ee25d8cb31af6130225dcf351e6612ea79cc51116bd3cd65a78b67098e2bca799c4bd09a62bf225dcb1109762e0a260cb5709822be2796c13305a53c9e2628b7a9e43132c26f8afc9b6f36dc2054f1d9e3a179c2f48a049e3b28e42f78b4a9e2f288c2f78b349e2711642474f0f8a7a20e20a3c1470a193c2628c851116b93c0e29c8f9a9dff147428d89109ddf1d9439f8f689ddb0c941e84ecf8e7e1d92763c04901393b1628d851116693b0628e851112693aee4a185ed119d36be29b8dae9d73146c2888b309d6b012406e809c9d4b14f429b8b829d2f3a5c5c98517127d3a5e288851d126d3a5621a85589d272ce428a8b8c9d1714444584e698a7a2df2732cefb0cdd395e3218ce29ca719943204e518bca17a44654e4f9c9e244c28d893e9c9f148c28e8b3e9c93392428d851d1219392e29188b29c932ce429189389c1b28242888a0a99af17d466b49199c1a144428b89189c1b2d6428e89169893179462487ee8d2738347ea86929c8f17b436447e9867a1fbc3f487869c87116c5bd4e2b8a4238aa71fc5130a3e2cc271ec5130a322e42715c5130a3224ba20ec41d1c551a4e2ff86530d2538ee22e8c6c9c6b0cfc5fb4e3383923bf2717c44b106d38b6289851f0a322cba715c44d07a9389606d809c9c37149c70d4ddb9bb61e1a710c56d0c9a3bf270fc66705b131b63238c6c9c3711342b54e1987d61c0c2c44e1787d61c0c3f74e158862384e2fe861a9c2312f42678b7c9bf717946fd4e0d8ae217fc2ee4e079c0e17b42f58a029c0f28c42f78b429bf717a42f389fe9bf3012c04f4df39242148c5914df18bce17945a24de981be027a6f1cefb0ce9376e382847c9acf10746b34dd9883a0f4a6ebcba509722e1a6e4c5390ba5370e79e85849b83052c4804dbf8a7a141a6dcc6550a7a1f4a6dbc3d7083a10326d8c4df16152f0e5e1855a9b5f14e45ba473d8f321cf43f74dad9ef20bd2072c0e500d936a62ff8b949b4f0d4c41b4d9f88d600aa5e0c5e517813676310866e9b3711ec6c9c7050f0d363e67287d89b1b133c2698b0e9b0304a47be4d7f8a6e14e45a64d7b89861364577479588ba1e526b6c45d0f2a192c6b64d779e6619026bac46d0c812dfe29e8b7e9ae72eac29b8b9e98a331446924d7182261ac26b6cf750ce135ae2208d678852186a696cf630ce91ad635a866e9a2314e42ad4cf186aa10321afc35f03af075c2cc4ce58f6e41ba66bc28d0c35))) (q (q (ReplayFast.packedGroup 6 0xed2863c019218d3f0e14a82f0994b095c7e18ca4a18f009c1b34f9d882a089c7ce50c591fe14dc47e50c3837609b40f641918202064285fc42506560e1285ec02d21770a6416f804f055942e61928732a16f106c20a8558a16b015c02c82c0a16717d412350b181f204d2857c195026d0a06069828100cd42ae208843a8ba714742e94cdf8986337a854c52508a2323a23ec521022611f2851c11d1f2931c66388696a10718fc31984b4a063284c2688a2ca00b1374802502da06240b27f8c54302a23fc43b65061959e0c0453f505b8a561032829c5fd19ad413616f8f94a0970bec36450458c860bec2918cbca0570b7c3dc4f5181ae104c7e246f98ade1b8437c8f510b093f3e0298aba9ef33de42844edb882e104c20d8eda8d5f195c3578f8c9f932ebc2f58b4a9f27035c21d406180aa01827c7cf9f03e13e1e2d787ae8e2b1b4438a4f7581a6019a24fc6550d5e4182231c51b0d9103be0778463093d3d8e0a590829ec30a5415e4bc38a32133c5e14f578bca1e043cb8c191ea338ac0e28203048d3076320848105612ece1ea85f3083a2eca01bc1a9006e3072652c25719493cd604d90448bbb17942ee4e2b8bca3f220a9c52b02a52466715891886bf17ec1af47ef8bca1fba5f4c5f717d121c60678870994f03e465044078272329a202c4070d0e1012723c6451c8d3c7628a86a69e2f01447b081209e230a741564a458296291276ec1c50b1536361358c5295ef363457b84d916c93b5629b8f8c881701f4041840a9d5b04b416c4003819e000a71dc5131c7518be31e862f05ad3a96325902a898313047884e9986c2416a744cea51f262e4a740c3d5002139763348f869c9b092c1268287042d37360ec90528f2b3d8c3ca4d9389ba2c6a116c20504593646032839280df0f7c03783ba9b1338040084d81869e119c24a4d758cca35d2600cc011da135e60bc8ce383123ea255dc083157532c66588e891b22088c72a4cb19962086c1138d88996335e410f8e4c90b70f7c008885b0795327e28c855c98033b543488ed697b708141774a6d808e3d223e9c0b71f1d06460c881328f4716ec13341c383421f4c2f881c30a5a1a243d1828d1fde073a3d1c5f10a5a1a2431b819f00e20eec01983df00de00445ed8e0080df3f3c037821f07b91a2e00883b90d15189601d87a283871f4c2f88a6d03861a240ea84fb0c4a41ac28083df077641e410f83dd13e706d410a46258626073e7a98010838729b43e985f10a5e067c0e1828d039e092410b80c704e2428a0e1ca6d02e6066c0cf852f0a1e17c46e681c3062e3e5472e830c838717c42ca85bb09f641ac18882df18fe070c83c8f330c86135c6718f5105f232f20e1c9f3038618945428ad506023b420e1cc011eea3c7464f81c293e7380433a87bb0f7a1bd439c8cb10bfa183c4268d811e6a27cc4bf8ad3154a364c5624d818c96190c29b8f171b0232f417c8a3f159225f456585710b3d373627d8a6d20d605cc0cd852f0a1e0c5474082ad1f2a0a746e64e81a0f23ccc26b8e8119c537360988d259a4a373409c8dfe9cbb031c13b8e5c9d030be432181c504f640d47a882050e15338e6718ab09cbb115c30d4d93877e3a0469c81fb1d59360650489f1207227ea536c7d30be221045368689033e13ec038850107760f2c83c822704460f7c1ee828904252aee192802a94db17c43e988410b76143c297819f033605cc27d807105620acc31f86330c7a0a6c14e829905860c4418a85990ec60cd47d38e99042a12ec27d8a6d1576364c6c04abb980239747ba4a6d8cea1ed43de87530e7232c42fe884d1afe11dc444845b1576328c5364cb18c3610c42ae8f3513e632c274cc3251ace0f4a671c4cf1d3127ce321867519c61ed43a982f9141627f44f98f57143932c65528ac519623b745694f1d959a2e7c5af83ab14f93c1e1e88575064a1662600cc010a6e4134180904a98032b341808a7c90830a3412647d3908206843e9486f84ee0c32420c5f10a5a047434486370c7221bc24a47d3808217c43e9804b03aa067c0cd817102ea13ec05086890a023c1c3168639108212ec1568fa706220c543b18011004e359c1eb47d382ea3002312cb67167e0ce458841c39e3a3dd429b904d05f21f4c312865303862ec2852c14f0c3541a613782169eeb28145128a1320d23dd2600c5f100821a2431a80870b323004435485b9f9e216a851c45719ad42861eb801086630cc41e9509d85b20b540ca81328983130426c8a4a9eeb3dd44fb4ea39a4a3a8c0fd8e76a03702dc80d502b8caa40aa84dc27303dd425e13b8608a12b10ac1bf509185321da2402c2991009405e17c87fc8ed31da41694e43a02e390c5af4e019ace0f52525ca4b149e133c52a44cd935213344de4dcf9c02373a829cf0b20ee045c15642338bde08ca677c32320ed209e8298cef104e3902790c4dd1e413a6626c8a929cbb3aa472e821b1d31421e16c907f820a190283ec117005541de14d829d0055416e1a7905a853f0a7c83b507b818a0dfa83cc9ef1e6541a651685371449414e8349052a0ef0a84015507384ea07ba838c4d709ba2bca82dc11d20d93e4e29c8b7a9aff35fc82d4f339e663e4c5b3506d8f560ac414d802a996332c4569506983fa07dc67c505f823a0aca82ec1d504991fce3f98ebca0af026c4014f119e22) (ReplayFast.packedGroup 6 0x12c43d0420da28e45140f581011a8a01dc10581b1018e009c258838506fa166c1c3910283d706c406381011a8a041408180270302356c5f284b11e860e120d8c1b11aa2317c18682c91a9d06c60808d4501da00940f581b11ffe10842178429041a356a210c1eb020a040c5f285b10c1207aa106cd5510460bac10642c7896244da0d8c1eb084204046a2817f058e352402c8077020a040c105802717ca06c42a08d5b0b7210446aa84b10b6242fa2dcc1eb020235140bf807704160b1c6a48059084206c400f8c5f081e30ec064454197ca104c2d8912d0d89108600f8c5f0196035406484231aad07ae00f8c5f1aba07ac06580d50192355c210911e841b085c6a541eb9aba04046a2817f058e352402c820b004e009410b8d4b035a0bac0f5820d0bb2355479b911e83d701dc105903b213e10640f542c790ca0b1a282c5b30b7219021b8cbe518be04dc33290ce858f00940f6420b86e2093c01281ed06e2082c6ae8263058d082e1b8824f004a082a1b8cd4904a6353412f83131aa109768648bca818306140c081871a8635140608d5083f3317c09941bf80aa155c20980d50e761d2428290d9227906f60fc8be51bce356c0de81bf206235642ab8d5d0376352c014801b04ba0dfc7c383871aa63d4c20a84311aaa375489e85d90636443a12ecd5d1a96097403c80d5017610941b88d550bb244c42ab841500aa0e3c583843f0a821ab20fcc029070a42fc89b8381081e10ac6aa8d5d1ab607e46a481bb1a9617641d283a70736356465f8d531886155c18d910f0a0907e62158d5b081e0e1c1d283a70736356465f8d531886155c18d80350a0a1d6c3a581f91976351c1e481b50bb2352a3d0c3a10f413dd60fd8f74a27b03542188d551baa104421c4c5fa27a32fc62f838722a144f662f914d1aae03141c58d530f5e16a48a14c5fa29a355c62f8413031e356a86cc3d91ea9317e8a68d5701aa436462f8d4902f644840c4818d197e35146a8807704be440c0fd913d1a9a18446ae40d581aa451286cc59b228232fc1d380c5016e43641bf51418b3645346ab8c5f1a9201640bd80c5229e45041bf8c070646355403d8c430025453e62f8d4904be453a8a0c3a52281454e3d78d52a2a302dc038514f831a35428a6d13d2297183c6ae51498382085a8a3c0d3228b448465f42c7858e354262fcc5f228744f46ae4c5fa28606cc0dd8d4b18be06240c68d451aa20bac3088d4b1a8e3534122821b129d317e8908cbf227a35740cb8c5ea287030c1054c5f9a8e07f462f51418316310289fc41b082a10646ad8d571aaa0e7c880513d831a35440c7911ea277430c03c8d4aa27303540305137885a0e1289ac0e700b944ce208831b079144861d38ca898bf18446a6485f84ee2f342168023019105266ae841501ae166c12780c709320dd40a48d4300ae060c0958d4904da352c62f86cf0c0617640f5cf531aa904ae0c180570572002c814900b20aa003c0f5400b80160034095414986f24482035c079035a217c0a48d4703f601ac65f513180da32fa83fc10320fd44be0988d42a25b0e846ab512b882210546aa8d5d0b5242fa86ac24f04a2094c12b8d4b1a9243546ae51238572448a894cd4d224f0c546a7512581aa019a5e5c0d7087d21961658d4e8daf097436b42c7858e353a3afc07910c9083e12980590ebe3f140d381ad0432083c6a540c19796353a000c001001a0302891c3111aa144861be84b1223f1a446ad507187362f32799cf3309be41c288ec2ab1f2a446e0278120a233135c26e8b60a063129c25086409bcf12ac2578f9e8b4315b42d04d639bce088c10d8d629bcf357c10f8de6a00b401481851178a5e100a6e9cc431ba5375688b8dd507ca355a88bc3e907b6355288acbab09a22dc2889c05306d544461ed90ab0bb2443e3a58cbb079142ae1ed90aaa0131b1c21d4fbd8ace1dba607cc0f1111394e2908523163d371e2328e52881717dc205488788ba044c23c440b8a560d6c205486986ae320a433c88710d2144443348878a2a146c4434d0189da31ba67bc3bf0bce3ef42834ced8bf63c1266cc1391b8d325e03e8081192d331623085089987330c66c8cc10436331266cc21f044633b2614cc2919b133ae67b85d91a01330e6618ceb044e340a2c4c4590c4e1624872487b8a560d6c43d8be89d8b179c29186c89ccb39943f74b919d8a40245c841d78bf20d840eb4ec19d8224f428b8b90a21b0bf428e86c88e07038403541e789b226920d4c1a903f2079a1f6c5eb07da1c0c2c547938d661e4a049c0930499442e1fd8bb4a21313745b151078e2e1afa652c0d71949167e32d859ea20b09cc7d981ed037a0aaa880c4a30ce50236139808ca1fb0b5416c8195210e201c099422d85f208b2820d0411da52fde5fb8bde8f23006c3c850fb8092029287cc6ff211e43de14d82aaa1eb0e2c7554d8d885e36323dfc3010ca23d843df906e9ec307847b050f38d06091c42d50f18a6e20e27f4c6551fd21a5a373c31b07921b9c1a250efa1420c9400850ed8fea134c73250eb8112149427090e980a2123a873c301052a0bba872c52d0929320e2328c828f9311343e450e3971212fc5b750e1819a019a86fc271042d437620f8382a1b7191c29086c8a1b3007403650d78382084286ac1bb041543460c98fe2a19f169c32050cb9936)) (q (ReplayFast.packedGroup 6 0x3046a940d581aa01e46a581bb000202e435540d5800a350c0c18001019602e48908cbf00aa1cec35b8023224e03046a68d53025607f43898d468183000405d8f8680d70ad40028d431aa2060c00080cb0176448465f8c411876039c6a681fb00d603045dc8d52818300d4095838b00c21adc0068ff503c501ae00281dd0cd20a6416e40058002039c0f484a91ab2448465f8005071e008e0358d56800b07a42588d5b095235648908cbf1a9a008c6a48001019600143a6806b1aae104c2ab843e80d703a400040238016317c432813080030004011842b0182356a011c001004635248949121197e317c0358d43030635446168d4b01aa0aea035c1e90002448465f806b1a8606141348d5a80d701ac6ab81a9004635248949121197e12a42588d591ab60e3c2ab80050e9a06c2000c06b1aae06a489480231a92094c8908cbf03f6451c0058c5f037e352c0008d53006a0e2c09580610d6e01ec0068ff51aaa078c21282b5185a082a000c1bf1a9602040358d57035244a40118d4904a6448465f81fb228e015462f8323037a40a403d8d55084a30b40648d5104e207d42cd814900020e1c33941f580f6355421287ae837b06fc6a5808100d6355c8948c5f037a07d41bf8c2d01920df46a88271029107d68908cbf00aa44a48a380231a92094c2128d5503f610ac6ad8c5d20b106fe0358d57035244a40118d4904a6448465f81fb228e015403c875f2052166c35d812b1aa60c8c0de86c5194a35720ded121197e44a40118d4903f601ac6ab86bb0256354c1c38399000904ae01a838b224901ae307841f224232fc89480231a9207ec62f81bd025630b46a5806b0e82415406a868e80d70e8420f81bf0b360dfc18c806b1aaa357462f81bd025630b46a585d903522f941e483d910fe1e7a0dfc06b1aaa357420f8c5f037a04ac6168d4b0bb2008c6a481a92252094c8908cbf03f61bec43141bda252008c6a48253228e01ac6aa9121197e01546ae8bbd0e1e07ec106412b9aa2107c62f820e80d706f42cd83a100d6354433981a92252451c0118d4904a612640958d43095a0cac20f8be51e8a002c62f8131058a353a035c32b083e06a48908cbf2252008c6a481fb228e317c6168d4b07421e84603859b0a9a218c0358d531fea00d435b8f75071a356425491011a8606146ad41bd8742301a0d4d121197e06f46208c5f227e35740d48d5b0826105c6ab8d55073e403c3038c06835344fc6ae8c910946354c0d48d57073e16a462641a9a24232fc01a80af2252008c6a481fb08220e2c8928d550d6e06a485f41bd8016317c09984b11ab6104c20d914b1aad035615a800b18be049c897402381aa06f46ab802304da352c13a8d5d018e44a48a39121197e3e1c2d78d53180e07d46aa40d58046093c1368d4b037a355c03c9121197e16bc0df80d51ab506f61d081bc841f061c6ad85630a9d06f6011826d1a9609d46ae912917ca16bc2c387c1180e0cbc6aa85d9037a31fc72e82c31a9d06f66a5827b224232fc6a3824503fa086c4b04023837a355c62f841f0192008c2d783a10f81083612b8284837b16bc0de85af18be10b440b420b9aa20ae489741f984ce423c2dd90bc83eb10641c5831b222106fe1cd8d53074a35641c39121197e03040df41eb9f3e07ba0f4c00b03f106f60de86aa81ab07a421580d5070a12c462040d583d235641c780d500520c64191832b1aa635542088c6720e6352c8888d5c83d30e9461141e581ce3532002c2530016317c35d9055000a310415a81308363451c21f41a983f6094c8a380550b3600040d4873a81cb0c8c838400b801606c46a181270362350c00581eb1a92353c15c8d5101ca0c3c6a640e5841607a4072859b206632fc0fd81b11a86002c15c8d51228e083c142800d03ca1c420f5c5af01c907a68a2800b056a06c46a18025188244fc6a78d5d0b6e448c6a441a9882a16a46ae40e5a28a009c07281eb06fd039600582b50362350c01280c703ea352415c8d5100db0c446a7400b8362350c02b820b01da009c005840f0856109420f8d5b1aaa355c0c2807b01aa1b4c80586d10932126c6ac806d07020e1c1cc90ab1aa501b6005842b1ab606c46a1840f030a107c6ab80d501da082c2128d5500f6402c24d8d590932015c8408fd7017600642cd837300da32fc6a785af0cee352427c84f7103a07a40d4856508d2352c0fd8d47092a2ff46a6400b803208340058d5704fe039465f427f8016355c1068c5f17ca09fc61d856908ae3e040d2427f83623102005c027041a0df40058d5b224209fc65f400b81aa009c106837f0b360df423684990362350c10580ed17ca0614209900b00ee002c6a28d49020e14120f5c1b103d500160fd8f75000a078a13fc1b104d3128c620420d8362448465f81eb874a31020d8c20b01da009c0808d4500ee06c40f5820d1aba09ac13b827104ea35346a88d4b1a92451c175805904d20b1c6ad8caf1aaa208c20b8fe684d308346ae810502062f942d8420d820a040c5f28f43036208346a6810104d2354408180c7004e0e147ae911e841b08346a48d4f0206041401282cb06e207c2106c1b10172006410681fb04fe32fa106d147041a356c20d914503d604046a28077041606c406381050206009c5f28421070e3d12210d10300c2166c01a9152841b009c10684151aae) (ReplayFast.packedGroup 6 0x32f647f8517160532ce29b86aa995f334c09e8db4995714840a5845d194b3de47e146ab8296145c355477d80a616543be46cd80ee140c20b86cc80c70f840314c7d88ca302a031c41100c5315e7758c5698cf135c6c94c658a66048c3574c5f8c6618e431f9148820f041c0ad4c5d86023e3240ec5eb1039221e28988868a97194c2a5422d8bd208b262cc4151f2531562768fa2800705fc0014c4387b644ca1c2c527070931062958ffa80df3fbc03747c98be61f2261dc28d216530e601790e0908317d442043c982e20f22611c46521d5037e06f910a866719a419945d78c8e175a351c6470d45302615090868fd314643f44bfd8bca3eea5fbc5eb1c31101e02d840697cb195480f4be189ba3c9a3c9c7931e612ef62a98fca8e7b179439e4b7d8a2631f25bbc5f31ad52d6657d853916052d3e06d8bb482db036c0b64aef809e3e42562c271178d263e13981f28fd7146c19f84cf17ed1b1626e8d2d1f35141e26c86c50eea1ddc3c087b71b3a1faa1f1c6cb1c761cbc1f185068ab31564283898988620ee488b48fd8bea1f0a44dc71b0579225e32d8f6090cb04a4432486da11a21b2445c1b521bd21fe2968c8290cb0c0414a849e90c70a5464948398c8e2f82411c51702963df240ec51f1c6907d632381f49037190c65e48178ada167a400c4cb20451d7e3af8c0a8fdb072466047698ed204c22a5c5710a951f062e381c28f27137c26584d715dd1e167d28f9915e613245a7476d8ad21dba33bc6771ac635823afcd7b0ad51d060f08129058107ae16b82d904e607aa396c2e5055618cc33c47258ada09d2388c46517d6123c028832306cd1c3e18089ea8df70a5486044eb85ca13aa0a1c05700aa050a374c4dd0ce91b1628d8e948d8710bc84b46b785520b62356c5e51e791aae7cb87d70e4242147f282f08d4b0bf417d89ea841b109c106436d8c8e0db2347cd3107c234ba2c3c7f11c0915062a08587133119de0428d631bca089c6f745df805e00e401d8cf28b730cb41be45b78036009409045879312150419c898e8a8331644c4450981b6028a282c3d7080912ee1d0879e87c70f6c1f187708937105c61c4425809e012c0bc4421867e3eea07fc0ff1b3d107e7b087930b3d0bbe2ef872505dd0fd60248de88793036c1e3c049013d01b6343806d17fe0ac21cfd077214219021c6c5ef0bd6287a1c2c62d1e3d0dce6878ea107163a721b8c0250032076a1aec2fb18d10b762958f7e859717cc77a42c78bd6179459a42c39b522e5a13fd077056109d619f889684db0d744454269a17640aa122c6230a422f82107c29920560b7c826831705aa013c632420d864a0f5a0fac52103e9082e29088fc83eb044c5f041e39136078c26b84dd169d07be26b910883d314d460441e39136078c5c141e588923c8a0f1c89b09a22d5a0eecdfd1b9604e469141bf96ee14e45c741bd9a4a06c46d9813f19b506c609e813b19a1054606181ee824f0a3418b41259a7e35043488d2a81830cd4732406d869e0d84246906c80d701ac332865f0c6201b408e852d0c6212441d690e480db14b408e80d480d701ac092806d02a2030409341518cca197c25d84bd0b7a2d82093c06d0b762e32092c06d0cca16ec5be406d8c921fb403581b1035201ac0d8866500da05443908649037a19940358301052a057c32484d70cea320435a8fab0f66049c092841b0a861c5c7f8876d057a0bdc81d81ad04b2082487685c115f906f614a864308ba43042b78b808363199403581510cca2af426b867500d606c40ddc53d158906c622d87b31ee219247b341a986020a5409484cb190101b6035866500da05420aec205052a0c0417c82ee82a32d3c5ac84cb0183192433a87b31ee2407a036c06d0182391c390806b0a262b1487382051c79030625e867500d60be456287b31ee2192480f406d8cca01b417c8abc80db1994723851316e501ae333906f0f6a1e040368a7f00d627442f680c1029318cc318811d21ca03be15883351db90306333806d14fe01ac4e8906f0f663dc477587b50cca29bc0af864914ce116c25e90850ea629dc808853d1956391c28488391f2e03bc17c872c80d7199c0368a7f20de1ed484287530cca29bc0a48a67097a01ac52d866714ce030479d8a768183199c3328a6f14ce116c0608f34829318c40a4833510690526333806d14fe19246248a8280db197c03640d589f21242060ca7720220ee46df406d8b7a070a035c45b067e147c23b402383a6047c158400f99663ce45b3400d8bf6415a005c27718a9001e1fa8eec800b104c06883e10a0605443748fff02ba1b0c1e38007011d0006002800101ce43546a640058016008c2098d5b000a448465f82692255002e036800103ca01ac8908cbf001607f40fd81a91a8e06cc6a4400b8002032c8908cbf00aa00146a18d510306002c8149055201a1cec35b80bb0292354c0068d4905721a940d8859b001e206c24c8784801b00146a18d510306448465f80550002032c005873b0d6e0524060400b80d635440028d43000202e4005807900f600346a58d5501aa351c0da8fcf1aa606a40a486b71fea06c47d88d4883630ae40f141a9800202e48908cbf03f607b46a441498002448465f812b1875035603580051a8635448908cbf03fa03546a482b91001035689d806b9aa201ac06a8d488183))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0458486450cae14dc22e8c71041715bc58a4123831a3ed40d2406b80d6235409184590416150c3558e2508361374581441b85f60c04321814b083620242f585e515ce0c0c16e46ab89ba2a622a1c20b00d623540918459096e19442a183010daa1aac7d082091be91aae17d83010c861aac29e88090a6617ac1048e1b15c91b561808b050a2e0bec6e08b05187a1aac57f85330411150e25b8a9b0a86382c3218bf90d92179454e45438a4a0bf44ec8a9d0bea1a2431b8c851891082e03588d50246116447388ff06023e8410544598cea1ed43de87210e72150c36a830118420bec7d58fc30a6617f40a58dc103522bec10484590a3a27c2104c4650a4a082236ac6750f7a1ce454d86d51d422a6236ac6750f663dc43da8781152e2a742f2856f17ca160c54a83350b03138463e454391ce308429990c5041714940d488fb08ca082604484e10ebd048e46a806b04123a54732820b0602048c5798af108370bec6594123899e2c0c17d814b0245082e74a8e6515ea12dc26b8af105f60c0432186ab101214cc2f58e1b15c5082646a806b0cea1ed446088870412082c33a87b306021ed439082fb0ffa052c7d585fd0f7a1ce47758edd1605082e39082fb1b821ff2104c6750f6a1c8417d90e70ffa052c14a87b30e2e194418082bd18423eac20d8c81030a154c6e082fb0ca2190c1058af106ba3a7c2c085e50412150c36a8708910f01ac46a88c10cea1ed43a98887152523de17e8e46910f221c54b48c18cea1ed432888f91202239c1808c211f5617f446088f7218923066ac88c10416391a47bccd7089a05e447b48d580d6190c5fc88d51476294470c904b0bca294a22cc14b1605048e3fe80c199ca1c8a035c1a100d6030425b812309ba2a64296811d17d62bf2091c4dd149d03064e48ebd0246116418086750f663bac76a87b50c96190c0608b0688b319d432587b50c862c3c060c56f0df61164296811d018212524e4ca511476293c33a87b31dd61ed43258a4d1cba14dc8788e9f1eca17f458689c880d7068479981a1149601ac75f4123860219d43d98eeb161501ae33a87b31dd63b6427d83011f5617f414a8c810246308429986750f7a1ce43d98eeb0f6a2d640358edd86023b547e089f19d3e15744f88b0d8862335a035c6510c862c3c2b785ff0df62c3422c806b09692bf60d48afc9db30c04585cb0b1daa2c1275fc1a11d7b2a6433a87bd0e723a865fd8a968df3179437c4a4b8342292a74fc2f91c8d292e52586750f7a1ce45278bfb14992d665ac85370a7a2bf224fc129093d20be29b882e9d3b04a429e86ae9013052c28b880895eb135c57a4e9589ae23e2732c4d71525051e29781469b833704582420b841623e4290851715e11436102850c8383070410a4c8b8c8a322a6d6c32d1e891d9e0a584610ecd14361df8461029636b42864535898614d23b3c7670bc139765278511149919de33b813d1985392e0a58fbe9c571dfc36f8e2a9c6b11945ee48ff9206137447f4e25962613745854109821209b40154e1991aa145c5264e0b91ce145c54b4e05892a349c234846703a607340154d97831604da6cac52d092211a46bc4ccb9c0a215642a83e107b6365242acebd07d2365a347c68f10aa0f6c1f48cca9c0b366476183e51d7d37f658984cb15fd37d658484cb15f537ce83d8fde9bdf0a8c6ad4de98c7e16e26f3c22712a121b62db82b081470374051478d8f1a167a29ac53510d933ce17c8c6897bf0714423482b859242ba2c0c64f08b631a433787b50ea61bec2c0882a82f320745ef414781363cd40bc83b9028d082e289820a845b211c116878897b70be45ed48a599e622926f2c5f31e451c761a5871c9b97046c83e4dc581f204ca6dfd07f02651a3e3478cc89b2717dc77a4d279b260ac268fc11d179e18fc8724cd1823a2f3c31f849081e333446738cc71a3e34840788d269b6b042c8264db382420ac26d4cce1057234aa6cfcdf51b8936766618cb1027a19da6c9c63f0929362e08e8d569b0f026c2fd824c8fd717ac3f54d7b823a13a48724d6b88a2186a647c525191d35a6292856a9ac7145c8254d6183fa33fa6aec2f905f623426adc0530f99356617c82fb1181271e1378c5e91a7271c17e88d29aaf14b424b46058c0a43ba6aac3e1056d300e60185dc9aa7176474f4d519aa2366406b8d8a9aa3033c0688ea0845b1c341164427973214dc5d24419882a106c20c8ed88663109c1984d4f829630f26a6c6450c8e2daa363c41107c210e436380909a9701e403a807b1b0d35262768525092d1fc677284948b0f1fc42c38d6907d2382a482c5fb03c9175e4828913120e31dc2eb4d47897a133c4d54d45885e154268ec415087d2ed60c7856a87ff0ffc5da4cd98a36392a22ac4550c3508260d68259041100c666c8d1c8003019c61c80310001139632184e49a8710a41e9477380ee1dca0c9c1930fa934c684a8f2e9a5b37cc290851f1225349617e89dc94cb299425f84d714e9299653284cb14d5348e14e87629a1f012c71241dd9a46343c0ee4d23a0d60aca687c2ad053a3e543b14cf389323c842628b1099b7147c19f8ddb04e922967908b0109b62e0a204c409114a100a669ccd3168a17bc5194cd38bda17ac5024cc19fa228cc2f48bae876f0edc20642f18e42421417886291de132fe46b85eb11bd) (ReplayFast.packedGroup 6 0x27e270bc5271c3611343e48bb5204930be2928c0b08a242a45da8c2e9653132c5944b8f8bca385a551caa30a4614544634aa39186145c4fd48ed9546148c28a88ec95472a8c28b88e88f2f1e043cb87ef1f0617722c4c58916b6145c48d43cf889a0f3c70d490b8a2e14544854b059276145c5c748b39166145c4d84a77960a235c28a88da91bb237428b8a769ca317a44a64d819ca2147c28c8b3c8b071e043a985830c4e11ea0a3c8531112042c0a34d29810201f412541578faa055a2ebc67b0bad32ce6598fc7202934866c08d2706c241b2682cb8d0a2e24e2071cd211a52176468240418082038c1264b139626101213fc1cd04fd3aee2b785831e261a82136c26d05593ae629288689d4319b42e38792934338cc4d04e99896e27d274ac9250a2e2dca749c99d1e3a26d26d3c1c30896369a6e6cd7b0fc20d3c6e6454b83c2152a732c2950e810a060fd8280957720dc55d800c9ab7417c08e8d5b1af539760e489da9ca7147472b4e519642146c5b24a5594aa0482708cc5f05612fa61b790768e4f13843934a4f8bd2443243dcbe908162a5c43d4909949e2422136c63f04d92a562b98a949a3b035c68e41f9851a07e26f2ce1116071f845814c238fc2308a4fac7e113e935362268de499a314b46684c418c86353230ec467188115662888558883f196c20f403780b200da210c5eb0841091630e82449c7f0a6488e40058302001267bc51519ed294652890e28fd317943f44dcd9b9a2faa692c0510f5123ae47582fb1a4923ae47582f9118938f68588f110269386670c82fd05f223ca712c2fb117938664f482fb119d38463f08e989c1b18c46f44e0b8bea303266cc63f054a33626facb910fde3ae47494dcb864e3706028836a9b67008c7dc4daf990e1f8a6acc33d14ad2a8619e833b1541353e3f08d479a3e30245e74d31838a0aa47ee4915922a145c5a64ce58a2214744984cd9988209b2656ce3d195909b614d86d504da41da659cfc716c132b67848b6490c70c044314c8d991a24d428a8910991b145c2918b3496233bfc58885231679321e1ac83490daa3b9468048678a1e219c5bfc48f092e119c36a497b92ca25f47ac897a95fb2bf445482fd129d051e19a814691df24e417e8a269197232c47782fd13c9232e17c82fb11951bee22d86fb0f692a0626e8ef2932714b454048f991f2269428d8992960f132c58b4b03823a347c87281d9160d208e230853d10452c06581852316012c6626e8b7e8baf31dc2eb85230a2e2c62527c5111215247648e8e53149d239e473891f0a3e2442473c5210a462c822ebc67f18ee239c2eb4c85916a148c4cc4c8185f6202263ec4e317d90a06129828093b336bc4ec4c71862e066c7b74a879c7e2c7428a8b5a93e32a1c4f848c19c222302539c64d14e52dfe26b8a66837f06fc29b8b7e950304747ed49c988ba32b22a1c54313922ce24f8c9f112352476729891c919b2a0446682fb13cd2a0617e82f911e129a654084cf14d130f60148027003a076c6d9415782ae0ab2611c11d1af60ab4604c359069241da5f5c2ab0566046c83b4bbd9b9641dc1564b63a1de2fd25a9ccd9132e14744564a878a42147c48649d5950e274c2f289d4950f17a42f68a86962b0aac58a82ac96a3394475d4b4189962af258ac371223521b614d886c9627007404e4b119dfe24f2579cefb141a17a45b448d995e6295c29188d895e7148428f88d6915f22bc2908af2916f22dc291899a94e7193c3288a72961f145428d8b8e961b02b454dca9b048d2c2e06d8248961317f48784b0783a23b924fac52d023a3604668849108d23c2a4f6cb0713da179c4fa4b078bd217bc5754b058a46145c52c472786f21c9a581c9310a2a2432580c5171661143614a850c95ff26ec4c188b905e226d257ec2fb05f2229a57dc4930fe22be629284f8953b163c54e4af5977a38342898a1c81fb03f40904a4d949a2cec28f8b62915f264c29188ae95e7147c4564af18bf2417254bc575152d221e6a3888695cf332c4c34ae58a2e148c5994aad88a60042346c68d19192a7e55684c315612a7623f8640953737e41244a978aee1b5254ac5751a612a4e2278441019129567b580fc94a7132c26b8b5094a3135c2658b52949f147c4874a4d8a32146c58f4a4b8bd6118a51dc029003a076a4fbcccb168127c62918b1c93b339a45c649c98a3e2d8248bcca705a5240e1cb8c8292030a6416f902b217a0b5247fd0bd05930b2416c48f98a32147c4cb48e78a2a245a46ac6410d0a1242229c85700dd11162228453019123068098b60910f268426189a48faf0dc423742c985320b2485381328dab047c36a472798461c9a3e1d0e909211d7e32585110a6e3d92393c36718f903ee07d815a8a6b144429a470985be428a36ac11900551aae28b8d4e8b13148428989308a87146c28c8b1c88b303e416c441b98124272105c46b17b901ae0358a55153e106c481820b16222c24178c2fb06023b5429b814b05e21f5a105cb13153e082c4818b0905f60c0428b814b0ffa1c9c3778459187a2c0222cc08902160592105c90315f22c2417d82950c8a195c0a5845d0ffa1c8c1058746883701ac5898a55153e06845888b0908362be458a856f0bca047414a86450602195c2888ed50a6e321c3eb8c7113ee1e042fa87c30b1218e45e8441b852a)) (q (ReplayFast.packedGroup 6 0x1be20e8285017e07e4194852500de014c2408c2b00a63fdc3e687fb079d12062458579055a18e45fa406f865207e4292806f181618dc233846f8f3611ba037c329083a07e429284e9054e046414280bf090213bc3fd85250e2a0c5c0378bf51b4216b42e647158a4a1c5451d803317e91c566a683d110ae185c606428583f20ca420e904d0ff60a1424583cf0b2a3fda1e7c5f3079d0a160fc904d02320a641948525050a2fd42dd862d087b257c84e4285865210740fc8c89181618c447f820e84b334dc3478ceb04b2340c06b82850e2a10f2681cd031a29346e6658b4a991307e419484ef083a42f4164c2c90b99257e7d78267062d0ca60fc895f20560aac159863906521234644432992be40ac1558d1b0e5a18f431f81f9091e1a1c2cc806b0c720b7419488a518a1356666589689a3707e415982ab0c7240ac2448c898d12185c69e4bff9d2e28944eb89eb145a286c72588d092bf257c2dd8f4d0705257e0fc8bff09f2229428082dd083a28ec4af805306cd257e5ff85cd083a07e427c88a50a02257c08f802d03b60b2469e86170d1212142d681b6865318543e9832897ff16fc20e85c514760e02452cbff114930ae0e8834f19e915e6029848b0f9910762da81f903aa10742bc85f5181a18b464485cc8cbf137c7ae4579883a0a342fa8127031a069407490a4883b197c0418579051a17d40938d67083a068c005861a8af3197c14681f9039a074c0418cf5064a30ac3418317031a1a1c2bc4cf5a0ee3c7a32fc1d3039a07e414683c50bea049c7728cf5181a068c31c906915360ab432f87c899eb06342fa8d391e9a06945dd80e904923fcc30d89c70b61197e1a586d489d313a424a457983a607340d280b50af2381477282a7091e190432f84f898570c5c69c8f4d031a2eec834824897ff3c8479a495f89d2124a114c22918d120066998ccf07d234ea381ce77027a37aa030d13900c203346cc46fb86c6314227bcd5914b90ffe138821083f332a438181f910da40ac10a84f70e5a1e4c2808801062a209437b895f0be216ec5fa86fb19621fec06d82b107fe2ffa4afc7930a0201ac6ed8cb101b6142404e82cb003a25367a6837c904b16bc0f8480183f213dc39687930e0621b410a902b1a360acc3fd882519620c5c6158ea312c625344008956904b3494396902b0c2e18644128c5100d513de38181f9205613dc17285bf1ef2185c57f83168def257c37b8cf503f639524afce6d1ac2391237dc6fb12c215c44af46fb92c6255c4a7894d12aa190c53986fb0cdd37b602883689bb725744b088a71bb62552356cafd12e225743568954989b3bec1be470383f221b461d85f5108216d417284f70f261404602870321be335a381c3291e323a9a2dacc3b024e271c15541f98e063c8c7c185b505463e440fc86870be230f4237c37d1e8a3d320fccf9103f211bc626861a9b7b3d3469c86089b3f36f40fd8d9e9b7b36f409c8dec88df3e440fc861b0b6a0a8c7918f831efa1e4c28085bb0b620dc461e846e9f2316d41518f8321ba16ec61e87a09f1b0bb44b845b59e463e0c68d85b50be22c5415381bc8b6b3c8c7c18f7d0f2614040fc8317031a3e1c30d82770b6a413418645b58f26140402785b502413e1e30a83289efb0b947be4f839e4607e40ea81cd03a617d47c187930b9a140434487c50b52335a3e2cf190f8a34e410b81ca9f0717d479181f905ca0b8c33c83170c5a0634194886f19ad0ca678c83289e4707e427b82e50b7e0c5c7918afe83f30a3418a83130c2e07e468d82d31ef23df43c98501037a013c2db81db0b76163433580fc9efb171433c863316293de627b84f30b8a159458a86390d113a9e1fe87d29d0f43d47574d539aa633fa685cd0b0f41368602781b70c822bbc2ba81da9aa739fc1c58e829a1b16546d0425984b209846864aff9df60e0a4b8caff12e1038e6a981fb01c5354e7438d531d4d3dd62fa83c5051a1f940058249153621f466b4f6b94e631a279fce191cad3696665899c9957252c5b88ae119562e7a6d0cfeb06d1103620683d49b0b423c7d983169a83009c00e81209a7302e406181a49a6b36146d085d91b49346e71e82991de50b2614c866705aa0c2c14c8667059116e62d6832d1e7e16e2685c5ad0659300e60188469a07346c2ec8d0299fb342c6a085d91a7133ae6758cfc9a5f341c69a85d91a5d3d9e03783169ecb014402982b29a7b048c18b4d379a7a34dc2ec8d089ec3132450d4f5d899226ba039c2df00e529b64d789731d9e26da3fcc7f90e0629b46934f45885615aa79ec99f140a330e0328cc29e7714942c8834f06c216543448ecb0916140279ccb870a7a2e62136c48b069609b279ac4db09922e0a765c2df00e641b2761cecb1d8617647484f318ff21c0c1594f278ff21c0c53682b10c7e124a47fd02b05320c2c47f4f2385ca40ac14c866306120c2c7d682c88af318f42bc857b1e3f1b541564f1d82522a22789c99f077e26da6edc52102261fd619e8ddb0fe93c460948a849e1708145094eff8a42144c49b4efb818e410a779c2ab055a013c7924edd8b660b6260dc45b183620e2575cccb15d53b660a58302917322e417d89829a4b349415945a78b4e426a2c1c33f0b053afe2b68cda920f2c9428b8906961f2c3c5998511167524be28d85150a4624ba75ec8c50a46) (ReplayFast.packedGroup 6 0x7e624786870b31058e08f87ab00de0a9403982e50b9a38d434287108287137c26d89bc815340ac186406f815201bc0cf80708157383c61a8ce08153050c05585c5015201bc0a180ab02c6088c17287e1023a417c13682ad1fee18e46024143815201bc0fc8142844714b4297836283f30b9433c85c50c5a18cc7c082ad023a0d8a0a1c0a900de07e40e18223023a33440a18490844701bc0e180a90f260d8c2808f7e83f302a4037852d0a5e070c1b140a9815201bc05582e51af6058e0d084f2815701bc0d084f8815302ac03781f91af606843c285010d12185c18b80a90b7e0b8c57f40a983f202ac0378d7b03421e1428086890c2e0c5c6028bf502c602a47ca8222815307e4055806f1af606843c285010d12185c18b8163180a2fd408d80a9044728ec62641f982c602ac03782df05ca0aa40e18d570b9a1e4c2808689180a1e6c30b860b0be628ec03585af06fa354c2158efb024a3a1c0fd85411801058e055806f1a3e40ac396879303861404344879b0c2e182c2f9806b02b717342cd85af0dee354c2a08e5f1a663b5c755878304c2034c7a740ab80de14b429484f3015601bc091c5c5038502ae091806f0a5a14a43c2852f01563e5415686330cf217340358c510f420ddc7de4123824601bc296868505ca0a8c2e6815b0b4a16b42d48641065a335c3eb415b85ca173409182a30d0a342a091c06f024605cc15941238e5a01bc34385cd024616a418a861a824714a4297819f097502ae0b9806f83f201bc17280ab1e4e2be43fc41099a7207b2055c06f00e60b940fc8123055202ac08484b7114a14946378497028718dc233805305ba0d9a055c1d10b2a0764055410980de048c15182a900e60b9416f81f90b9a050c029815b02c607341468c051dca326c28084f904360d2c08490671056181210dceed00223fbc7db8df882c707e403782e502460a8c0a1815b14763fdc2f982dd0a021e843398bb9017610220adc0530b9a1a1c342852b09063fdc3c885b1051a1f1466b414380de0b9416f806b03f201bc09182a905ca01cc16f821b092a125c702863708ce11a416e868907a204d40ad86370f3627cc305861709f2154c31b8631038a37a405d840f08563bec6fc8aaf1a96050c0b180650d1e2d2c5318b2d02520a120a1c64b0cde1eec3de83050dca1b740a182228403386444a88ca828701940a1868f040228f41ca80d7060d088e33787b70c86381c57e881b049e2254580421b80de048c15481f905ca149427c8707129906ae3428687215a06cc7c381aa82c70dcc4cf412380de0b940fc812302c6088c452852504360d3c1ad8bf507a221aa111c16303f21eac037807305ca0b241b0834f1e7600ac27c850104450b26091821b80de0b9416f806a82c7048c037807305ca0b7c0fc806b015f0b24057412383f201bc17282df02c6048c452865f0a4a086c1468c3b180a0f7c86190510799086e45285250cbe12dc1748bf504350ba617483251dda3cdc70d42e990b60c3c008421b85ba174426f8f6100ca1324596892d170e022c3f6412382c60cd40fc806f05be01cc172812309f2122c243847f1e760ac431c863319b2086c60285d10c2e178c0e082e91e7a0dcc6618a2513ae286c7678a3886e729b44e242e98c9619bc3da87b70f020ba41b98aa310363cfc62488ca86e7203c58083299196206a174c64315fa206c1278c491601048e0b1806f03f21404091822385ba006c01487911d9612345fa412383f201bc039812302c61eac11187c3064600aa111c1f902c61494191894c83571bfc844861a82c701bc17281f902c600a40d584b7114a1494605863708dd06ae0fc806f02c6006c0148ecb05ca0b7c11184f9091206ac1748841180a0f441e38fb700210ba603781630052088c17284f903560ba41e8885710b50ba60b181f900de088c172829b059217342bd85ad1839088e0b18223059317c42bb85988447058c00d81f90a0201bc0148ecb05360b94111848508dd088e2e6857b0a023d020b1c06f00e60b940fc812302c612dc60588a482c701bc17281f900e602bc2e681230f56058c420822309f214940d583c91a4d058e03782e503f201cc05785cd02461eac0b184f90447124c280811f054a16e20b1c06f05ca07e403980af0f560b7c2928d27023e0a9436a81ab014a058c1648c0d079610cc1dd821507ba088c502833b146506ae33987c882c7192c18c81351c0e02941648c0d193632741da83cb08660eec1e1821501e600fc02b83dd044606ac551801518d21b8c174816318650b262e686830b7102be2f885990c7a15d40574259930e25444c888ab0a460bf440d424f91723a4a10dc83303f1048e31f8467015f1b5415840ab9dca2bea037cf3100dd02a601682c8811b048c093406f80de40ac15981f9083a02fc155808d023e0a6c1918cf4811b02340fc832900de0aac31f8c0b09de149431c8689083a0dcc2b0856917ea018e815806b055618e416582b30ff6309c0ce8317053608542a9860b1df60c345d9824f00c6209c12c8da480c702bc05480ab0f5a106476d85df1cc63b8474d8edf1d66086c031437383f20ca403782ab0a4a18e4421408d80de0aac31f86390c6640ac87c808d062d09661b98d511a960964117872b1d860154129838b10aa0c1c0c08e30850b161c4898aab140a2cdc102814b1bb9))) (q (q (ReplayFast.packedGroup 6 0x3c603280f0840f35644b88afd040e195c6348f1282873d9467740ab8386000c1468289052202fc064818b21f201bc0fc80a3023e046462983d50416084c2329083096a2f747a5860900520c8c43380ab00db332c03640ab8286019434780ab09be31420a1c14303e5082e244884283f3070c14887d30349077607881dd1062313a078c0f103b907ce6ac8afd1b4a332c4cd8953133e196c2f48c68839f2fd42e641c380060c5c0c681a5016a34e403781092056413413482990cd2070c792812d059e119487e832f15dd070e334871305b104260018d3c80e72adc3bd40038212000c7c08315000601cc17281c280e7000c039822306c6431c08e8c0519c63d6a039c00300e60b9403781cf034213ea0e7c465106901ce03780031f160b940e781a11e6601cc16f85cd0622067c0cd85af06f616a40648cd704f201ac4f9815a839f000c0d08003033e1e7a001c315000506ae17e808b046504962a385451edd02be48689111186244c7fe88d681572d245318b4b03c233aa036c06d14922a4457687bf15d100de2d29030800704240378073006e0a8c05782a9000620ec2c9859503a2076417282df1b2607e443b8c7f17ea34e47a682151a720c44799844f07e2183c78a8f2b042e02aa057c0af02130c440e740af80060b942f985cd015e0b941888003059634e416f80370be61a240d582dd1e6613ec1548073089e0fc4307821d1e5604240e681d30f8904264f980ab824a367c7c64003806e02ac0d18df906220aa412781d50212326c1da83df07820e8c1dd89f302c2000c1ee4109806e093c2c9859503aa07440ec80ab0436068c6fc806f06220aa404482a300e60b9416f81f90d1231fc2b2861b1c022f34216802708d60cb4056876303e627b412c820b04be161c09d81088417367c10541f3841a07b4108806503e60e246838d13043e3322108c4df0421097e57184d715d9093e188824f0d063622127c06f006e0a8c055821b05ca173433285a90b4a186c81886410d0e12ac2b5421b833a0c447c386151b11084626a89a883f315cc0fc41ad835a1b5a055c037054601cc172806f1a723d343b7821109f63ccc28080ab03b207442c6859303f20852055c501006e084415482a300e60b9416f806f0b9a02ac0e681d319ae168c0fc40ab86c63ec41888371147614243b183d3041601ac6a980ab03f63a1a108c2a9054601cc037821103b207442c685950b261fc43428dc7042b182430d421180de119415482a305ca0b7c2e6866504223fe424a821b1b65084634386850b62186a105c20b19fd08366a984b30eba02ac032820b900233546d488d70226295a055c0ab1aa6082c2038139021225a2105c8011b5225a20fccd75041600aa0f9cd17199a087c68441638b0e1a3c09c81099baa374c6e8406d92a209642f78986806f00dc03681091b2621ec4368f53002241a4879410980da00dc084806f03e60ac431c816283e717c42708f170b3218d40b1c56517e9042603682df00de16ec2f881090b3203941cb861a80db00dc172806d0596093c833406d80da21b401b816303f20ac431c807305ca01bc2e68311034606742b28c050b5216bc1bd81f283f30a940b1806d10da00dc03982e500de173418881a3033a0f242b28841187a08541e880110d12182c1bd80c90b5e09e20f6c9ef03d9058e036836305ca17340b1843307960f7c2a081f70b5e0f320b1c06d10da00dc03982df00de058c34385f50c2a182c2b58bb50a8a0c440d1882503e7085413c80c882c7058c01b41ed89aa284a0b1c2e50b9a3c64057406d806e0b7c03782090b020834036886b059501b601b806f05ca1c9c2e6403785ca01b401b887b09f63ccc28085f705ca21ec27d82df00de16ec084803f0b31042631e8575152a37cc158403f8be61a241fb80e50c3500de172806d00e600dc1588cd909f63ccc16f829b02121bdc31c85f30d1234e401f4037806e01440b18121004e0da20b1c03700da0c447a690ef05b900de16f8d3905ca00dc27d8f3310da042437b850100da17cc344803f80d617cc2808c410b9a02bc287887d1082084c01f40af8b52186a01fccb10d5900de152806d00e60b7c03787ab023e0c4469c8f4d156e07b416e8c27076a10cc85083cb07be0f0c1d183cd193a03cc18c803f03ee0ae401b406d80e60b9416f80af056218fc31c829b02c612dc27d806d00d634e47a6876d04be0cd45a7848710821a241088e0703e609b40fc84351e7a3ba43da87811bea395c79f87ef119507e625b81f91b2109b625b83910e6e1b940fc87810ef237d42ae41f3908207ca12fc4950d0e186c127c5a90b9901b60368d2083f31cdc3c081f91e7a2e9480c8a2c83f31b943dd906e83e72bf42f1806b096e25c40f987ef0f0e1b8438087bb072207e421a8675133d07e6459881b137907ce45a89c11ca626e20b1c2df00de02bc1588633053a18fc3b19083031e3e9a057c07305ca01bc152831102c613ec869811f015e1eac0fc41ed83da07cc01490a11c6907e62e681cf1c69058e7a6876f07920b7c55b8d3906220b940b18f3310da3c5c08486f703f22bc41088cb112aa256c4a9903912a107e637b85411a66368c7af8ed31da238247558e7f00aa01d412f818305723d444b3896912da25cc283896e82c73d34188807300de11943d5811f02c62f640fc848d16c5) (ReplayFast.packedGroup 6 0x3b2460884350cae194c52f40a39c5a14dc03980e30fea0462039cccb1669018e0518063021239640e481b280d7000c01f819b00e601bc03580f1055a18fc3198d5b09f63e9a078c003007e04740b98f3309f63dfc3cd86fa80cb2b9c0718aea806300fc001803101fa0ab2018c1bd06e2000c01f80bf054e28ec83b804b03d60314098806f1df637bc31f82890c66435c0e7908f038a09ec30c86110c2e3c14344850f1ea63e9c25b84fb0b7e0194665803080cb03c403289f70286056c0c984352081064e5538a5d16860eac4ff415b99962c720a1c54103260d940ad40659c0e050c2c587870e021ce41c88393086a2fec0328994828715040a1819881e3381c05181dd01e2018c3e3858b0e6e1e1c1c9870503ce22241168a1c83d73dbc0c68c7080632a445248301006237da078c0f112fd079e03289ba83bb2ac4505822d16c9073e01f80031ab506f601f800301fa0aca0d9c1b31a6a1fd43f989f8836728d45088ebf1405066619d833d13f1064e66584f682b72da419c8b4282872a8419d833d039208b459041099b4a1fd44d240fd8c2e1802051c40519962ce2031c33b067a2c6a01fc00300c618e415582ad00de00fc17380a303aa0a340938fef034617342d49067078d028e00180630c720ab43fd806d9ea62ab2031c03f000601bc031902b209a09a4036866905323bdc0ea80a31c7e3bcc236810903d5028e6d9858080db00fc001806d062e01bc0318669053209a4826902b01460b640d98143213615cc6e380fc8287018c815806f0cd2000c14c803f014642f416c40a380de40ac334829904d23bcc2328581100e06dc2c781da80db01bc0318669053240ac01f8003062601b410785811dee07546d9406d8cd20a64134904d205603f477982d90b66099a031c03f000601b418b81a3033a028c0318efb1ee9028e5fa85f10ace217c30d4063807e000c03681a30596018c6fc8317033a01cc03782e71fee160458a82a7032601ac7aa8f87014606f2031c03f000601b418b819d220a01cc106806f05960b9c15982ab01523bec1e4829d04ee09bc2da81430b02048400e837f0b7601ac7c3861b00c615840ad867703d9028e14181dc80db00fc165800300de0b9c14680a3017e06747b780730a8a111c10481cf03ce2fd40e8856506f6420c1568f55085a3c5c625806d18a20664761838f071234ba0f3c2e706f617320e7c03f00de0a3405f819d1ede1514001807305ce0aac841856506f6073a0ccd0351a3500fe0018087007d02ae1898639055618b416a87a3120102363428683002243bc206403f800601bc01f86610d3a02348268269053216dc07e8ef30c5e169c16c408d807e02ac001808d00de3dfc34e81990b7e079c3ac8c070439079e2df82910c323d341bf8f53162506667b28d0d1a4903c60788a988233269429b89a281e32b3c4098ab0807f02ac001806f007e40ac826826901e2075416e85cd0cd20422078c06f007e09a4826902b0156000c3348299023203c4779820701f904662328119036e368420581da81e30a6458a403f8156000c2f9820b007e0c5c0c68199180e087442f861b08823dd405585f30416083401f80030332301c10e8317031a3dfc42f861b08822a4c1398c2d08620bfc28781f301e2079c071822315fa395c4b989a9137a26141d5896283cf25c410d86750f7a1ce42ae8ba715a61efc54140f18982085c07181e701e1085e70c8af7042d088e2f48e5112b6256445382f1129d087622780db080908566ae86a511e908464a28b9915b63204544419980de02ac001820b062e17cc106818d05fe3dfc28781f306f216ec882819905660ab4035830d20ee181c13781d30c363d4c218821120f2130410a81e783ce1332108c21101c6087410dc21b151d087670c864b1cae19bc57987bb0f7a1b9439c8391193e0cf45d1421198822bf44b886ad042217a43118c6912e626a44de83ab1309083664b80be833301bc00180ab041607cc27d8ab7041a013c18b866503323cbc07e4215842a086c071c0e3045d086e70c82179ae632aa10ac65709a6136457b8e3316c108466208afd12e21ab42f4821103ce395a108c9a9137a1fa44e0420d862e0aac0cc9082841702ac001828d017e082c603820d05660ab411e81430c321012106c20b051a02ac0f98eb5041a013c30c8c071a1a1012106c28d041602fc05585f300060aac31e81430b321732105c28d017e0a240f9800300de19941bd8f6f0316082c156863f09f6314c25a420b80060a3405f806f0cca07cc0558eb5041601bc1bc837b051a02fc15581430c3214120ccc5f30332401a105c2a7162a0a9c7868da10c8203e4103c4fb1529079e26981e683f3080463441f385ba02aa0e1c2a70659042614c80fd1de63b72078c97512ce22ac4c682f1131502ae001806f0156198434e85bf01e20a6471f8ef308da07aa078c0ab000601bc2e285bf0d3a04241468b15053a3d341bf801d14762062055c00300de070c14680ab2056413413482990cd203c427d8ef3162a2a5407e40f18cd20a642328807036e1e3a055c1c3015614c442140ab9e9a070c001806f08ca07e4148828d017e028c14480c9031602ac1568f55020e050c24a8bed0a1e12dc25182070b7607cc078806c840f0a3400182ad1c0e01ac03790f9020e119424a850f17da12dc18980a3040e)) (q (ReplayFast.packedGroup 6 0x1bd438b87390b3e0af434881d0814b192c08c866f067627643da86b5184242141169060808707642724029805207e40578019004a0ac407c8003069e3ca42e080a503da34b433581f104ea010c52a83cb079a07241c440af83f20ac41a7810b0bae192c057420195fa23344068e210f7e0cfc72e41f98f5600a2057c6710f6a381c27288eb11962bf42c180ae83db291c47a8adb158627ac5558985025207240458d5e83d70d940f58945126e239449689130c8a0c046dc41eba03a07ac32286bf0e2e07b453a882314f907b614a830110120a2415f41eb84222a245cc8f390c3e0c040a58ca4805300a406ac5c10005010e4d789a9130a12fc06a4029869e00a4021833905ce09b416e84c517c206be4968ac305e229d2021ce0703b207b4325832d0cde1ecc3de87170e720cbc1008283035e07e2014c2b121f619ac1a7802902423504021826707a22ab2014c003056207ac01487b121510dee08e852d179e0dec13fc371037b09fc6bc804b03790c9e193829087ef28ac2f28a2683b32d4c72481d903922a8a1f8c205072d0ede02f85cd07620eda07bc05f01ee09221e9c32706d10ce619c89af098a26f21e1c8bb133e022c4b143c1968a2e641df8bae872f38ac4234389946e07844eb4291836e1f2a13fc4251e8d03564b9899f138226bc4d489c5052a0cfc148402b8fc204747028359069209fc01540a1823a14b406a83791af2067c0508c6107110e5651782f915ad0e4e37e900487230e4453f4305934a135c182439194ce05e452d43898096347a1bcc3710f550cb619c866f0f6a1ecc8428f7107120cb44b0895b12a625641df8378865b33cc1968fcc871325ec4bf40d5800604746f2852d13ea138c06a437792ca2604328837686f737946e689f516060a8c54e437992ae3b8c4ac437792f225fc3f58976843b087472b43739be23f221b6cd71172d087610e84e486d3370488982b086cf234c17c8e24850f0784564426f8bea02e4143826f153609241fe861a86cb0d9449b851512250d962918517166d0d8e26e8b40815f02bc17e82fb13b50d8675182a30ded0d6e0e480aa83f307e40e481d086af253c4bf8983149e22a21a7c5c700050d2e0f88c7f21ed0cf62b78f570f190cee5678abf0a6a2b1a174c4dd06750b066eb8b6a84eb0ba45b589c1128a2eb45c38a8903c20a5425282750ea21c5c160402380460aac0e68cf48677132c492422d997e08b452142e985d229d432c8a8c85d3196c32e8b88850728a450b89d11cca278a100c66f0f6a1e040e486fd0402211c4a38e53174d09b61368b9915b6052c4a241ed97fe0a0c17481c903d90b9e1738a81039213742658a168673137426589aa83a3156c0e8432f9196392472b432d8a22146c4ca431993f605e45044283842a2c0414142e9842a0ba44b14307910e26f44d784b913510c164dc899702f22692174c9b71176145c4db89c5117626bc4b989850a1a267a16ec2dd14590b9e54084dd059e211c3bf86df007e132c50b8abd0bc22dca167c4cb170107b670381d9059e08545ff828305ba07b417382e90efe211a174c71705d229f45ce8acd16f60a5432d874085d31b7c7b882e90bc2298c7ac8b2c85d3291c7ac8ac285cf2b845c58a8f1296392c5cf42dd97062b545c98bab127e1d9c59f42cf9c0e29cc1008f6a8593339468241ed936e26bc4b988bb1c9626120ecce4f03da39220e8c9e306ba232206ac1d103b21fc4772835701a90ae62248dd88523197422d856f0d450a260948b7a84cf35042db8266850b25242918b4883bb07745d74283968a2ebc56d894515122e64519850d170d09d678e8b8684e72dac2688ba484db2e945cc8b871dde2a2207fc02b01fe03e425a42678afa35da12fc66d09be37f212cc6210155093e45f852113b9086e10d85210a2e2822119d0bf080508b653c8f6314e1088e54f84bd099e2af210ec64d0ca229a210dc8c50a26231a10bc64309ae1174425420fa16e14ec426420d8bd617b44fe420b829e1152104c38d1661081e2f9844b06a2416a0f9c33f1b3609d20f6ce21161d07ae08f810883cf144c290892283bb2b6c1028a32837b06f46bc41cf9666388459841bd814202dc7d441b38ada167436c858483332dc47858ab883271aa41b68c6d0dc211c20adc6570d2a226c3ec4143828617ac2f689f8828728342f78b1c82473bfc5af8517124104662f685eb1186276c4e589fd05e227ea084cee51b5d03f65d48539171103c628e8b2e815719146e140a388ba202a039c4d7160d01be22e842080d713d42a4806a80db2b6417c8a3080d73a24766406596de13445d4403f8996137459340318c6618fc63d4003995200c401f8003209a01ac032828d015501ae01f8123007e00c4826806f205609a4035806c80df05cc602406d80de00c4334803f209a045c14c82692056000c0168da1095a0b62035c02103b500c601f81a1006101960b88f66806300fc018863900060ab40b8806c806300fc0018031180a0a3409381750396066c137830c80c72fac0e681d3177900c601f81230062000c18b803f1df601ac7c085bf00c60194159406380060c5c05f803f033e01bc77d800b08ae1a7c2df8c7503360c3413987e505fe05c403182ab00cb28ec1bf406382160d8c25b82a709463d540328e2d00c638b40788537014601cc07189b281e3) (ReplayFast.packedGroup 6 0x260c0f08adc839f291453d4109806600f4471906f0f663bac084893d0006112c66b8b0912690426001844911e6010e8298ca2806741bc3d98eeb0f6a1c84322857f000600cc02181cf0212412c47b85e513aa0fdc0fc8a22839f41bc3dd86f50f6a191414483571c320d9c2a582be808700f401980030be641bc3da87210f02192c3228ef5039e0bec1078d632096436c02182a504360b9e1a88318854b38cc4078b5d066a0c62107c5e50bda3b6451141cfa0de1eec37a82891c320bf457e83670a9617044f34033a0de1ecc77587b50e42192c152803302123a7c46488c703f222f2084cec1039e057408440338c960a9401e8003089617cc336857f0a4e3bd410785fd0c3617041db8032854b23cc45f8e3311510a2683787b50e42192c14485171c8e206c2f289e8851327845658e330085083e83787b5007a328c3cb88e28213237428e8108841b22cc28e8e8a839f073c28885171191073e50e851d118d042628888da807b00a40e2803d0cfa388433f857f00060b9c322906f0f6a1704144403d8afe00a40e28109007a073c052403d800617042bf810905ce00f483787b31dd60ce42f1828d041a083c26e828d20de1ecc77585e3054a0744599420f841e296219cc5e3132e0a3426e81d113290a963de87390f761bd433d856d0b3e17f45ea8cd6841b296c59d87bf1549073e01481c519722c4201ec57f01aa0b9c08481cf007a00a40e2881b1c420a9201ec2e7021217b410688c3007a1b120e7c029038a19f471081ce865b049c2e083c5031a34e47a684450c12335a173c109065a0b9a197c5c11736083c5d3432d8006170414685f50bd600a40e2906f1c421ecc775832d208a2b441078ac8865b24ec470893303f223c2173c0290bd604240e2864b111a15bc5888e1910350afe2e088cc8513243c8258aa8839f280417e890e8213000c1738029038a0cb414481cd03a60f1408485c10c9638840e7428980520cb400182e7038a0afc052828906320cd4646902114ed0afe01481c50c960afc77e82fd0ade280a144c8d911ce22bc7fe8288839f073c4878d71163d0cb6001845105ce17947038cd70b8217f432586710f761bd45308b47102e267218cc4ed185d0b9e1738651000617ac01481c51c422234338856f0f6a1e042c5833f191a029470c81cd078a074c08485c116d90c1660c8c570efd0b9e00180290b82071432585eb111a38842b78a8a85bb0cd481b42118a7a0842167c33f08f50afe3258911115a38cc4614231839208c2152cb3b0a3a243a144cebd0a3e14844614283925e242213ac511121509b6233871c84c30a9c6f7425983021b3210ec375120500f601e821d041214dc513421d841a17ac29b89fa807b17b41048537007908462308cf6841f13740e841d999ae17f437c414389ba0b3a014c003005217d414681d90c3611440a141d9908230ec13883c91c21050e420828d0bea186c0ec814307920ac20ecc84118760fd41588d3918bd07468788e150ebd05e62fe8ca2828721042fa8639209d04d62e08940814b09642724029a05600a201ece49167223bc10840298006170401e866d000602fc6a38028807b083c325834f007a0c1426e834f014a23e483787b5026a3a7c1bb413592a605e44aa40a5869e23e409a895d05f20dda01ed06f0f6a1e04107834f0cda00f488c839303dd00f6107906f0f6a00f405287810286283c55a8a4d1d3d050e37e89cd0f7e2772052d06f0f6a20743c080a5149a280474f8aa8814b1bf405289da807b083c1a78543007a050c506821d05f22aca01ec20f069e150c325803d043a41bc3dd86f5072a074417c8a430a9601b20e8c9d30f7e279201ed06f0f7a1ce43d987170f6a1d4c0018387069e37ec130820910a600f40ec906103a20e4444b8ba0841f068405f866d0051076633d820f0ebe35b41f386e6815f0764057426789ae050a130c66f0f6a1d4c0a18889041217b418c424f8a2a2c5a116c0d10d8d08462f7881a8403137c26588fa83f30c0476a41ed884610bc2b541eb84c22f9a021c96b136a25640ae897c805300a41a7804283b317ac2f689528087076400181eb03da07e41ba804283f341bc3da878103f223ac10089db09ae2072100c2fd101e0cfc47441f98cfa41bc3da8781000611941ba88cd0dfa20fc45f83350fc6278c4f081f18a6e1b120f6c1eb0c96381c27288ed14ee192c272850f20de1ed4390878106021ff443084fd18ee2a8c719880f066a320c5ae41eb8c96232c5808e0709c9076657e8135000619ec28788af190a320c19a8375101a22da0e8caa70bde279209ac64b20de13943da80af1c8e17ac4a9404386ce1efc466402980860d3c01482151882334c69686cb0e0a04d410a8cd303d504d647a8ab9094a2b0a014c34f008600a414d863f000636bc6698215026a191413641359c9e1b2c39c81eb11ea2b0c56a8119898a3c0a057c95d0bde2662021c34f0086035470380af0232247445788d91c421efc0e4824e8233192c27288eb04020d9a057c8cb13e2294c72b40a58f7e272a021c0d500520d3c001863f053636bc604829d026a0a4c0f880af054a0294021836711962bf44668e2103c207246f581290f7e277a021c64b0085029608c8a81014902be3258d270926143c25b80a51cae0d9c4658afd119a19bc2b68e2103c21eec3d987bd0392)))) (q (q (q (ReplayFast.packedGroup 6 0x2e740a58be30dd6405a023c0fd008d033e51b80fd129201945468adf052a0c0464987190e42033c80b40fd83422ea451b8065151a000c5d88adf07560c040ae8b6f0e52264c3ef80fd060503d66078ed480cb03d40d0810716de2ea46da8b9d00ca0d52083c70901eb03d4083814985be17d4093806f06b5041e826810b05be03d41428b4915be252417d8a3721f6022c5f9808b0bde1a04378816881eb40ac16f904d01ea01bc5d88adf024e28dc1028c6b05960d3c4af8283122d03d6184830b00de2ec44a48adf114217cc54980f5146e0814083861b061e2e747f187e6820f2b7c5d88a37040a2524450814f212e1e942148409019e149c5ce8fe3175214dc71440f5861622841848a9305fe252456f828b1876335c3d28fad019e0b7c0ab81d520ea0b2c71c812f01f9033e0a58b9c80df426414c904d05be40ac0da814920d219a448b4047929228dc0378047169101be2bf89490a4e17cc16583b7173a432c0a58ade808f270c0e482fd00060f64045804716de30c408986ed00b711745ce40478a460c645d883350ade2fdc1df8b9c804b0b843318003004a170c1718150804b13ac001400b8b321a0c320400180061844000856b0d0e172c2e0800b004a14a46b48e1b0bfa067416f9089008e0a6c14e82a30262437c8418247042214241b08d9d2059011e2b586871c3606740058e010b8e00042e5837305be170401285290a1e1a146b485fd008e10b40568fe306ae077402d85090562042c7ef8d9d1472284c512806f1409016e0e283b905520dc4098805b0ca606ca02dc1631691011e1e9836906de19aa005c56b0a5235a43088047055a068c18b8c99085a002a023c611053206744378316804b41ac2b58ca9176e386c2948a1500b600043438d690bfa0acc1588f290c7a0a6c14e8299020e011c2e585990ec6420c420831507fe38040ee85c121120844012902d14a207fc53240259962418c0fb40018002386c2b5852900520ee428786871ad2184400185c7004a00cc06782670651033e01481cd0815009600185c705be0a6418b8fed162900063088001070e000a000c56b0a52386c01481970772143c6b485fd0aa6000c2e380250c96213420380011b563a0c7578d3b005e0a0411582288003104c0678a41087e1d3435d8c39000204ac6d1804f01ea0482012c0030b8e15ac2948e1b00521a1c0cb83b90aa641ac75181fb019e0aa416f8d9f0ec600941b8840ba1be0d5a203ce1b20d600a2067cd19199e34fc67f80cf04a6016403a8413087e1d243b9873b19d206144168ce083f73a0c75781fb1a750f9618d83e509361cc4047419f833e03221fec4d106a90c162ff85e506090fde180889685df0c0417743f5a17215342b543e78e1e275a1e0c5db0c26186a1dcc0db1bf10e567548e7d03f634aa1c9ce89014227621c8c1c912e50e262e5800283ef398475881f71d090dee6e78caf027e04ec66e42bf8c620afa1bbc3b918050d9e17f81268423270c4e28571042107764a28adb17320f040ee814b1c4d0b8e27882e286b70c4c1abcb0b15350d565fd8f8510a50a8633482a0842326bc4cf89b70422271219dcf7310a50ce622e8e3b0ee23c0419a898885ab0cd42ac421b8cce086a0dcc5c112bd04be334904d05320b54141812f0bea05c40b98ff30d1104be09782990cd20b5418482d9205641ac826826903b628ec0dc833907a20cec0b88452867712b44024339800611142f981711ea6200a141c2990cd20b6416a902b20d6413400182691de611943d3832d0f1643ec14142af8c8a292a006c837001a0cd41dc879482a30a641578f9502a207343dc432f865e269428989b0865f14447f042d3982e3e1408c41938c8a064a157c29905ae0b4c157837108790b5e14c87b91f2a046c08b802d21390b4e2db815182a2426c22c909c82a30b5c16a81511b8904be185812f05a50a861508eac86073a9434b42cfa0923cb2163cba90a362d2215fc63b0c7e106a152cc79059d03c649780f085073d4c22942758c8a3052121c51d0a22130c49140f1850609d4078421b9c3e03e484e41ef810201f4124409981320d54482414d822e2aea0a4d06921320b52061c0c3018a182204bc52f012e33c2050c0330342000c019866d029212dc0a687e10a5a04746a7821b092236540508637048505360a480030066053401481c518ce17ac71085c103dd0536001852f089617cc7bf820f1632328c7a985fd0022186c187868c8293000c019857f029a308c08e8d4f038a192c33787b50f661e047758847043605242f185eb1c0e2cf459a828d03a105260e282a3023a14b43f0858b1a62052419a86371c0a0dea10dc5f306a221d20a6c033029a00a40e280030c9641bc44a87b31dd6086c14685f5054a17ac16381d116790a96019814d000600a40e2864b112a086c14685f520de1ecc77587b50f023064197421ba0de1ed43c0864b112a36042bf8e071832206c2e0821a829b000c2978f7f033e05341d2850085130d446c5421b95ba0be451a420f89ba135c55841d98bda0d6a0e7c14b16f904261a881f8807b17ec146844b03b100ce01e8033039e04220fccef90fc5073e83787bb03f217ec146844d03b10426019803d0212073c0fcc0030896335c2e08dbc839f000c2bf8ef70606073c22485270bf619b466b85c10bfa42241db8ca3079a) (ReplayFast.packedGroup 6 0x35f400e818b009a329c09b8133032236ec00f80ed1c3a058400c8cf9027e017473b803509f2158473c80051ce6013c73d806705a2055a033c313208d00d60c5813706260b3a00cc18b0266006401a405d809a329c6dd80371ce204fc1d68e76809b062c01b8e71003a01340988fdf003236ec2548e77027e3c6c67c404f84d610a402e404d8542062c01d831305321da201dc0371ce20c8c026801d006e39c43e88cf9007639dc09f8dbb071e0e6c027811d1bd900ee01b8e7118b6019c6f5818b00760e1c19180b509520e0409b82bf1e8500ee026815f1afa007401b8e710fa233e40178e6b0076390441380b12126449201dc071009a00dc738803b1ce6020c19280530b2a018c3e6403b809a057c6be801d006e39c43e88cf9005e0f84208803a80e3019c6f584a9194d019e026801d006e39c43e88cf9027236ec0b58e1d02fa122c6be8cf900aa39ac03a80e50efa39ec72088271f39013e7358d7d0b2a16447208827049a379a026cd7d003a00dc73887d119f200bc62d8003070e0eb473b8703027e062c6dd81a5194e2adc0288f250aa63ae423286690e9e0d441fa902b0f1639cc10c822c80770344804808e806f007401b8387071601c467c40379afa0fa419a843100c200ec01b8313009900de01b83e901a2013c0af90090c49013e1898e6f006e33e402a83e901a210ec3a486d1009e00dc06880750862316c0338e7b04c61cec0c1817f1bd620b470e40679b1a18342b28000809f0c4c7378cf900aa01d487f817b0da6098c3088e7a809b39bc03f808101063874733840505d6212201dc06119f235f4735804f0e6a018467c8e6b1afa013c1f4803b066a10c402680810106399c7398405043e0c6c42e822d068613441d28e76809f0fa4360874d056e21c462c8219043e390407e8e7a809b33e462d86bb1872209c0138dbb009e019c55b8ca70cd2013425684a9036e070c07f40678e060e94001402798b604fc09c8e771bd60e9405a84a91942009c0828f430701018600e80ea806f10542098e7b1b1a39e201ac069003b00746dd80e119f200d409c813f1bd602d473b401d80ce39e401a8c271c3a060415380b7017202ec5dd8d7d00ea038467c802f01ce39ac0748e7500ce39e4209801d0196209c7208c3900c2089c35c8257207e39ec6aa8091006e39ca05ac10309523282033c067203501060208e7680cf038467c804d894612c43814041827e309c6dd4035806a038467c80411cee02dc381813f1b7612c46e24041806a02ec05b85610a9d00d60748e750176316c73c80350aae39dc1d28041070638347a14041874a129c2508dac806f0f641f48d43064a39c201ace79006e00d47a98e72806b03a473a841300821d343a586bb0e6a32ec81f815101d239d412a825704a239bc73d80351afa01345e986250a06057c8688e1c806b036467c8e7b003a03a473a80e51ce200d41ed812b0636310c1a281fd072d010600e80e91cea032c21c83e11afa03745e58e6a806f00dc06d8d7c806f03a473a8e79082600740658075008237ac02b8185006d01060748e751cf2104c00e80cb017602e405a80e1226a33e47358055005e0104739832b020e1dcc70e810104ba019a080ccf9016a209c0808c5b139e064433484a9095a39dc577813f1b75041e00e80e91cea032c3a484391a3a0fa473d804d81ca39c2020ccf9005e39ac0748e750826007405c83e1045a1d6c10c821f104e2f1c73340378e761d2401b8438803b03a473a801d1cee0e3c083403787b20f847aa8e72803b03a405d801d0b520384020401d8176316c00e814d1ce21ebc1918bb90b3600dc2548deb009a05460738e6a809b39e473d80b7017202d40a88d7d009a0a7c18681578d2239ba0a8c0e91cea39ec12b8e79082a032c05d8075103e1a443678e6f0c06271c1eb822e829b03a473a838b020f038467c401d81d239d41c380bb1922128c738837d071600747a48cf881fb2b14733404199f239d41c587af1ce1003e28780412056041c0a6800f014203f20a6c2e50d1218e415541078be638b2020ce2d0be6010407ec34f196501062878041001e0b9434480cfa0d6021a020c32f0082192c7198cac808324647168af50082000c16f8f950f7209a40e6844b029902167f68316808324647168af500ca0e2400780a1196500e66c3888b0e3d002e14f82da800f1a14003800b0b2a08ec7a988148017001c84c80650c7218d4316863707b217e410c800b06a60d3402090cb07960f3402c8085049a0eec42b803907de433400484ff0baa06040f5408587f608dc7098bcd0ba9001e31a835f00ca17e40ea824b184a0c84003815880cb369c2e4800280b73a04344404795be0d3c02380cf16de2ec45d68065151a0a5402d87230fb2195c18086970d2a176417b85031739011e0678b6f175a2ec42f28047051a17d402d87450f322f042ee82030bfa092466b80850b9a112c2288b4918620b1c1f5405b8ade19140328a8d052a195c02d8746819f2ec40328a8d052a011c14685f5173a033c5a48e01077e03f45d4800306020bc424f894913262e2207ecc0d002211d47f781a11429033e0678ba905ce1732067c065151a011c5ce82f11292026c1038002808f2b7c0238ba901fa25240328a8d05e22e72023c003019e2e240238bad1d722dbc0328a8d01fa252451b8adf0226)) (q (ReplayFast.packedGroup 6 0x89483689930f4e21041e38375029e335c026c3a90047320c343828d03de31f402682a705520dbc011404d851a320c343887f0f4e31f41ba824d02ee093402683c6800f11943348299000e40ac00187a709c6037c1a480e10c6a23541e8801106ea19a47d786b700a604b479480d881c340ac14c80070006037c334846506ea0c9a06fc66908ca320c342837506de0a4206ccf53010e3f4c008400785322fc414c8007100e17e40ea8d29152d001e34288690c6a075c14c80d9000e3d245f883c91559036600385f903aa3c1a065cb5f09a22e4a05bc0a12231011602f80450499015e180841e807f032c01f834f150100fe1a78057019602dc01f80df1036000c17380d881bf032c00180b7033a068446590a908a2351466b40d98bce2ca202bc0cb069e015a065c0b7007e037c0a180030196132c40d85eb05ce2caa065c0df0006050c05b84cb20de1ed43c088830cfa028425b902b0196036449581cd05fa286206fc5e5016e12dc06f8f2101c241bc3da87810195038606f85e5007e206c17482fb06c5037e05b9037066a0c6400140b796aa3a8452980738ade17940508cb700cb0714815405789962e1201fc03f016e01cc28a8057096e01942658b2b05ba362a01fc03f00ca015c62a8002816f015c25b803f00ca02dc62a89f504bd02de02b84b700ca27d40398515165101ce03984b700ca192c33887b50f021ecc02b850f0c86037c05b884705262f4206fc4cb16f101ce02b80651d32132c5ba4057a05e145403980df007e143c3368a530f2617dc1a985bd00ad037e5aa80df08e640da06fc0df0996093c5a640df80ca00fc25b80df01360f3a06fc0df140e192c4d040df807e12dc3278c49066a385a032c03f096e037c0708065097a193c0728c49066a19b470b85d681cb2d7428b891e81c3132c01f80e10a46145c59282e70005038601f89230a2a241c173820081bf132c06f834f124d037e28b834f16e901960f38914807f0194790800f01be12dc2658b730a2a0a2401f40df8cda14445f0406580ca090c74a84c7197a363c76085ff01bd01962aa806501c1037e2e08b0480cb01941a789d880cb01945c8800f0cf612dc2b78cb7038a3342032c0df0aaa003c28784b700ca026c2fd826d099636c46db82dd1701037e5fc855501be039404087210996003c5c0815d0e1229ba072c55501c3003c28780f11d2a131c5ac83510be6112c2e0823281bf400450e40dd8a4a022485484ed03da088206dc9d30142275a06cc525190e2dfa069c29905be000c815866706e206e484e40d1839a0932066c45d04e9032e6a78c231b16047415180ee817b14544e440b982260ff2015c52d005501a6034814f0b823d2205bc5e51d7502d613b826e8163446413940918a3e07ca00cc2f90031023e81e8a84806b1d4c8428034810b1bf436c854a81030e2456a834f159e0284815906f0f663bac82682df0c96000c42781b9025e2af448b82ff03761a5a027c2fd009d00ee1a5803a80ff1c5c3bf4071958604a452340679e222e0a024c04913ad01862d58f7e80bb205c36c883e80af112411940558b8a1f02028c4510005013e29185ef0d4d013606e90a480930e445444041838a0e5a01dc1e1000900de19a9116806b11740a3402f8696001200fc0030b960d3c5b08b67003e0282013c2df209a05c4042401f96ce007c505828d10e60d3c00182df205606e418b812f05fe35fc43040198ae217fc00c401f801e26941a78b610bda07241c48b67014a0be4558401d8ada076200cc5e9040a0a5417740058006018467c801f0e0639dc09f8dbb01f2062c3e780271cd6018467c801f0e06062c0028e75005e110c00e8035185a399c12885631cf2154c73b813f1b76329c24c8ab7003235f4066805518b6387412c8e7306660ae201ac0051cea00bc2b18e790892154c0138e6b00c233e400f87031cee04fc6dd8ca7093200646be80cd00aa39bc12a8034805f018467c801f0e06062c73b813f1b762adc07c909100c233e400f8e77027e36ec00e8703031606940b58e1d02e6057c6538ab70cd200646be802f019a001473a8c5b06120b34344900f1ce63c5473c821d07ca39c41fc8dcb0b2e1ee201ac0411eaa387412c8e72804f018467c801f0e0639dc09f8dbb156e03e40c583132121007e0018005076639d200cc01902ea001473a8c5b0f3500660028e75003a017c67c8019034a15a473b813f1b760f2422480028033017c67c8055000a39d406f8e7118b605ec0c4818f031a062c70e8e791cde37ac03b81391b7609041e48e6b07b20fcc06982551ce60c6c20b86f309350016002805f0006001400f8dbb0ff601240b883c919f2006400e802703163c940fc81a4804f33e41d28702803f009c67c4019800a316c00c8dbb027204fc6f58e77031612a405a8399026e0afc7a19026803310041e44005806e39c40028deb003202f4062818d003e33e438181391b760144245832307322ee46f68f4b06fe12842b9839e803f00dc738801d0fa1006600280371ce2007400c87030fa233e200cc0371ce200ec0028deb075e33e409c8dbb0916014462d80190aca068434481210f52165c11f8370803300ec0028deb003a00dc73883af19f204e46dd83131cde015c6be80d118b606940af816b0c0238740798c911cf2104c12d8e6704ca08e410940058076) (ReplayFast.packedGroup 6 0x2b340128a7d060200745cf8029144a006403c40298be614bc344809b108200d41468fef089600e41e083a2804b17cc00e852f0d120094512809b006a0a347f7844100220cac8504025803a14bc5cf85f30d122b34102806f05be31aa00ec38900060d3c0148025173224dc322803317263a5c0298b370bd60abc35487750dc200740348b5f067e20fc03b401d805200cc74b834f173226dc00180250039014e01480331d2e0d3c5cc89b700060094029801d803a2892029c029069e2e64029821907b200a40198e9717260d3c5cc8645111e26dc49b8003004a1b243ba806916be191434086f10d4e1d5438d86db09a2034408981650ba611f40fa8145028209140b4818506820cdc314845f056e1b0435e900d002a02cc41081df02aa0c0415e4069804604645bd40338052000c034803306ca0b9c091406980520d3c5cc80538bca2e7a019c029136e24dc1a78b9900060094019827b00d228940e4827d01ca2cdc0298b9f0bfa0fc456640e5811626dc0728b5f067e044c40787870dde05a2072c08b136e07242a9888f11260e1c18c8335190e2e7c40783ed171e069c3c38411077a1bbc21f81690e9a0444086801480d300cc13d8029136e0d3c5cc80030bea114430d85c10bfa011c0728ef701322e7c0348087067a03ca072c0030b8211442fa80f90c3500ce001803301ca17d4228828d19ae170407cc20b003503ce16f8a7c81cb112477b80990183335c146806907bd00ce014834f173226dc51281c90c8a00943858acd040a2e7a014c0030b8e00cc14c80030052030416f904d0ff6081c58a4033806603cc1a78a79158e1efc07240f380660d3c4d9402981e600a40e280f9069e2c0471080030b82041a07cc0f3004a206a079c0030182171c07940c1818203dc012881b01f241bc3da87810f76000c081810500522f7c646410585ce00f4082410795ca24ca082c025126a436c5ae40f9a0de1ed4001834f004a2b1c082881b01f22c02082c0f70183040c1a78025006629e45638003020e0304873810510362c040848588820f328c53c41058b9e2e5a081c34f0432192c01280ff006629e4563893113660b245c6829506021efc0018cdf16ea008c5ad84cf06ba3b9c6108fab0f6a1ecc29d87210e2e439c15e85cf0359040607b904a81ff000c16f832c81cb03545ca4025869e040417d897d01fe2b3401280e50b7e0a1c51f40ff82020bec1a78ac7006640ac07f8aca82030d3c4988101126e00cc837902b0f6a07143c0884712690406458834f004a03942df88db03c224ca07fd06f0f6a1e040e28847069e2b1a07ec0fd00e6000c07f8a1f0202009c53c4101994617041614027851a17d401340ff9662179c32586710f6a1c8417c815d103629e43848a8681fb01cc32586710f6a1c84001844b0be603f404b85c701fe08140ae8a791f0201bc79483dc81ff00d450f40fd8006112c03980fd0bd2171c50f80f719ae05e453c40fd8c9619c43da80030b8e03e6321893120960b24173858881ef40ac16f85e30006052403780f7010e3bd419640b585be000c3448127016a0bfc1858c45088a414a079c209071a17b44fd40f191820b0206bc33f03250036268800c81a3044c169400d8a6e0032009c25501ae004a04fc45d0a6e0b544444093851e024a00dca9b21be006c04f80d080eb01d434d401380ea004a00ac075002903be03a8fc481db2d2c5028205155503ae7ec82b081d325145d282f115b501762f285ff00b9039e4238b9b14461bf44da40e585ca16fc01740df858a348a03dc6291fd101e606a8046806b0a3401c8cd6801b00d4006877517ad01de2e08046803b170400e804680eb01d4837807a80eb0d3c3da872100f601d4050883d01be214203ac07700ea01e416f904d00de360c0b78e2281bf01dc03c8bbe80f70e2406f88a300f61fdc5e2879d0e52039c072882881cf2f143ce870d0bca204403a807905fa08c2072c85900f61fdc03b807500f20bec17982f505fe0a5442282df0f72413407d8317047a08d46b740df869e227203dc1a101be0e24448851100ee01ec03a80030a161dac37880e5110a039c43c8023132620a43fb82fd02cd039e06f8389112201dc03d850b0e5e1f743b287550a6e144422e84d108f2042c826884518ba2162072c0df0712224403d81e881bf0e2444c40a581ca028438480e7014241bc3da878101ca02942f682190afe190c01481c51c42162c19a8003209a0b7c14c90bd01d2037c10d40e9919a243c231893a81cf028432580e5014a17b410c857f01ce40ac001904d05be0a640e290bd0f4e388477e821b05d224a449d86270a721272073c0a10e12039605082190afe40ac82682df038a42f4085829901ca003c2f6864b20de206c77e8e210f6a0be43138753044611e410d8ab481cb003c2f680a12056000c82681c50216039471082f9041e19d46f187b50c4e1d4c23c837515690396325800f0bda1392052c5ed014a072417e881b02be0832052c15f00660bf42f682190afe0294072851d0532000c82682df217a32dc007850f0066388431086710f6a1e042c583351906086c58240e5a05600ca070c1650ec2331206cc19b033d014e2f990648047001c11285c1004501365d186c51285008e02981cd00460d2436a8fdb0d0e11946d7804d13260a346de861a80a7008c1ac8349000e))) (q (q (ReplayFast.packedGroup 6 0x162440d4025802600a45a8809d15e5004e0148013004a002c5d1801d0a6e0132012c00b002600945b480291286192c1b640258052000c2288c8f0632018485c8b4f07622ab470540138bea009483787b31dd6192c014800b003a14fc1468003070e11446b585c10bfa082c6c78c451e1e006c0228533030e0f641658527013215ac06084ff09ce22040094025801600a4012893920de1ed4321808105f63b1459c80330006002c321893905f63b1459c8061001e0402019c00b000629fc2258042804b00940f8801c804b41bc3dd86f50052013c00580250006237c2a58134804b00a407b802900160094164881a804b41bc3de87390c96002c0198bc31236001c01f8025124d00a60d0800300d2013c0138063016e007400586750f663bac38b802920c229fc0408079112e39a41ba8ba080d3002c001838700d601b42f1867b1c0e01a44ea8f0507b2018422580970ca20a5488c8ee7003a18e457982170f6a1ecc3588115021e11743a98717021611dc85a82b1063a076c0d3807480db01ac001800b009e01dc6a7806c80ef01ac001800b009e01dc036c00f2232206c33a806d0f761bd42e0800b0cda01f417c80db0f7e28ba03eca430a962b5a03bc3710a5a047403081bc80d7000c03580738a5a353c08e806104fd01ae336800b009e4464826902b04d20b7c08b90bd03b6066c8359091004204bc27a83131d4501a656c85e913c9013e1a7806900162604035800b116a013c00180611332146c32585530cda1374374835d0f7a02bc39c80ff0046046403b406b8006002c4c08993135a06a4384896e80d3013c2a9800b001e01a41a788b51302269c035804f099e192c33787bd0e721ed484287530be60252035c04f099e192c33787b31dd601ac72b8029015d01ae027864b0cde1ecc775800b05f200a44ae4069801601a41a7898080d3013c03484cf0cea1ed484280b080d3002c1a789a6809f002c034834f0c96068445a804f0a4a026c4d3404f869e002c0d088b5000611444df906f0f6a1edc027895d0bea0a3466b8c050b8200744c0814f02960114865404f8bd2013a034c0030016171c4dc404f8016190c17e804f21b6266403089a680c7014c47e400b8142002c14683c50bea018c82682df0792049c7f7868902e602d2031c0a10016000c030806300d235048264069868e38ba031c00300e61124293800b014201a4031807d0bf601ac20183d7085240ac11e8d6a80d701ac815407380160284034806300e501f60018061001617ec050806900c602ec726806b03ca01ce07f800a80d7002c0e2906f0f6a1e0419a80f70b15018e16f806280d3000c030800b0bf601f404181c7155a41347828c98801702842bf8069014a000c815904d04d20b7c22890bd14760dc40ed80b9004214cc43082ff0016245a034c0a10afe000c03989e900d628443848069119e381c8228a0280d70284826810b0c9601aa05cc2df0342323c71f40b1839e007204fc52d179e047413f4095813e0072035c6b10039014e0298683051a093402f80530d060a341239099049a02546c3821907be021c1e6805904a64144188816d00220ed41ea8f892006325420780ee80a741ac04383110d150036035801d1382000c56d800d128a0bec0a580b109ce014c54483011f861c8c38d83f706ea011a029c0030cd20a6482682df205609a407d8e3720d630dc6738053027a3bcc6ef40b195b600740068945029601ac0018ba501d202e45448b6b0cd2413416f902b04d2014c07d8c36801b00340d08426801b0074001806b13262dac2898adb03422e94058800d017901ae56d8b871e72039c544904d05be03844a281a10e1203c403540e18216007428b82fb02960382073cadb052a0c045c38e9d003900ee15a803b008d03963948bda817b2dac00e8baf168a02f439787dd18ba009c54440d18a2214dc41786bf0c463ddc77840b1816225145b580cb81720072058c0cb0aa602c45b58519188228cc2f98adb1982007421382f90671032e0688cd3168a154c0588b6b188228cc00e80cb05f22b6a068c553084d032e22e851907c500062fa855f1e3215940008cd68177073443640b3951e0c04570409d8c96026e6b8801c80c3172c03040798102317453f40618b8e081c02f87a705ce1524034852b0726018203bc9af014226b2034c44b00d214ac1a88f53063d01a6034820702a60f5c05d807700f2353c76340798a56081c0a9806907ae02ec03b83511a4d01de0258709013901a630e87fb040d015614c82df0435014e01184650f1500e65fd801c806714dc00e4029851a17d40e8801d8006172c00e40258cfe344200ec02900660094050859b20de1ed43c0902b038a039c013801c8067009401480a10afe007401981a1007240ac16f8003051a325c0dc812e80730074012802901420b7c0d087090a9213d48178ecd01aa06fa019c025005202842bf801d000600cc33382df06ea0b5a019c0250052007451081a1014900a60148055003900a65638025003a03f45cb402580f22b344db8025166e00a45cc85eb003a00cc0e28c190efe1c5c1fb8a7d0e1200744db8acd004a2cdc0148b990bd600cc0e28c190efe1c5c1fb8a7d0ada2d7c826810b0342032c66d4033936e00cc3bf871707ee40ac53e403380522e640128b37003a1c940018d4f16bd00a63e0801c804b) (ReplayFast.packedGroup 6 0x1ac34086b30b820fdc023400980361344031810b000600d402885f31f02112c2e3801d211641ac0068537038a00a40048037188d014601a85190c8e0114028800d003a16ec29b80470d26194c2ff83bf18c601dc17c80a480a3018c08580350a32191c16f80030afe01ec0e2804905620a4c2e080470bfe01d43ff830100a2010a03dc03505be011406a804700ea01ec077830480eb01cc03a808500d101ee28c86470ffe00ce17c8033015d00e6268845b0a723da439f8777007100fe018803f10ca01aa031c3fd0039017e323845b0caa1a82028c1e102b501161a7800d0bca006a01dc56f0035008e02980aa800f000c2e385c10712008c2718f8b01820e242718f8b00a60034023856d0c8a018401180bd000e011402486810d4e1bc43a18c8b0712138c7c586530046018419a8bed021600ec0f085a08077014c01d809c808b0e242718f8b00a60034023856d00c2008c05e80aa807703a40b44007869e19a400384650076047c815878b0552033a01dc669000e119414c80031fb631f434280ea804f000c1d3800306de10ac05f81250abe0f5c1c4801b0a8e068c0648375095612bc1cd80410a12009c8508f8f1eda070413c402783460c444c786c30fca332c07180628003068401d810b0002000c1c4805300a2009c826809500be139c05d812900f615946cb86890bc601bc02282fb10c6307c883407b80060e2401d80510216413404a805f05fe139c05d8129096e007429e807a80bf017c1c4803b03420144013810b0112025c04680bb05fe0e2400e86ab00dd0236841808c812f0224085904d032a04c414e808d86220ab2044c05f00060e2401d80510216413404a802d033a022418a808d008a025c06f80a705620dd40238c7f03c20e5409f8cfa812f420c61f837a811b042c01d838900a2017c82680950176365c09480451c0614f400e4089a09a025401682ad00160acc14e8375008a41ac0998eb7036237da02fc55f0a66014401d83890342042c8268095004e014c00086890bc6017c17f806f05f600740a587fd194a1ca45e4407b80f61aba02fc389007606842b0819d021641340288027008a02241bd805f20d60ac43ea8c73027635940b08de081130e2401d80510216413404a806f052a0114632405180a2000c1c480010342042c8268113013a00c404b865700d60a541a782cb001a02f40e485c1008e033400e4051871200d2000c0010c721a0c085800308a20ab4845906b06220c545568d670119000600181a102160e240008d0f211500ee0288389007600d408580890a4a000c6a484ed1a0203748548bb50c6218dc31d83311b7e154400d83b1018e084c1768cfd027630a2054c387086d024e05c800280ab0154826405b8a32306a02bc51f0549014e068803b01cd011604a830100dd01067a987c8807b1704023403580060006000801a8027022c031802d0bd600ca008c0af00c6015c03b4001869e003414685f50002112c30d85fd00220a2c0208092802300042258035008a03141468b770bea186c217801105fe031c1a7800d007a1f6c2fe80610b820c44054895f03a63bec82682991e4a0b640098649070a036c34c4011889600d4008839c808b0d3c00685c10002112c01a828d0bea186c84b85fd018602b40d28c3b059607141bb8010800300041d08cd68003014c18885f5051a17042fe834f001a053c02280870d120004196904f03962104020c2030081014e2e0814f024e17d414685c100a6031c0628d6710d61a2400081a50d12413c65a81ca80a70f1414685f5161a014c06c904f00b609c40e5409b813614ac04a802705e201ba04dc09b015e0bc403b403b80c2000a005c00b00750036005800c80cf002c03340f1801606ba076c00b01d901260058048811f002c0474071801601c2077c00b07cd011e005804681d3002c1e140e780160d92070c00b1c85036e0058e8881af002c0cc40d18016048a060c00b042902f60058cd28177002c5ab40b7801629d205ac00b158502ce0058b828163002c59140af8016298a052c00b140902860058b2c813b002c45d409b8016244a04cc00b127d025e00588d0812b002c535408b801626f2041c00b142501f60058a2c80f3002c542407780162aaa03ac00b13d501ce0058a4680df002c55c406d8016275a035c00b11e901a6005898480c7002c4cf404f8016286a026c00b135d010e0058962807f002c496403180162392016c00b1351009e00589208037002c016834f001a006c4a5805311fa2dc46768b4b067e06845d5801d004e2a3c05984d101e9006e005802d0bea0a340018ae1003a057c0a58031175635ac2e080c3029e3f8c00d8ac11ded00c60058ae1003a052c17d815f005a0d3c006864505e22a3c07b82df06ce0342016c34f001600c44a589c500062b8451c800d0392035402386fd0efe1e2438b870d07ee2a3c8158269209a0b7c037802d06e204843fd906b000a01845a5808b0356360c15d8cc68063000c2e3800b03422eac4e2800314722b8417c800d198219140e48031169600cc0398b708067146c26880d68063002c5d5800300c217cc00e8d731e122dc488a83388053171c51d4025a056413485e8916802719a401882d880170d3c0018033004a004c014800b00c2381c580881a8067004c014800b1195009600980290016232c01480250016)) (q (ReplayFast.packedGroup 5 0xcd400d80090bfe01d4102873c8013010c02e806c800b000400183190006000400380d50016003c06085c700c202f480e800d0c8a00140048036801f00042e380611a9e00ac61182a3013d002e00080030b8e00d41bc400980a6000400386cb0e720464078801c800b0004003803f0131000602280090002001400582b30216003c016808b060e016c026400f800a078c00180352056171c00680051c7a13d46ff8e5b00ce01c402481c910ca013a005c0030b8e00240008013000a003c01a80451882002c021808b009a372417c806880170024000800b000a004405b807900120004002800b0026310400a800f008a372417c806f007201ca00ac00f006a0114041804f01de01f46098dc8802700140f1400b800a078c002904d0216003c01a800b003e01f404580b3069e116c00690bd002611e2005c005001e00d4022800b010602ec1a78c411b920be403740138eae1b8437e8055008d002e826810b000a003c01a804500b6013c05a82f901c220e2002c035069e00140108017044a076c3dc4005869e00d4002902b217a04ba002c003000a0aac15985c1005e023c5f4811b002900161a7800d006a003c001804514763614002801301822c5414985c104c241dc023808f0016012c32983d9089600747ea80a30135004e835808700063e042e0800b806a0d3c00681c5002636140028045011e002c04a806d006601ca009c035008601a417c8012802b00540058095019600c200ac02d01960272000c009006a000400184e7034211441a78b15053a0a640139083033a04c2000c0090002000c0148015003a17040058019009900560048029069e00340008035002a02dc0d08053162a227c14987510076017a00ac0092056005406782ca802b00d41a7902b147609a45f7904d1ef6006c00490bd000a01640d3800308a20dc4049802505fe0194014800d06d6005402780b50142081419f8e8c802b006c1a7800d0002116c02b845b069e003400d856f1882000c2288553001200d41b58733014a03b403b8e8d1d1e19547488341066e1044054874d002a0a5c072862a8053000c228834f006a00f404a902b04d200a45f783710126035c7488c6b059602c41b587331d1a0f6c747403d805a004600185c10015002600182df001200b41a7800d012a00d404185c100de011c37e807f07ed00260048010803312fc19d8be4802300d416f8003003600641a780010342003400e80530ade11742e080470bfe02445fe8011066a010200cc07d010201e400c803c806f011c03e808100f2023c0458301052a0af403f86fc8013191c16f8003006a011428c806302260024018809d0182) (ReplayFast.packedGroup 1 0x1c48001000e000c03085c7001a001481582df2146071401a80d3017a011c2b680c10045001601a800301aa171c0068047000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29802 : (runProg 6 (evenMask 217) (s29802,get4 s29802 0) p29802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h93 h94 h96 h99 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29802 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4131 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5263,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R u63 Z2839 63),Z7261,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4597,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),Z5489,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2166,Z6512,Z2166,Z2166⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7619,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4996,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1566 63),Z5678,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2308,Z6817,Z2308,Z2308⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R (R Z5109 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5798 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2566,Z6971,Z2566,Z2566⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4224 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1080,(R Z5287 u109 109),Z1080,Z1080⟩,⟨(R u71 Z2012 71),Z6200,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7332,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,Z4704,Z296,Z296⟩,⟨(R u121 Z1277 121),(R Z5532 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2217 99),Z6588,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3320,(R Z7692 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z488 u76 76),Z5019,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1678 1),(R Z5713 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2367 62),(R Z6842 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3591⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5148 u84 84),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5838,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7010,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4355 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R Z5424 u93 93),Z1118,Z1118⟩,⟨(R u120 Z2059 120),Z6284,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7491 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4925,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5555 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z6717,Z2247,Z2247⟩,⟨Z3375,(R Z7744 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5042,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1732,Z5738,Z1732,Z1732⟩,⟨(R u63 Z2417 63),Z6880,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3665⟩,⟨⟨(R u65 Z854 65),(R Z5181 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1883,Z5930,Z1883,Z1883⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7108 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4484 u109 109),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1148 7),(R Z5460 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6432,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7561,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4961,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u90 Z1424 90),(R (R Z5582 u93 93) u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2269,Z6760,Z2269,Z2269⟩,⟨Z3443,Z7847,Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z5069 u84 84) u117 117),Z657,Z657⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨(R u80 Z2487 80),Z6905,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3733⟩,⟨⟨Z926,(R (R Z5227 u93 93) u109 109),Z926,Z926⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R Z2744 u61 61),Z7179,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z3902 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4160 u84 84) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1046,(R Z5269 u109 109),Z1046,Z1046⟩,⟨Z1974,Z6136,Z1974,Z1974⟩,⟨(R (R Z2877 u117 117) u127 127),Z7268,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z261,(R Z4628 u109 109),Z261,Z261⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5497,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7639,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z436,(R Z5004 u109 109),Z436,Z436⟩,⟨(R u96 Z1584 96),(R Z5685 u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2318 u61 61),Z6824,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3525⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5128 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1829,Z5809,Z1829,Z1829⟩,⟨Z2585,Z6978,Z2585,Z2585⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z5293,Z1090,Z1090⟩,⟨(R u71 Z2019 71),Z6224,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7340,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4907 u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1328 90),(R Z5537 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u99 Z2224 99),Z6628,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3325,Z7701,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z503 12),Z5024,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1695 65),Z5719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),(R Z6847 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z5155 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1856 116),Z5845,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7026,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4380 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),Z5443,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2067,Z6360,Z2067,Z2067⟩,⟨Z3018,Z7503,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4930,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1373,(R (R Z5561 u93 93) u109 109),Z1373,Z1373⟩,⟨(R u12 Z2251 12),Z6723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R Z7760 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z606,Z5049,Z606,Z606⟩,⟨Z1740,Z5745,Z1740,Z1740⟩,⟨(R (R Z2448 u109 109) u127 127),Z6888,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3689⟩,⟨⟨Z877,Z5210,Z877,Z877⟩,⟨Z1894,Z5964,Z1894,Z1894⟩,⟨(R u116 Z2706 116),(R Z7129 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4528,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6452,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7572,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4968 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1455,Z5658,Z1455,Z1455⟩,⟨Z2274,Z6775,Z2274,Z2274⟩,Z3449⟩,⟨⟨(R Z678 u16 16),(R Z5091 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1762,(R Z5775 u117 117),Z1762,Z1762⟩,⟨(R u80 Z2498 80),Z6911,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3739⟩,⟨⟨Z942,(R (R Z5231 u93 93) u117 117),Z942,Z942⟩,⟨Z1937,Z6040,Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R Z7205 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4183 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R Z5273 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7289,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z270,(R Z4643 u109 109),Z270,Z270⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5521 u93 93),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2185 u122 122),(R Z6552 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3231 63),(R Z7647 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u12 Z451 12),(R Z5008 u117 117),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5691,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u62 Z2351 62),Z6830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R Z5136 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z5819 u109 109) u117 117),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 Z2598 116),Z6988,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z5299 u117 117),Z1101,Z1101⟩,⟨Z2030,Z6245,Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7354 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4913 u84 84) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5544 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u99 Z2233 99),Z6672,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3337,Z7727,Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5030 u109 109),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),(R Z5726 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2396 u109 109),Z6858,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3620⟩,⟨⟨(R u1 Z830 1),(R (R Z5165 u84 84) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1860 116),(R Z5864 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u99 Z2651 99),Z7041,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4399 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z5448,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2073 120),Z6384,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3022 57),(R Z7512 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4935,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5567 u93 93),Z1386,Z1386⟩,⟨(R u12 Z2255 12),(R Z6738 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3388,Z7772,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z5061 u84 84),Z621,Z621⟩,⟨Z1749,Z5755,Z1749,Z1749⟩,⟨(R (R Z2453 u109 109) u127 127),Z6892,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3707⟩,⟨⟨(R u90 Z899 90),Z5215,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1919 u109 109),Z5984,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2725,Z7146,Z2725,Z2725⟩,Z3879⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4560 u109 109),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5475,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z6472,Z2145,Z2145⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7589 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4974 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1470 u61 61),(R Z5664 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2282,Z6797,Z2282,Z2282⟩,Z3458⟩,⟨⟨(R u80 Z689 80),(R (R Z5098 u84 84) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u99 Z1796 99),(R Z5784 u117 117),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u57 Z2518 57),Z6921,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5250 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1952,Z6060,Z1952,Z1952⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7232,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5281 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6188,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7314,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z292,Z4667,Z292,Z292⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5525 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7656,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u90 Z476 90),Z5014,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z5709 u109 109),Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z6835,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3574⟩,⟨⟨(R u71 Z751 71),(R Z5142 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1846 99),(R Z5826 u109 109),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2611 u122 122),(R Z6996 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z5308 u117 117),Z1106,Z1106⟩,⟨Z2052,Z6260,Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R Z7359 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4917 u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5549 u93 93),Z1358,Z1358⟩,⟨Z2243,Z6692,Z2243,Z2243⟩,⟨Z3352,(R Z7738 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z548 12),Z5036,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1723,Z5732,Z1723,Z1723⟩,⟨(R u63 Z2407 63),Z6870,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3656⟩,⟨⟨(R u65 Z847 65),(R Z5172 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5898,Z1871,Z1871⟩,⟨(R u99 Z2659 99),Z7052,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5456 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7523 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4956,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5573 u93 93) u117 117),Z1391,Z1391⟩,⟨Z2259,Z6752,Z2259,Z2259⟩,⟨Z3428,Z7834,Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5065 u84 84) u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1753,(R Z5761 u109 109),Z1753,Z1753⟩,⟨(R Z2475 u64 64),Z6897,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3713⟩,⟨⟨(R u90 Z910 90),(R Z5223 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨Z2735,Z7169,Z2735,Z2735⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4583,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R Z5482 u109 109),Z1177,Z1177⟩,⟨Z2159,Z6492,Z2159,Z2159⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7594 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4992,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1509 62),Z5670,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2293 u76 76),(R Z6808 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3505⟩,⟨⟨(R Z703 u94 94),(R (R Z5105 u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1805 99),(R (R Z5792 u109 109) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2547 121),Z6955,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3761⟩,⟨⟨Z973,Z5258,Z973,Z973⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨(R u126 Z2816 126),(R Z7249 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4132 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z5264 u117 117),Z1023,Z1023⟩,⟨Z1971,Z6124,Z1971,Z1971⟩,⟨(R Z2848 u56 56),Z7262,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4608 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5490 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2167,Z6516,Z2167,Z2167⟩,⟨(R u126 Z3197 126),Z7623,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1568 63),(R Z5680 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5800,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2581 u52 52),(R Z6972 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5288 u109 109) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6212,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z7333 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R Z4715 u117 117),Z297,Z297⟩,⟨(R u90 Z1316 90),(R (R Z5534 u93 93) u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u99 Z2220 99),Z6592,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3321,(R Z7693 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z5021 u109 109),Z493,Z493⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5715,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2368 62),(R Z6843 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3593⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z5149 u84 84) u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u99 Z1851 99),(R Z5839 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2640 116),Z7012,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z5425 u93 93),Z1121,Z1121⟩,⟨Z2061,Z6292,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7492,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4926,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5557 u93 93),Z1369,Z1369⟩,⟨Z2248,Z6719,Z2248,Z2248⟩,⟨Z3376,(R Z7754 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z5043 u117 117),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1734,(R Z5739 u117 117),Z1734,Z1734⟩,⟨Z2423,Z6884,Z2423,Z2423⟩,Z3670⟩,⟨⟨(R u65 Z856 65),(R Z5185 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,Z5942,Z1885,Z1885⟩,⟨(R u116 Z2700 116),Z7114,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3868⟩⟩,⟨⟨⟨Z160,Z4488,Z160,Z160⟩,⟨(R u7 Z1149 7),Z5462,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z6436,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),Z7565,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4962 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1427 96),Z5653,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2270,Z6763,Z2270,Z2270⟩,Z3445⟩,⟨⟨Z660,(R Z5071 u84 84),Z660,Z660⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨(R u80 Z2489 80),Z6906,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3735⟩,⟨⟨Z938,(R Z5228 u93 93),Z938,Z938⟩,⟨Z1930,Z6028,Z1930,Z1930⟩,⟨Z2772,Z7185,Z2772,Z2772⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4164 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,Z5270,Z1047,Z1047⟩,⟨Z1975,Z6148,Z1975,Z1975⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7278,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z267,(R Z4632 u109 109),Z267,Z267⟩,⟨(R u96 Z1222 96),(R Z5499 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2177,(R Z6536 u28 28),Z2177,Z2177⟩,⟨(R u63 Z3228 63),(R Z7643 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z440,Z5005,Z440,Z440⟩,⟨(R u96 Z1585 96),Z5687,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2319 u61 61),Z6825,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5130 u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,(R Z5812 u117 117),Z1831,Z1831⟩,⟨(R Z2586 u52 52),(R Z6982 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4248,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1092,(R Z5294 u117 117),Z1092,Z1092⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6232,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7342,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4909 u84 84),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5540 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),Z6656,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z5025 u117 117),Z519,Z519⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5721 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 Z2391 126),Z6852,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3608⟩,⟨⟨(R u1 Z817 1),(R Z5158 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5848 u117 117),Z1857,Z1857⟩,⟨(R u116 Z2646 116),Z7027,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4384 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),Z5444,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u120 Z2068 120),(R Z6364 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7506,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨Z1375,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1375,Z1375⟩,⟨(R u12 Z2252 12),Z6725,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R Z7762 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z5052 u117 117),Z609,Z609⟩,⟨Z1743,(R Z5748 u117 117),Z1743,Z1743⟩,⟨(R Z2449 u109 109),Z6889,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3690⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨Z1895,Z5968,Z1895,Z1895⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7132 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4540 u117 117),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R Z6456 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R Z7578 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4969 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,(R Z5659 u117 117),Z1461,Z1461⟩,⟨Z2276,Z6794,Z2276,Z2276⟩,Z3451⟩,⟨⟨(R u80 Z679 80),(R (R Z5094 u84 84) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R Z2501 u128 128),Z6912,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3741⟩,⟨⟨Z943,(R Z5233 u93 93),Z943,Z943⟩,⟨Z1949,Z6048,Z1949,Z1949⟩,⟨(R u62 Z2789 62),(R Z7217 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5275,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z6172,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2914 120),Z7308,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z289,(R Z4644 u109 109),Z289,Z289⟩,⟨Z1235,(R Z5522 u93 93),Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z6556 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7648 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z5010,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5696,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u62 Z2354 62),Z6831,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R Z5138 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5821 u109 109),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 Z2599 116),(R Z6992 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5301,Z1102,Z1102⟩,⟨Z2031,Z6248,Z2031,Z2031⟩,⟨(R u121 Z2957 121),(R Z7356 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4914 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5545 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2235 99),Z6676,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3339,Z7731,Z3339,Z3339⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5031 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1704 65),(R Z5727 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,Z3632⟩,⟨⟨(R u65 Z840 65),(R (R Z5166 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1861 116),Z5874,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u99 Z2655 99),(R Z7043 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4400 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5450 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2075 120),Z6392,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7513,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4952 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,(R (R Z5568 u93 93) u117 117),Z1388,Z1388⟩,⟨Z2256,Z6739,Z2256,Z2256⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩,⟨⟨Z623,(R Z5062 u84 84),Z623,Z623⟩,⟨Z1750,Z5756,Z1750,Z1750⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u90 Z907 90),Z5216,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1920 u117 117),Z5988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2726,Z7147,Z2726,Z2726⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4564,Z194,Z194⟩,⟨(R u71 Z1172 71),Z5476,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2147,Z6476,Z2147,Z2147⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7591 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4975 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u61 61),Z5665,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2290 u76 76),Z6798,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3498⟩,⟨⟨(R u80 Z691 80),(R Z5100 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u99 Z1797 99),(R Z5789 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3757⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5251,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1954,(R Z6061 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7234,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6192,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7320,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z293,Z4668,Z293,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5526 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z6580,Z2196,Z2196⟩,⟨Z3317,Z7686,Z3317,Z3317⟩⟩,⟨⟨(R u90 Z483 90),Z5015,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1666 1),Z5710,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),Z6838,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3575⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z5143 u84 84),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5828 u109 109) u117 117),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2613,(R Z6998 u28 28),Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4344,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5419 u93 93),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z6272,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2961 121),Z7366,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4919 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R (R Z5551 u93 93) u109 109),Z1359,Z1359⟩,⟨Z2244,Z6700,Z2244,Z2244⟩,⟨Z3353,(R Z7740 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z550 12),Z5037,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1724,Z5733,Z1724,Z1724⟩,⟨(R u63 Z2409 63),Z6874,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3658⟩,⟨⟨(R u65 Z849 65),(R (R Z5174 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z5910,Z1876,Z1876⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3862⟩⟩,⟨⟨⟨Z141,(R Z4416 u93 93),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6412 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7527 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4958 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1392,(R Z5575 u93 93),Z1392,Z1392⟩,⟨(R u12 Z2260 12),(R Z6754 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3434,Z7836,Z3434,Z3434⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5066 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1755,(R Z5762 u109 109),Z1755,Z1755⟩,⟨(R (R Z2477 u16 16) u64 64),Z6898,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3716⟩,⟨⟨(R Z913 u84 84),(R Z5224 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z6008,Z1925,Z1925⟩,⟨Z2738,Z7174,Z2738,Z2738⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4584,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R Z5484 u109 109) u117 117),Z1182,Z1182⟩,⟨Z2161,(R Z6496 u28 28),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z7596 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4993,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1510 62),(R Z5672 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2294 u76 76),Z6809,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3506⟩,⟨⟨Z705,(R (R Z5106 u84 84) u93 93),Z705,Z705⟩,⟨(R u99 Z1808 99),(R Z5794 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2548 121),Z6959,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z976,(R Z5260 u109 109),Z976,Z976⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨(R u126 Z2818 126),(R Z7251 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4136 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z5266,Z1032,Z1032⟩,⟨Z1972,Z6128,Z1972,Z1972⟩,⟨(R u120 Z2857 120),Z7266,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z247,Z4615,Z247,Z247⟩,⟨(R (R Z1207 u32 32) u56 56),Z5492,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2169,Z6520,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z7627,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1569 63),(R Z5681 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2313,(R Z6819 u28 28),Z2313,Z2313⟩,Z3522⟩,⟨⟨(R u7 Z723 7),(R (R Z5113 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5803 u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2582 u52 52),Z6974,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4236,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R Z5290 u109 109),Z1086,Z1086⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6216,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2941 57),Z7334,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R Z4716 u117 117),Z298,Z298⟩,⟨(R u90 Z1317 90),(R Z5535 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2222,Z6600,Z2222,Z2222⟩,⟨Z3322,(R Z7694 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z496 12),Z5022,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u65 Z1692 65),(R Z5717 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),(R Z6844 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3594⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5150 u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5841,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z7015,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4363,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R (R Z5427 u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u120 Z2062 120),Z6352,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7497,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4927,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R (R Z5559 u93 93) u109 109),Z1370,Z1370⟩,⟨(R u12 Z2249 12),Z6720,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,(R Z7756 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z5045,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨Z2432,Z6885,Z2432,Z2432⟩,Z3674⟩,⟨⟨Z864,(R (R Z5188 u84 84) u117 117),Z864,Z864⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7124,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4516,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1158 71),Z5464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6440,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7567,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4964,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5654,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2271,Z6767,Z2271,Z2271⟩,Z3446⟩,⟨⟨(R Z675 u16 16),(R (R Z5088 u84 84) u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1760,(R Z5770 u117 117),Z1760,Z1760⟩,⟨(R u80 Z2493 80),Z6908,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3737⟩,⟨⟨Z940,(R Z5229 u93 93),Z940,Z940⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨(R u62 Z2777 62),Z7203,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4168 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨(R u120 Z2908 120),Z7279,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z268,(R (R Z4636 u109 109) u117 117),Z268,Z268⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5501,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2180,(R Z6548 u28 28),Z2180,Z2180⟩,⟨(R u63 Z3229 63),(R Z7644 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u12 Z441 12),Z5006,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5688,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2320 u61 61),Z6828,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3534⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5131 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1833,(R Z5817 u109 109),Z1833,Z1833⟩,⟨(R u116 Z2590 116),Z6983,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩⟩,⟨⟨⟨Z35,(R Z4313 u93 93),Z35,Z35⟩,⟨Z1098,Z5296,Z1098,Z1098⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6240,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2954 121),(R Z7343 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4910 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5542 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),Z6660,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3328,Z7719,Z3328,Z3328⟩⟩,⟨⟨Z535,Z5027,Z535,Z535⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5723,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2393 126),Z6855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611⟩,⟨⟨(R u1 Z823 1),(R Z5159 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1858 116),Z5855,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7030,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4392 u93 93) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5446 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u120 Z2070 120),Z6368,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3020 57),Z7508,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4932,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R (R Z5564 u93 93) u109 109),Z1379,Z1379⟩,⟨Z2253,Z6726,Z2253,Z2253⟩,⟨Z3385,(R Z7763 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z5058 u84 84),Z615,Z615⟩,⟨Z1744,(R Z5753 u109 109),Z1744,Z1744⟩,⟨(R (R Z2450 u109 109) u127 127),Z6890,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3691⟩,⟨⟨(R u90 Z895 90),Z5212,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,Z5976,Z1897,Z1897⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7133 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4548,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1167 71),(R Z5473 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6460,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7584,Z3071,Z3071⟩⟩,⟨⟨Z387,(R (R Z4971 u93 93) u109 109),Z387,Z387⟩,⟨Z1464,Z5661,Z1464,Z1464⟩,⟨Z2279,Z6795,Z2279,Z2279⟩,Z3454⟩,⟨⟨(R u80 Z680 80),(R Z5095 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1764,(R Z5779 u117 117),Z1764,Z1764⟩,⟨(R u57 Z2509 57),Z6918,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3752⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5247,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1950,Z6052,Z1950,Z1950⟩,⟨(R u62 Z2790 62),Z7223,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4197 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5277 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z6180,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7309,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z290,Z4652,Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z5523 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),(R Z6560 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7649 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z455 12),Z5012,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5703 u117 117),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u62 Z2356 62),Z6833,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3551⟩,⟨⟨(R u71 Z748 71),(R (R Z5140 u84 84) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1843 u35 35) u52 52),(R Z5823 u109 109),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u116 Z2602 116),(R Z6993 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5303 u117 117),Z1103,Z1103⟩,⟨Z2041,Z6252,Z2041,Z2041⟩,⟨(R u121 Z2958 121),(R Z7357 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4915 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5546 u93 93),Z1341,Z1341⟩,⟨Z2238,Z6680,Z2238,Z2238⟩,⟨Z3341,(R Z7735 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5032 u109 109) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1712,(R (R Z5728 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2402,Z6862,Z2402,Z2402⟩,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,Z5878,Z1862,Z1862⟩,⟨(R u99 Z2656 99),Z7044,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5452,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z6400,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7518,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4954,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,(R Z5570 u93 93),Z1389,Z1389⟩,⟨(R u12 Z2257 12),Z6744,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7812,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z5063 u84 84),Z625,Z625⟩,⟨Z1751,(R Z5757 u117 117),Z1751,Z1751⟩,⟨Z2455,Z6895,Z2455,Z2455⟩,Z3710⟩,⟨⟨(R u90 Z908 90),(R Z5218 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5992 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2729,Z7158,Z2729,Z2729⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4568,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5479,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6480,Z2151,Z2151⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7592 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4977 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1472 u61 61),Z5666,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2291 u76 76),Z6802,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3501⟩,⟨⟨(R u80 Z693 80),(R (R Z5103 u84 84) u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u99 Z1799 99),(R Z5790 u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2541 121),Z6950,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨(R Z969 u67 67),(R Z5254 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7244,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,(R Z5285 u109 109),Z1078,Z1078⟩,⟨(R u71 Z2007 71),(R Z6196 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2933 57),(R Z7322 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,Z4687,Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5528 u93 93) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2210 u35 35),Z6584,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3318,(R Z7689 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z485 90),Z5016,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1669 1),Z5711,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2364 62),(R Z6839 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3579⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z5144 u84 84) u117 117),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u99 Z1848 99),(R Z5830 u109 109),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z7003,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4347,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5422 u93 93),Z1114,Z1114⟩,⟨(R Z2054 u56 56),Z6276,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2962 121),Z7367,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4922,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z5552 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,Z6708,Z2245,Z2245⟩,⟨Z3372,(R Z7742 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z555 12),(R Z5038 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1726,(R Z5734 u117 117),Z1726,Z1726⟩,⟨(R u63 Z2413 63),Z6877,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3661⟩,⟨⟨(R u65 Z851 65),(R Z5176 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1877,Z5918,Z1877,Z1877⟩,⟨(R u116 Z2695 116),Z7103,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4472,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6416,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7535,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4959,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5577 u93 93) u117 117),Z1393,Z1393⟩,⟨(R u12 Z2261 12),Z6755,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3437,Z7839,Z3437,Z3437⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5067 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1756,(R (R Z5764 u109 109) u117 117),Z1756,Z1756⟩,⟨(R (R Z2480 u16 16) u64 64),Z6900,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3719⟩,⟨⟨Z917,(R Z5225 u93 93),Z917,Z917⟩,⟨Z1926,Z6012,Z1926,Z1926⟩,⟨(R Z2740 u61 61),Z7176,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4592 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1194,(R Z5486 u109 109),Z1194,Z1194⟩,⟨Z2162,Z6500,Z2162,Z2162⟩,⟨(R u62 Z3192 62),Z7601,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4994 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1520 62),Z5673,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2299,Z6812,Z2299,Z2299⟩,Z3509⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5796,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2556 u117 117),(R Z6961 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩,⟨⟨Z982,Z5261,Z982,Z982⟩,⟨Z1965,Z6100,Z1965,Z1965⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4152 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z5268,Z1044,Z1044⟩,⟨Z1973,(R Z6132 u28 28),Z1973,Z1973⟩,⟨(R u120 Z2858 120),Z7267,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z259,(R Z4624 u109 109),Z259,Z259⟩,⟨(R u120 Z1212 120),(R Z5495 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨(R u126 Z3207 126),(R Z7633 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5003,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u32 32),(R (R Z5683 u109 109) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2316 u61 61),Z6821,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R Z5127 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨(R Z2583 u52 52),Z6976,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6220,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4904 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1322 90),(R Z5536 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u99 Z2223 99),Z6608,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3323,(R Z7696 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z499 12),Z5023,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1694 65),Z5718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),(R Z6845 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩,⟨⟨Z811,(R Z5151 u84 84),Z811,Z811⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5843 u117 117),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2643 116),Z7022,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z5429 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u120 Z2064 120),Z6356,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7501,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4929 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R (R Z5560 u93 93) u109 109),Z1372,Z1372⟩,⟨Z2250,(R Z6721 u28 28),Z2250,Z2250⟩,⟨Z3380,(R Z7759 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z5047 u117 117),Z599,Z599⟩,⟨Z1739,(R Z5743 u117 117),Z1739,Z1739⟩,⟨Z2434,Z6887,Z2434,Z2434⟩,Z3677⟩,⟨⟨Z871,(R Z5208 u93 93),Z871,Z871⟩,⟨Z1893,Z5960,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7128 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨Z164,(R Z4524 u109 109),Z164,Z164⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6448,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),(R Z7568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4967 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1450,Z5656,Z1450,Z1450⟩,⟨Z2273,(R Z6769 u28 28),Z2273,Z2273⟩,Z3447⟩,⟨⟨(R Z676 u16 16),(R Z5090 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1761,Z5772,Z1761,Z1761⟩,⟨(R u80 Z2495 80),Z6909,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3738⟩,⟨⟨Z941,(R Z5230 u93 93),Z941,Z941⟩,⟨Z1936,Z6036,Z1936,Z1936⟩,⟨(R u62 Z2780 62),Z7204,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4176 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),Z5272,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z6160,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7283,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z269,(R Z4641 u109 109),Z269,Z269⟩,⟨(R u120 Z1224 120),(R Z5504 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u122 122),(R Z6549 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z3230 63),(R Z7646 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u12 Z444 12),Z5007,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u96 Z1637 96),(R Z5689 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2348,(R Z6829 u28 28),Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5132 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1836,(R Z5818 u109 109),Z1836,Z1836⟩,⟨Z2596,Z6987,Z2596,Z2596⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4316 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z5298,Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7347,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4911 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5543 u93 93) u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u99 Z2232 99),Z6664,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3333,Z7723,Z3333,Z3333⟩⟩,⟨⟨Z538,(R Z5029 u109 109),Z538,Z538⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5725 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2394 126),Z6857,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩,⟨⟨(R u1 Z828 1),(R Z5163 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1859,(R Z5858 u117 117),Z1859,Z1859⟩,⟨(R u116 (R u99 Z2649 99) 116),Z7037,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4396 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨(R u120 Z2072 120),Z6380,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3021 57),Z7511,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4933 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5566 u93 93),Z1384,Z1384⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,⟨Z3386,(R Z7767 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z620,(R (R Z5059 u84 84) u93 93),Z620,Z620⟩,⟨Z1746,Z5754,Z1746,Z1746⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6891 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3696⟩,⟨⟨Z897,(R Z5214 u109 109),Z897,Z897⟩,⟨Z1898,Z5980,Z1898,Z1898⟩,⟨Z2723,Z7141,Z2723,Z2723⟩,Z3878⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4556,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5474,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u109 109),Z6464,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7588 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4973 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1469 u61 61),Z5663,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2280,(R Z6796 u28 28),Z2280,Z2280⟩,Z3456⟩,⟨⟨Z683,(R Z5096 u84 84),Z683,Z683⟩,⟨(R u99 Z1793 99),Z5781,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5248,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1951,Z6056,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z7227,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4200 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5278,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7310 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z291,(R Z4660 u117 117),Z291,Z291⟩,⟨(R u57 Z1254 57),(R (R Z5524 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2188 u122 122),(R Z6568 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7654,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R Z5013 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5708,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u62 Z2358 62),Z6834,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3572⟩,⟨⟨(R u71 Z749 71),(R Z5141 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1845 99),(R (R Z5824 u109 109) u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2605,(R Z6995 u28 28),Z2605,Z2605⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨(R Z2051 u56 56),(R Z6256 u28 28),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2959 121),(R Z7358 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4916 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1352,(R (R Z5547 u93 93) u117 117),Z1352,Z1352⟩,⟨Z2242,Z6688,Z2242,Z2242⟩,⟨Z3351,(R Z7737 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5034 u109 109),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1720,(R Z5730 u109 109),Z1720,Z1720⟩,⟨(R u63 Z2404 63),Z6869,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3653⟩,⟨⟨(R u65 Z845 65),(R (R Z5170 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1863 116),Z5886,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u99 Z2658 99),Z7047,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z6404,Z2078,Z2078⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7522 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4955,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5572 u93 93),Z1390,Z1390⟩,⟨(R u12 Z2258 12),Z6748,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,Z7814,Z3427,Z3427⟩⟩,⟨⟨(R Z646 u93 93),(R Z5064 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1752,Z5759,Z1752,Z1752⟩,⟨Z2459,Z6896,Z2459,Z2459⟩,Z3712⟩,⟨⟨Z909,Z5220,Z909,Z909⟩,⟨(R (R Z1923 u109 109) u117 117),Z5996,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2731,Z7159,Z2731,Z2731⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5481 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,Z6484,Z2157,Z2157⟩,⟨(R u116 Z3117 116),(R Z7593 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4991,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1473 u61 61),(R Z5668 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2292 u76 76),Z6806,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3503⟩,⟨⟨Z696,(R (R Z5104 u84 84) u93 93),Z696,Z696⟩,⟨(R u99 Z1803 99),(R Z5791 u109 109),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u121 Z2542 121),Z6953,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨Z971,Z5256,Z971,Z971⟩,⟨Z1961,Z6080,Z1961,Z1961⟩,⟨(R u126 Z2815 126),(R Z7248 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5286 u109 109),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6197,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2936 57),Z7326,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,Z4688,Z295,Z295⟩,⟨(R u121 Z1276 121),(R Z5530 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6585,Z2212,Z2212⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z486 90),(R Z5017 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1677 1),Z5712,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2365 62),(R Z6840 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3589⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5146 u84 84),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u99 Z1849 99),(R (R Z5833 u109 109) u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2635 u52 52),Z7005,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4348,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z5423 u93 93) u109 109),Z1115,Z1115⟩,⟨(R Z2055 u56 56),Z6280,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),Z7489,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4923 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5553 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2246 12),Z6713,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3373,(R Z7743 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z561 12),Z5040,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨(R u63 Z2415 63),Z6878,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),(R (R Z5179 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5922,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7107,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4476,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1146 7),Z5459,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6428,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z7542,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4960,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5579 u93 93),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u12 Z2262 12),Z6758,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3441,Z7841,Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z5068 u84 84),Z652,Z652⟩,⟨Z1757,(R Z5766 u109 109),Z1757,Z1757⟩,⟨(R u80 Z2484 80),Z6903,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3722⟩,⟨⟨Z919,(R Z5226 u93 93),Z919,Z919⟩,⟨Z1927,Z6016,Z1927,Z1927⟩,⟨(R Z2741 u61 61),(R Z7178 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4596,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u32 32),Z5488,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2164,Z6504,Z2164,Z2164⟩,⟨(R u62 Z3193 62),Z7608,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4995,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5674,Z1553,Z1553⟩,⟨Z2304,Z6814,Z2304,Z2304⟩,Z3512⟩,⟨⟨(R u7 Z719 7),(R (R Z5108 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5797,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2560,Z6965,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5262,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,⟨(R u63 Z2836 63),(R Z7253 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4124 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29802 ok29802)
