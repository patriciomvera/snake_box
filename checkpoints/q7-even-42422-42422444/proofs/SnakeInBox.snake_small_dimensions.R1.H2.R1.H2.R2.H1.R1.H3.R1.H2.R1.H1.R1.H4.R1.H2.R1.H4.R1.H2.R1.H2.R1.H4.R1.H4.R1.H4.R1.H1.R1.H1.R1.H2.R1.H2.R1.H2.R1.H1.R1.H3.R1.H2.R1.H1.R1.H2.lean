import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 765702100767555620) (lf 90117)) (node (lf 1351717) (lf 105563585773592) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 8043681230626878980140) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 6272523563778688778248) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 79791760605869319544422404) (lf 126452897726475) (lf 111063023042622) (lf 79791760605869319544422404)) (node (lf 90673421184014633310388236) (lf 131948912214040) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436465225) (lf 981886979388653626) (lf 5436465225) (lf 5436465225)) (node (lf 132507057660081) (lf 8191264170624869285896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715081) (lf 125353654517800) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880016) (lf 1026930676673052744) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610379350219) (lf 8855491103254022799424) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1035937874518523976) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953452704) (lf 109956800512040) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 1035951066443415638) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 8191237156723686408214) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3539303) (lf 8191246171619522560036) (lf 1204359)) (node (lf 6912598055) (lf 126450682626072) (lf 6912598055) (lf 6912598055)) (node (lf 1663051) (lf 1053936877918928940) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 7674512142180183867400) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 119856096296984) (lf 1071967769371164734) (lf 1155085)) (node (lf 1062944631225090188) (lf 1080989262411497496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 8855446063959214129210) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 94567328825388) (lf 10403111059) (lf 10403111059)) (node (lf 11946721428) (lf 136349911810134) (lf 11946721428) (lf 11946721428)) (node (lf 761941) (lf 8412697192288196706376) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 909828289731313684) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 128651921014868) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 119852807929896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369543845) (lf 8634103167064992415834) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 882796790993633318) (lf 2483134469)) (node (lf 1400875) (lf 900822184887795736) (lf 1400875) (lf 1400875)) (node (lf 6241787973) (lf 9150611975841031946284) (lf 6241787973) (lf 6241787973)) (node (lf 110620845065368920025317422) (lf 6493992579054663139336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 94568470110252) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 128653330300968) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 8412616123096857378880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023655) (lf 7231844329804901122060) (lf 2023655) (lf 2023655))) (node (node (lf 84023517438318590189256710) (lf 102263910219834) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576050203) (lf 1117021360918298730) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 123151745466452) (lf 15101321423) (lf 15101321423)) (node (lf 3490073) (lf 6272586621870053474326) (lf 3490073) (lf 3490073))) (node (node (lf 53328528793625) (lf 128652189450326) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026930679425286276) (lf 1080987063388209192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 8855491123045232099428) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 6272631663363885400096) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 3187075) (lf 909820588183765034) (lf 188423)) (node (lf 8633859947400709554314) (lf 1035933474257109016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 900822185827434554) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 882806691161735176) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 136349911965816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 981886983817871418) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419007622332438) (lf 1080969471202082880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 761917) (lf 7453367388276404027404) (lf 761917) (lf 761917))) (node (node (lf 10404224882845061103626) (lf 1026926277217255488) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341807) (lf 1008908577555300392) (lf 4228341807) (lf 4228341807)) (node (lf 15101304993) (lf 1117015860944044116) (lf 15101304993) (lf 15101304993)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711))) (node (node (lf 8265006124671624773776) (lf 1035953265466703883) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007083520195) (lf 8486340038001930223660) (lf 127007083520195) (lf 127007083520195)) (node (lf 131956832239816) (lf 792721503199559712) (lf 131956832239816) (lf 131956832239816)) (node (lf 3490133) (lf 936849888300892192) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 7453277329477995986980) (lf 155659)) (node (lf 88255274378863047984037892) (lf 128653330300952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 8855337969871575646252) (lf 13490512009) (lf 13490512009)) (node (lf 1062978719843958954) (lf 7305541231908302716936) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 900799099506311300) (lf 9060024344) (lf 999906881764573252) (lf 900799099506311300)) (node (lf 97318390292645) (lf 128649974693912) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 1053944574500323386) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 128651921014824) (lf 14027071633) (lf 14027071633)) (node (lf 417811) (lf 1117002669220626504) (lf 417811) (lf 417811)) (node (lf 122610245066907) (lf 981894675970031688) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 1080973870792310856) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570601027) (lf 1026930672914726952) (lf 5570601027) (lf 5570601027)) (node (lf 15772442819) (lf 1117018059967332438) (lf 15772442819) (lf 15772442819)) (node (lf 3260721) (lf 7674755344256643710998) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3457387) (lf 828755801064947750) (lf 1335435)) (node (lf 1035923583015338118) (lf 837764092583575576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181393995) (lf 8412697176895033917484) (lf 7181393995) (lf 7181393995)) (node (lf 16175177957) (lf 7453160220494521352200) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743109) (lf 125353654517784) (lf 7674755370644922777670) (lf 95117487743109)) (node (lf 3288719399) (lf 1117019159478976536) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 8855464078357723643962) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 991349) (lf 6272568601973985820684) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 1035922479140667399) (lf 14161240211) (lf 14161240211)) (node (lf 1396149972701069334) (lf 1117012564825276506) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 123160135155868) (lf 9150566955237920948296) (lf 123160135155868) (lf 123160135155868)) (node (lf 3260687) (lf 936830091722735636) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 131950724382804) (lf 4228112407) (lf 4228112407)) (node (lf 6778560579) (lf 128649974693928) (lf 6778560579) (lf 6778560579)) (node (lf 61029808365639) (lf 8855491117547673960538) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473729) (lf 7674611231267590848538) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 58827831861283) (lf 1008908577555300376) (lf 58827831861283) (lf 58827831861283)) (node (lf 7315529741) (lf 8855491092258906521644) (lf 7315529741) (lf 7315529741)) (node (lf 132507192090855) (lf 828753600028393480) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 10470121556) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 864785696924631084) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 981890277923520576) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307161204) (lf 738667308863750156) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10604437638) (lf 1026922978950807610) (lf 10604437638) (lf 10604437638)) (node (lf 102816351084699) (lf 94563637493800) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 131948912230484) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315))) (node (node (lf 10625756950164884619280) (lf 136348770959446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 47833655337027) (lf 1053968763756265512) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175128805) (lf 9150666050922397696102) (lf 16175128805) (lf 16175128805)) (node (lf 3457357) (lf 828753601639006240) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7674755355251759988778) (lf 1237127)) (node (lf 1417261) (lf 109956800512024) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8486403096093294919738) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662171728) (lf 999900281473581064) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3288473613) (lf 105562444922920) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 1053944577855930426) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 2031840) (lf 8634058116775067467840) (lf 2031840) (lf 2031840)) (node (lf 16577847519) (lf 7674755338759085572108) (lf 16577847519) (lf 16577847519))) (node (node (lf 102815008792731) (lf 1080969472745799744) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356260913) (lf 1080966172666970152) (lf 35738356260913) (lf 35738356260913)) (node (lf 1859683) (lf 1117018059967332436) (lf 1859683) (lf 1859683)) (node (lf 3424553) (lf 7674638250666331865110) (lf 3424553) (lf 3424553))) (node (node (lf 2617548835) (lf 1080989264223535204) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 7379562415175108132908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 101166210785318) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 7453367399271520305184) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 936849888569327652) (lf 548883)) (node (lf 15369347237) (lf 102258474024984) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 1026915279752036396) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742821) (lf 6051198663690790535176) (lf 7315742821) (lf 7315742821))) (node (node (lf 106507) (lf 102263641554968) (lf 999907981276201030) (lf 106507)) (node (lf 130303739125925) (lf 1053962166686400536) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 8412697184591615311930) (lf 7584096337) (lf 7584096337)) (node (lf 1007699) (lf 6272559594774731063308) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 136348502523944) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 125354795368532) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 1053952271081701448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 9328836692) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 5772050472) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 1117021358502264918) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473719) (lf 6272613645666841002010) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7453277330577507614758) (lf 1597603)) (node (lf 26940786663461) (lf 94563771711512) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 9150566939844758159404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 128651921014808) (lf 8191291228506517274698) (lf 702640716170477700)) (node (lf 4228243499) (lf 94568469332008) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150620990736868098106) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 1053936877918584843) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1396180759831953430) (lf 1035953269090599012) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 53332690034719) (lf 8486529204579442917448) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195157) (lf 8191237155624174780436) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 119856096297046) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1026940568519524392) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219142) (lf 9150612004428334268512) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 909811792090742810) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 8191246172719034187814) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1080966172666970136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285802430476) (lf 864793388674187322) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175194319) (lf 7674593206973476683784) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433739) (lf 123155772432480) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 1026915283510263852) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 1053947873035190336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 7453232280287582666764) (lf 1007707) (lf 1007707))) (node (node (lf 18143619751945) (lf 1116994971498381370) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 1035922479140667432) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401323032608) (lf 1035947767908483156) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211553) (lf 7453223278585886048278) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954589) (lf 1117012563684425818) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 1117021358502264872) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128777) (lf 666609718516678668) (lf 16175128777) (lf 16175128777)) (node (lf 3244369) (lf 6494019613846566944800) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 891813893100847152) (lf 22541666164741)) (node (lf 59926672416811) (lf 1035937872303685656) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 102260353433658) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792527724592) (lf 7305793433487435923464) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5435957257) (lf 9060384808) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 105563585937472) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 8634085138372831739968) (lf 1794139) (lf 1794139)) (node (lf 1949918) (lf 7453160227091591118868) (lf 1949918) (lf 1949918))) (node (node (lf 120409073885339) (lf 109960491597896) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047702576) (lf 105558888153128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778806307) (lf 1117021358502264916) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 909828289865531414) (lf 3195179) (lf 3195179))) (node (node (lf 11476967587) (lf 1080990361923141643) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609002) (lf 909823889604427824) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 7674755349754201849888) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 7305793448880598712356) (lf 1138821)) (node (lf 2751782947) (lf 5771690008) (lf 2751782947) (lf 2751782947)) (node (lf 1712329) (lf 1116987273641623596) (lf 1712329) (lf 1712329)) (node (lf 925805) (lf 666607515802435592) (lf 925805) (lf 925805))) (node (node (lf 1155211) (lf 9060384792) (lf 909834881834975294) (lf 1155211)) (node (lf 130303739076749) (lf 1080987063388209176) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 9150566947541339553850) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 7231790286609372577804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 136349911810132) (lf 12013838485) (lf 12013838485)) (node (lf 6241869909) (lf 1026930672914841672) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 7453250299084138692628) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 123154631229524) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 126450682986536) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 8634085152666482901082) (lf 15369789637) (lf 15369789637)) (node (lf 3522875) (lf 828752501724708890) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 909828290939273254) (lf 1409359877)) (node (lf 1333091880732508196) (lf 1035922479140667416) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436432453) (lf 8855446056262632734764) (lf 5436432453) (lf 5436432453)) (node (lf 62129856897103) (lf 7305631303900850290696) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253969) (lf 136348770959384) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 10469687336) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 900825484228100160) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 1053968767111741542) (lf 34638710399019) (lf 34638710399019)) (node (lf 12913153249393488019486) (lf 8634112164368642523208) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277079) (lf 7674755343157132083220) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 125353654517846) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1117012562409111592) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007335) (lf 9150639026026098540640) (lf 15504007335) (lf 15504007335)) (node (lf 3293511) (lf 7674755346455666966554) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 7453277332776530870314) (lf 13221666949)) (node (lf 129205167038635) (lf 105558888153112) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 8412580091001303466042) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 828759097586614280) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 128653330538602) (lf 1695879) (lf 1695879)) (node (lf 62125695672337) (lf 1116987276057837612) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907527) (lf 1008911876090413120) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007677) (lf 909828289194442764) (lf 1007677) (lf 1007677))) (node (node (lf 1269787) (lf 105562445086784) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 900822184887795752) (lf 4362592315) (lf 4362592315)) (node (lf 15101321425) (lf 1026943867054456916) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 7453232285785140805654) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454609) (lf 1053965467167572064) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 837764094328520748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983305) (lf 909809595953266710) (lf 16711983305) (lf 16711983305)) (node (lf 3375445) (lf 101165807681568) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926082057) (lf 9060024331) (lf 7453367408067613327408) (lf 40134926082057)) (node (lf 59926403964941) (lf 123151745450008) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 1035930175722389562) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 8781532959386884407304) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940489) (lf 119855827861544) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1116998271174115392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 8634103152771341254720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 981894679258415176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288670369) (lf 1035933474257109032) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 1053962166686400598) (lf 7181459491) (lf 7181459491)) (node (lf 3326251) (lf 909809593067487254) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 1117021359777448042) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154308) (lf 8855301941074556616748) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407546245291) (lf 111058929401918) (lf 131407546245291) (lf 131407546245291)) (node (lf 3244383) (lf 7305658340891777351716) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7453250307880231714852) (lf 155653)) (node (lf 55528088969251) (lf 10469687320) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027399367) (lf 8265042159511796252716) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469458690250) (lf 6493884492663606050824) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 79791760605869320014209030) (lf 10470088728) (lf 891820490707484740) (lf 79791760605869320014209030)) (node (lf 90673421238059478307651596) (lf 136347495596056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223439) (lf 1008908577555529786) (lf 6510223439) (lf 6510223439)) (node (lf 16174948529) (lf 8781559980984648679432) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456905) (lf 126452897726504) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 1035937875927810120) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610379350171) (lf 9150639008433912496192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 1035937872303685643) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115221553312) (lf 109956934729768) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772475619) (lf 1035953265466703958) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 7453376400973216923670) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3359083) (lf 7674755351953225105444) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 128649974317080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1080958476085805100) (lf 6107553867) (lf 6107553867)) (node (lf 16175177963) (lf 828744803935240200) (lf 16175177963) (lf 16175177963))) (node (node (lf 3020038157) (lf 123154362794008) (lf 7674737355146901635140) (lf 3020038157)) (node (lf 1062946280693858444) (lf 1117018059967332376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 9150593969139103825978) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 981879286095626284) (lf 12013723795) (lf 12013723795)) (node (lf 12349374612) (lf 1008926173768187994) (lf 12349374612) (lf 12349374612)) (node (lf 15101305051) (lf 8486484168583169130568) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 936849887495585812) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 128649974677515) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 123151745466408) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 8855464095949909688410) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 6494019610548032061466) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 909818389160509478) (lf 4630618117)) (node (lf 32438747504683) (lf 102260219002904) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315529797) (lf 8634112148975479734316) (lf 7315529797) (lf 7315529797)) (node (lf 13503521126143666798638) (lf 828752500516749320) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 102265051504698) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 131951865233448) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8633977051981774651456) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7453205258689818394636) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 981886982677020730) (lf 86871553228934) (lf 86871553228934)) (node (lf 32439015923739) (lf 1117024659453182064) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321375) (lf 125351037157460) (lf 15101321375) (lf 15101321375)) (node (lf 3522841) (lf 7453178242589612261398) (lf 3522841) (lf 3522841))) (node (node (lf 35736342700049) (lf 131950455947350) (lf 35736342700049) (lf 35736342700049)) (node (lf 125357547602052) (lf 1053967664244621352) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 9150639028225121796196) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 6493992592248802672672) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 3219847) (lf 7453367404769078444074) (lf 319495)) (node (lf 8633913991695816810634) (lf 1053947873035026456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 8043681238323460374586) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 891813890416492552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 94567060045864) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 1008908581582143546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950537) (lf 1116998268757917760) (lf 16711950537) (lf 16711950537)) (node (lf 14020074998952721350716) (lf 7674728317161321299980) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10404368998033136959498) (lf 1035933476472012864) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341791) (lf 1026922976333217832) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 1035953265466703956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 828759098526138390) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079184) (lf 1053967664244621319) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127007486189767) (lf 8633913990591875072044) (lf 127007486189767) (lf 127007486189767)) (node (lf 136354878750920) (lf 101165808181280) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539285) (lf 999900283084193824) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 101166076117028) (lf 286731)) (node (lf 11611185315) (lf 131951865233432) (lf 11611185315) (lf 11611185315)) (node (lf 13490512009) (lf 94563772039212) (lf 13490512009) (lf 13490512009)) (node (lf 1071985919098699946) (lf 7453115184498247565320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 109960357789828) (lf 2684551179) (lf 1071964475802632260) (lf 109960357789828)) (node (lf 97318390292621) (lf 131948912230424) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1080966172667199546) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 128652189450280) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 10469687380) (lf 1532083) (lf 1532083)) (node (lf 122610245001371) (lf 1008916274136907848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7453223277486374420500) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682637) (lf 1117002667811340360) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1035937872303685672) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1053968763756265558) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 8191264178321450680342) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3506539) (lf 7453250308979743342630) (lf 1597579)) (node (lf 126455045701766) (lf 864785690750451736) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 8486484153190006341676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 7674521149379438624776) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293082253) (lf 126452897726488) (lf 8191264204709729747014) (lf 95118293082253)) (node (lf 4228259887) (lf 1080992560946429976) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 9150611983537613340730) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958565) (lf 6493929530858903093260) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 1396180759832051750) (lf 1026943870812586080) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1826911) (lf 8412724213885960978504) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7305793440084505690132) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 136348502523988) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 131948912230440) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 9150639022727563657306) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506497) (lf 7453277323980437848090) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 8781532975879558823974) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1026922976333217816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285802479684) (lf 9150638997438796218412) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347))) (node (node (lf 1433745) (lf 10470088790) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 900814493943660588) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 1008911876090396736) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2040055) (lf 7231862344203410636812) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 1035930175722176523) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550815914) (lf 94563771711528) (lf 12550815914) (lf 12550815914)) (node (lf 53332555735073) (lf 136347495612500) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277083) (lf 6493992586751244533782) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516225552) (lf 1035947767908483083) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56629748359235) (lf 1080990361923141672) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711999717) (lf 9150666053121420951658) (lf 16711999717) (lf 16711999717)) (node (lf 3490125) (lf 7231871362397781671968) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 3441021) (lf 8191264189316566958122) (lf 1368199)) (node (lf 26941055131685) (lf 981894675969933336) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8633977048683239768122) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662171696) (lf 1071957875511640072) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5435957261) (lf 109960223064104) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 1080966175620202554) (lf 106114751783085) (lf 106114751783085)) (node (lf 2031816) (lf 8855419045659984740416) (lf 2031816) (lf 2031816)) (node (lf 16510730462) (lf 8781559983183671934988) (lf 16510730462) (lf 16510730462))) (node (node (lf 120407194837147) (lf 1080969473014235200) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356260897) (lf 1116994970222805032) (lf 35738356260897) (lf 35738356260897)) (node (lf 6913040483) (lf 1053968763756265556) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 101165136592918) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 864785692092792876) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 936839990213214246) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 7674728328156437577760) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 1071957877390688292) (lf 548899)) (node (lf 15369281669) (lf 105557411561496) (lf 15369281669) (lf 15369281669)) (node (lf 1646789) (lf 1035922479140995116) (lf 1646789) (lf 1646789)) (node (lf 893035) (lf 6124985639985762959368) (lf 893035) (lf 893035))) (node (node (lf 221195) (lf 102263909990424) (lf 1071965575314260038) (lf 221195)) (node (lf 97318390243469) (lf 1080983764853276696) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 8486484160886587736122) (lf 7583965201) (lf 7583965201)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 136348770959400) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 126454307012692) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 1080973869248577608) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 7305658332095684329492) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 119855827861588) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 119852807913512) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426148) (lf 1117024657037197398) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522871) (lf 7453205266386399789082) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 101166210334758) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 981879282806915096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 8412724198492798189612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856929895) (lf 6493974564656153624584) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774698310208405636) (lf 131950455947288) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 102265050841128) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8855491099955487916090) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 7674521151578461880332) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 1053936880133685292) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 1053967667600113764) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 8634103157169387765832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7453376399873705295892) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 123154362794070) (lf 14966595743) (lf 14966595743)) (node (lf 6778691653) (lf 1035947767908483112) (lf 6778691653) (lf 6778691653)) (node (lf 13208400242012121219110) (lf 8855473106447699329120) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 7453367395972985421850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 7674755353052736733222) (lf 11074117765)) (node (lf 102816082665643) (lf 1116994970222805016) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 864793388808405050) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6494019600652427411464) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695883) (lf 125354795655268) (lf 1695883) (lf 1695883)) (node (lf 26941055115281) (lf 1035922482765021228) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308438262509764628) (lf 1080969471202066496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007675) (lf 7453250294686092181516) (lf 1007675) (lf 1007675))) (node (node (lf 1261025489527685140) (lf 900825487650652224) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362575931) (lf 1053936877918584872) (lf 4362575931) (lf 4362575931)) (node (lf 15101321437) (lf 1053962166686400596) (lf 15101321437) (lf 15101321437)) (node (lf 3244321) (lf 6494001593950499291158) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454623) (lf 1026943869403299936) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834057990211) (lf 1117024657037197352) (lf 47834057990211) (lf 47834057990211)) (node (lf 16711999689) (lf 666609718919331852) (lf 16711999689) (lf 16711999689)) (node (lf 3293521) (lf 7453250305681208459296) (lf 3293521) (lf 3293521)))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 909828291610361904) (lf 40134925950981)) (node (lf 33538124898341) (lf 1053952271081603096) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 981886979388637242) (lf 14966972619) (lf 14966972619)) (node (lf 16175194349) (lf 7453367386077380771848) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288604689) (lf 9328820264) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1026926278626541632) (lf 132504104607917) (lf 132504104607917)) (node (lf 51133398278171) (lf 8855446067257749012544) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 7674521155976508391444) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 109960223178824) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047702560) (lf 981890277923356712) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181492323) (lf 1117024657037197396) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 936849887629803542) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 1080990363735162982) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 8412580083304722071596) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261412394) (lf 936845487368699952) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 6272640672762163413028) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 7453367401470543560740) (lf 1204357)) (node (lf 3154452519) (lf 119852807553048) (lf 3154452519) (lf 3154452519)) (node (lf 14027399305) (lf 981879282807259180) (lf 14027399305) (lf 14027399305)) (node (lf 7584194605) (lf 7231790284410349322248) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269899) (lf 9328820248) (lf 909835981346619454) (lf 1269899)) (node (lf 792728653582860428) (lf 1117015860944044056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573321) (lf 8412724206189379584058) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 94567060373548) (lf 10403094675) (lf 10403094675)) (node (lf 12416491669) (lf 119857237147734) (lf 12416491669) (lf 12416491669)) (node (lf 761947) (lf 1035937872303800392) (lf 761947) (lf 761947)) (node (lf 3195149) (lf 7305703368091958116372) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 125353386082388) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 128649974677544) (lf 15235342531) (lf 15235342531)) (node (lf 15369789605) (lf 8855446081551400173658) (lf 15369789605) (lf 15369789605)) (node (lf 3211583) (lf 7453223280784909303834) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 936849888703545382) (lf 2483101701)) (node (lf 1333088032240467976) (lf 1053936877918584856) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436432397) (lf 9150593961442522431532) (lf 5436432397) (lf 5436432397)) (node (lf 62129856897071) (lf 7453205256490795139080) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385041) (lf 10470088744) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 119857237147688) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 900825484362317888) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 6493947545257412608012) (lf 974935) (lf 974935))) (node (node (lf 1677910035) (lf 102260219002887) (lf 1677910035) (lf 1677910035)) (node (lf 34638710399003) (lf 1080990364876013670) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913148743045081579550) (lf 8855473093253559795784) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293463) (lf 8191264177221939052564) (lf 3293463) (lf 3293463))) (node (node (lf 999887088878043286) (lf 126452897726550) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125357748953282) (lf 1026943867054456872) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577847527) (lf 9150666047623862812768) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 8191264180520473935898) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 882806693443436586) (lf 13221798021)) (node (lf 129205167055019) (lf 981890277923356696) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 8633941019886220738618) (lf 7449747535) (lf 7449747535)) (node (lf 16040943823) (lf 7231916385199915925512) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 128653330571370) (lf 1433759) (lf 1433759)) (node (lf 35737416572945) (lf 864793393506025530) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 1026926274868330560) (lf 52232641372183) (lf 52232641372183)) (node (lf 958525) (lf 936849886958714892) (lf 958525) (lf 958525))) (node (node (lf 32437673615379) (lf 105562176667712) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244527) (lf 102260219002920) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321377) (lf 1035951066443415636) (lf 15101321377) (lf 15101321377)) (node (lf 3162407) (lf 7674593214670058078230) (lf 3162407) (lf 3162407))) (node (node (lf 864779649745649808) (lf 1080987064931844192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 837764094462738476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081609) (lf 909809596355919894) (lf 16712081609) (lf 16712081609)) (node (lf 3391829) (lf 882806692772347936) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79790579942186610048679940) (lf 102263909990407) (lf 7674737344151785357360) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 125351037141016) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1053944574500307002) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 7453376393276635529224) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 123154362794024) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880044) (lf 109961632448584) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 104576584825608357357895706) (lf 8855464081656258527296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 828750302298767380) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 1008916276754251848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115221553312) (lf 1053947873035026472) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504023779) (lf 1080983764853276758) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 7305793441184017317910) (lf 3375405) (lf 3375405))) (node (node (lf 12013887651) (lf 1117024658312331376) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 9150449846254446313516) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130307900137643) (lf 936856482887630916) (lf 130307900137643) (lf 130307900137643)) (node (lf 3277151) (lf 7453232293481722200100) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 828759099465662500) (lf 286725)) (node (lf 55528357437477) (lf 125354795368472) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 8412616112101741101100) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469458690218) (lf 828739306377019400) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 79174032212100) (lf 10470121496) (lf 909834889216999492) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 123151745466392) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965263) (lf 1026922976333447226) (lf 7583965263) (lf 7583965263)) (node (lf 1085498367919390896) (lf 8191291192222633558024) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940553) (lf 126450682626059) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1053952274437324872) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 9150666030031676768320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230805) (lf 1053952273028038728) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 981894675969933352) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1053967664244621398) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 7674737329858134196246) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3391851) (lf 8191291207615796346916) (lf 1597575)) (node (lf 127005338427555) (lf 131948911853592) (lf 127005338427555) (lf 127005338427555)) (node (lf 7181295691) (lf 1116987273641639980) (lf 7181295691) (lf 7181295691)) (node (lf 15906726117) (lf 7231799291609604079624) (lf 15906726117) (lf 15906726117))) (node (node (lf 3020005381) (lf 123154631229464) (lf 8191246189211708604484) (lf 3020005381)) (node (lf 1433647) (lf 1053968763756265496) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 8486529196882861523002) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1728691) (lf 5682272791614206427148) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1008900883591462956) (lf 14161207443) (lf 14161207443)) (node (lf 4228276247) (lf 1026940572277702746) (lf 4228276247) (lf 4228276247)) (node (lf 14832853149) (lf 8634058121173113978952) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 128652189450324) (lf 4228112411) (lf 4228112411)) (node (lf 4899512387) (lf 125351037157416) (lf 4899512387) (lf 4899512387)) (node (lf 1062975421309026468) (lf 9150612001129799385178) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 765696603209416730) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 32438613270563) (lf 102260353220632) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436383245) (lf 8855473077860397006892) (lf 5436383245) (lf 5436383245)) (node (lf 13503521126143398363182) (lf 7453223270889304653832) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187979) (lf 109961632866376) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 136349911810088) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8855337980866691924032) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161204) (lf 6272631652368769122316) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86871553228934) (lf 1008908580172857402) (lf 86871553228934) (lf 86871553228934)) (node (lf 94905178124558541550665770) (lf 837764092583575592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008928926708908190) (lf 126450683002964) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 828750302432985110) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 131950724382806) (lf 53330676293657) (lf 53330676293657)) (node (lf 125357748953220) (lf 1080989262411497512) (lf 125357748953220) (lf 125357748953220)) (node (lf 15503777959) (lf 9150666049822886068324) (lf 15503777959) (lf 15503777959)) (node (lf 3375437) (lf 7453223284083444187168) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 3375485) (lf 7674728333653995716650) (lf 581639)) (node (lf 8633913990596238000266) (lf 1080969471201902616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8265042167208377647162) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 909828288926007304) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 102263909990440) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 1026922980091658298) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16644833480) (lf 8265123235300205346880) (lf 16644833480) (lf 16644833480)) (node (lf 1941725) (lf 7453376395475658784780) (lf 1941725) (lf 1941725))) (node (node (lf 10404369013426501148682) (lf 1035933476740448320) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11732417495893935505438) (lf 1035930175722176552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101206689) (lf 1053967664244621396) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 7231916392896497319958) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453062800) (lf 1053967664244621323) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927851487757353094) (lf 8855274919476792344620) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355549855944) (lf 792724801734443046) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359063) (lf 909815090625626144) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 882806693040783396) (lf 548875)) (node (lf 15369281699) (lf 136349911810072) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 981879282807242796) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7674476113383164837896) (lf 1941613) (lf 1941613))) (node (node (lf 109960827576454) (lf 9328459800) (lf 909835988728627270) (lf 109960827576454)) (node (lf 130304007577771) (lf 136347495612440) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 1116994970223034426) (lf 6510223433) (lf 6510223433)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 131950455947304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466531) (lf 119857237147732) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 1026930672914825288) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 1117002668079775816) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 1053952271081603112) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 1080990361923141718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 8781559988681230073878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3162479) (lf 828759099599880230) (lf 1335443)) (node (lf 126455515504774) (lf 900814488306286616) (lf 126455515504774) (lf 126455515504774)) (node (lf 129207314768067) (lf 8634058105779951190060) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 7453178234893030866952) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 126453166161944) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 7449485359) (lf 1117021358502264856) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 8634112156672061128762) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958549) (lf 828744804203675660) (lf 958549) (lf 958549))) (node (node (lf 46730922074131) (lf 1053936877918584839) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396180759832051734) (lf 1080987066341130336) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 53332690034775) (lf 8634085142770878251080) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 7453367392674450538516) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 136348770959444) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 136347495612456) (lf 5704851525) (lf 5704851525)) (node (lf 65428391780391) (lf 9150666044325327929434) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522881) (lf 882806692369694746) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 7453376409769309945894) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1035930175722176536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802479628) (lf 9150666019036560490540) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192090799) (lf 7305658325498614562824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 10470121558) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 94568469659692) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879316) (lf 1026926274868314176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039993) (lf 7453223273088327909388) (lf 2039993) (lf 2039993))) (node (node (lf 13745439023113) (lf 1035930178205564986) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550815898) (lf 981879282806915112) (lf 12550815898) (lf 12550815898)) (node (lf 1585320401457348688) (lf 1008926169741606996) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293467) (lf 828752501456273430) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919787536) (lf 1053962168632688730) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47834058006599) (lf 1117019159478976552) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023753) (lf 909801899371872264) (lf 15504023753) (lf 15504023753)) (node (lf 3539277) (lf 7453232291282698944544) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 3473789) (lf 101166881423408) (lf 1630343)) (node (lf 33538393350187) (lf 1008916274136809496) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 8855337977568157040698) (lf 14966989007) (lf 14966989007)) (node (lf 13577312605488510795824) (lf 882780298319216648) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731785) (lf 109955994943499) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 1116994972639232058) (lf 132503030849709) (lf 132503030849709)) (node (lf 16644833480) (lf 9150566950839874437184) (lf 16644833480) (lf 16644833480)) (node (lf 2015470) (lf 828744804740546580) (lf 2015470) (lf 2015470))) (node (node (lf 102814874558611) (lf 1116998269764829248) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 900825483422728232) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 1117019159478976596) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 882806692101259286) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 1053968763756265483) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 864785692227010604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 101166881873968) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 8191237162221244547104) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 882795691482005540) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 109955994943512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 1053936877918912556) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 6493920521460625080328) (lf 7315742765) (lf 7315742765))) (node (node (lf 352267) (lf 105562176487448) (lf 936859785516154954) (lf 352267)) (node (lf 130304007577765) (lf 1026943867054456856) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 8634058113476532584506) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 828743704692031500) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 837764098019508268) (lf 1812127763) (lf 1812127763)) (node (lf 12416606373) (lf 128653330301012) (lf 12416606373) (lf 12416606373)) (node (lf 1810525) (lf 1117002666804412488) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7453232284685629177876) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 119856096297044) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 123151745450024) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076771388835266596) (lf 8412724223781565628506) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3342703) (lf 882806693175001126) (lf 1089541)) (node (lf 26940786663433) (lf 1008900880973791256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 8486511174787770613804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929871) (lf 828750301493461000) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 774704907278172292) (lf 131950724382744) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243495) (lf 109961632350248) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 9150639005135377612858) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 6051225687487578062860) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 1080958477897957420) (lf 10537312389) (lf 10537312389)) (node (lf 16644571321) (lf 1080989265364385892) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 8855464086054305038408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 7674737328758622568468) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 123154631229526) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1053962166686400552) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911075) (lf 9150621011627589025888) (lf 16040911075) (lf 16040911075)) (node (lf 3227975) (lf 7674728324857902694426) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 8191264187117543702566) (lf 13221601413)) (node (lf 102815948431523) (lf 900825483422728216) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 8043645209526441345082) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 7231889363602151653384) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302663) (lf 125354795688036) (lf 1302663) (lf 1302663)) (node (lf 62125695672361) (lf 1053936881274535980) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 1116998268757901376) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007725) (lf 792710504392294412) (lf 1007725) (lf 1007725))) (node (node (lf 1261021641035644936) (lf 900825483422728203) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094124077) (lf 1080958476085461032) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212113) (lf 1080983764853276756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 1035951068658057312) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151012419) (lf 7084387488397454164012) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712081637) (lf 101165137092630) (lf 16712081637) (lf 16712081637)) (node (lf 3342673) (lf 828759099197227040) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541666230281) (lf 9059893259) (lf 936849889374634032) (lf 22541666230281)) (node (lf 24741897609229) (lf 1080973869248479256) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1008908577555513402) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 7674728314962298044424) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436088337) (lf 9060401192) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 1053947876390813760) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 9150593972437638709312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 8191029990041315360788) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 981894675969933319) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 1008911876090232872) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 1026940568519524438) (lf 6913024067) (lf 6913024067)) (node (lf 3260715) (lf 999900282413105174) (lf 3260715) (lf 3260715))) (node (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 8486367059599694495788) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 107764488560708) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 828753601907441700) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 7674728330355460833316) (lf 1335429)) (node (lf 6912548903) (lf 123151745089560) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 1008900880974135340) (lf 14027399305) (lf 14027399305)) (node (lf 893029) (lf 7305577260705321746440) (lf 893029) (lf 893029))) (node (node (lf 1400971) (lf 9060401176) (lf 936859778536783934) (lf 1400971)) (node (lf 1062946280693907620) (lf 1035953265466703896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 8486511182484352008250) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 94567328809004) (lf 12013707411) (lf 12013707411)) (node (lf 12349489316) (lf 125354795368534) (lf 12349489316) (lf 12349489316)) (node (lf 6510321749) (lf 1053952271081717832) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7453277320681902964756) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 126452897726548) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 131948912214056) (lf 14161633475) (lf 14161633475)) (node (lf 15906676933) (lf 9150593986731289870426) (lf 15906676933) (lf 15906676933)) (node (lf 3277119) (lf 6272640667264605274138) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 999900283486847014) (lf 4630585349)) (node (lf 1333091880732508168) (lf 1080958476085461016) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7315480645) (lf 8634103141776224976940) (lf 7315480645) (lf 7315480645)) (node (lf 61030076833871) (lf 7674566185375712411656) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 10470121512) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 125354795368488) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8043681241621995257920) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 693631312589963276) (lf 2040055) (lf 2040055))) (node (node (lf 2080579607) (lf 102263910203450) (lf 2080579607) (lf 2080579607)) (node (lf 33539064422427) (lf 1117019161895043174) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321435) (lf 9150639012831959007304) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 8781559987581718446100) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 126450683002891) (lf 1318945) (lf 1318945)) (node (lf 109964384813188) (lf 1035951066443415592) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911047) (lf 8634112179761805312100) (lf 16040911047) (lf 16040911047)) (node (lf 3408201) (lf 8781559990880253329434) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 3506553) (lf 909828291207708714) (lf 1105927)) (node (lf 129205167022243) (lf 1008911876090232856) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 9150449853951027707962) (lf 5302214727) (lf 5302214727)) (node (lf 16040943791) (lf 7674638242969750470664) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 131951865454704) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 900822190525055034) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672326) (lf 1035933474257289280) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 893021) (lf 999900281742016524) (lf 893021) (lf 893021))) (node (node (lf 50031738740763) (lf 981890280943468608) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 102260353220648) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025113761) (lf 1053965465221333076) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 6494019608349008805910) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821505680) (lf 1117015861950873696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 8264979109117012951084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664420122824) (lf 909811794976522266) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3424597) (lf 891813892027105312) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 9060401163) (lf 7674755358550294872112) (lf 79791760533807327459983364)) (node (lf 33538393350157) (lf 126450682986520) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1080966172667183162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177937) (lf 7674737322161552801800) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456909) (lf 123154631229480) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 109961632464968) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 104576584816600607743361050) (lf 9150611986836148224064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 7305631310497920057364) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1026930675263766600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953518256) (lf 1080969471201902632) (lf 12953518256) (lf 12953518256)) (node (lf 15772459235) (lf 1117012562409111638) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 7453367393773962166294) (lf 3391789) (lf 3391789))) (node (node (lf 15235113123) (lf 10469310488) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 900814489111822380) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 5460866824533992112136) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 792723698531827748) (lf 548869)) (node (lf 55528088969221) (lf 126454307012632) (lf 55528088969221) (lf 55528088969221)) (node (lf 1646791) (lf 8633977040986658373676) (lf 1646791) (lf 1646791)) (node (lf 1071986469458493610) (lf 7231754255613330292744) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 900799099506311300) (lf 2684551175) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 125351037157400) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412361) (lf 1035930175722405946) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007735) (lf 5534689831825006821388) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 126453166161960) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 1080973872201597000) (lf 483379) (lf 483379)) (node (lf 122610245066955) (lf 109956934828104) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 88521223348365) (lf 1053952273296474184) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1008916274136809512) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1080989262411497558) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 8191246163922941165590) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3441003) (lf 6494019617145101828134) (lf 1204363)) (node (lf 95668720124038) (lf 136347495235608) (lf 95668720124038) (lf 95668720124038)) (node (lf 7181262915) (lf 8265123224305089069100) (lf 7181262915) (lf 7181262915)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 125353386082328) (lf 8191291225207982391364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 1080990361923141656) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8634103149472806371386) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 135255098540210) (lf 6051207673089068548108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 1008900883859898412) (lf 12013756563) (lf 12013756563)) (node (lf 4228177943) (lf 1080983767806247002) (lf 4228177943) (lf 4228177943)) (node (lf 15101304989) (lf 8855419050058031251528) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 909808493555859476) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 131950455947348) (lf 6375596059) (lf 6375596059)) (node (lf 5704818755) (lf 126450683002920) (lf 5704818755) (lf 5704818755)) (node (lf 1892455) (lf 9150621008329054142554) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7453250302382673575962) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 7453367402570055188518) (lf 4630814725)) (node (lf 58827831877675) (lf 981886979388424216) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241787917) (lf 9150620983040286703660) (lf 6241787917) (lf 6241787917)) (node (lf 13503516619794991923246) (lf 6272640657369000624136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 109961632899144) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 837764099160358956) (lf 1450033) (lf 1450033)) (node (lf 119860928987282) (lf 105558888316992) (lf 119860928987282) (lf 119860928987282)) (node (lf 206716307161204) (lf 828752500785184780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134634630) (lf 1008908580441292858) (lf 10134634630) (lf 10134634630)) (node (lf 94905178124558541550665754) (lf 900814488306286632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 128649974693972) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 7453205264187376533526) (lf 3195163) (lf 3195163))) (node (node (lf 10625612834976808763408) (lf 136348502523990) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 43435608825923) (lf 1117018059967332392) (lf 43435608825923) (lf 43435608825923)) (node (lf 9076870067985174806694) (lf 9150639029324633423974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 6494001599448057430048) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122439) (lf 3391869) (lf 7674737340853250474026) (lf 1122439)) (node (lf 8633913991695749628042) (lf 1116998268757737496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8412616119798322495546) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 936849886690279432) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 105562176487464) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 1035930179346415674) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1835208) (lf 8412697187890150195264) (lf 1835208) (lf 1835208)) (node (lf 1933532) (lf 7674737324360576057356) (lf 1933532) (lf 1933532))) (node (node (lf 85232590957989897410068490) (lf 1053947874981527616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1053944574500093992) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 1080989262411497556) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408169) (lf 7453277321781414592534) (lf 3408169) (lf 3408169))) (node (node (lf 1335331) (lf 1053967666459263076) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 9150422824656682041388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355549839560) (lf 792724802137096230) (lf 136355549839560) (lf 136355549839560)) (node (lf 3408215) (lf 7305793446681575456800) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 909828290805055524) (lf 286739)) (node (lf 11611185285) (lf 94560953106456) (lf 11611185285) (lf 11611185285)) (node (lf 14027399365) (lf 1008900880974118956) (lf 14027399365) (lf 14027399365)) (node (lf 7584194667) (lf 5534689829625983565832) (lf 7584194667) (lf 7584194667))) (node (node (lf 1138699) (lf 94567328481304) (lf 936857586492899398) (lf 1138699)) (node (lf 95119232770189) (lf 1026940568519524376) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965257) (lf 8265123232001670463546) (lf 7583965257) (lf 7583965257)) (node (lf 1007715) (lf 6124985642184786214924) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 131950724382760) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 123155772080212) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 1035937872303784008) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 9060401236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 1080973869248479272) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1117019159478976598) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8191291199919214952470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3244399) (lf 7305703377987562766374) (lf 1597587)) (node (lf 1035923583015338118) (lf 94563637493784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 8855419034664868462636) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080994218402152620) (lf 6051252706886319079432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6346382602072256233604) (lf 128649974185991) (lf 8781587036667273412678) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1117024657037197336) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 8855473085556978401338) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023543) (lf 7231799293808627335180) (lf 2023543) (lf 2023543))) (node (node (lf 1243006692703223812) (lf 1053936879865249836) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1396180759026647062) (lf 1117015863360159840) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332690034767) (lf 8855446071655795523656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 7674728321559367811092) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 119855827861590) (lf 10805829787) (lf 10805829787)) (node (lf 6778593349) (lf 1008926169741606952) (lf 6778593349) (lf 6778593349)) (node (lf 61029808136231) (lf 8486529217773582450784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 909828290133966874) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 7674737338654227218470) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1053944574500093976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124504285399777292) (lf 7379562422871689527354) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16175194343) (lf 7453232278088559411208) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302667) (lf 119857237549146) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 981879287236476972) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 1035933474257272896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007723) (lf 828753600296828940) (lf 1007723) (lf 1007723))) (node (node (lf 18143619768329) (lf 1080966174479351866) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550750362) (lf 1008900880973791272) (lf 12550750362) (lf 12550750362)) (node (lf 1585320401457348640) (lf 1026940568519524436) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178785) (lf 7231862349700968775702) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910173) (lf 1117012563415990362) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 1080992560946429992) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081639) (lf 909801899774525448) (lf 16712081639) (lf 16712081639)) (node (lf 3178833) (lf 7674593220167616217120) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 3506557) (lf 882806693846089776) (lf 1122313)) (node (lf 26941055131661) (lf 1026930672914726936) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 9150485882748046737466) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 909801896486092808) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 109960491499560) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 900825489059938368) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644833480) (lf 8486511185782886891584) (lf 16644833480) (lf 16644833480)) (node (lf 2015454) (lf 7305586274501646270484) (lf 2015454) (lf 2015454))) (node (node (lf 120407060603027) (lf 109960223162440) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221944865) (lf 105558753935400) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806339) (lf 1080992560946430036) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 891813891356016662) (lf 3162411) (lf 3162411))) (node (node (lf 11208532131) (lf 1080990363466727526) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8043645201829859950636) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609034) (lf 101166881923120) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 7674737335355692335136) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 909817289648881700) (lf 1106053)) (node (lf 1368103) (lf 5637472280) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1080958476085788716) (lf 13490495625) (lf 13490495625)) (node (lf 7584194661) (lf 828743704423596040) (lf 7584194661) (lf 7584194661))) (node (node (lf 614411) (lf 109960223064088) (lf 999913478834339920) (lf 614411)) (node (lf 130304007577741) (lf 1035951066443415576) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 8855419042361449857082) (lf 62128917192721) (lf 62128917192721)) (node (lf 811059) (lf 666609714825691148) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 864785695515344940) (lf 5570256915) (lf 5570256915)) (node (lf 12416606357) (lf 131951865233492) (lf 12416606357) (lf 12416606357)) (node (lf 6510321755) (lf 981894675970048072) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 7674593213570546450452) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489035404) (lf 123154362794068) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 125351037141032) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382180388) (lf 8486511200076538052698) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3375473) (lf 891813892429758502) (lf 872488965)) (node (lf 26940786647049) (lf 1026915279751708696) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 8634085127377715462188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929839) (lf 7231844327605877866504) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 139275) (lf 136348502523928) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 10469670952) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 9150666026733141884986) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 1116987274648551468) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1117018062383415396) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 9150611991234194735176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 8191246162823429537812) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 125353386082390) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1080983764853276712) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007367) (lf 8855491120846208843872) (lf 15504007367) (lf 15504007367)) (node (lf 3260743) (lf 7453376403172240179226) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 8191291208715307974694) (lf 11074183301)) (node (lf 129204227498147) (lf 105558753935384) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8265006138411358617658) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 7453250292487068925960) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 126454307012619) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 1080958479038808108) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 981890277923536960) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007709) (lf 882806691430170636) (lf 1007709) (lf 1007709))) (node (node (lf 1261025489527685128) (lf 105562176651328) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4362575917) (lf 1116987273641295912) (lf 4362575917) (lf 4362575917)) (node (lf 123710025212065) (lf 1117012562409111636) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326241) (lf 7231871356900223533078) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454621) (lf 1035951066443415563) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687948871) (lf 7379535393577343860780) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175112393) (lf 882787998591647766) (lf 16175112393) (lf 16175112393)) (node (lf 3342675) (lf 7453277327278972731424) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926016521) (lf 10470121479) (lf 909823886718648368) (lf 40134926016521)) (node (lf 33538124898317) (lf 119852807913496) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966972615) (lf 1026922976333430842) (lf 14966972615) (lf 14966972615)) (node (lf 16175194321) (lf 8191237149027105013768) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436219409) (lf 9328836648) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 1080969474155085888) (lf 132504104607889) (lf 132504104607889)) (node (lf 104576584825608357357961290) (lf 8486529200181396406336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 981894675969933323) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 1026926274868150312) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181459523) (lf 1035947767908483158) (lf 7181459523) (lf 7181459523)) (node (lf 3309867) (lf 1071957876451164182) (lf 3309867) (lf 3309867))) (node (node (lf 11476983971) (lf 1080992562758418538) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 8633941012189639344172) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245323) (lf 111058526748734) (lf 131407546245323) (lf 131407546245323)) (node (lf 3162463) (lf 7231871364596804927524) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 7674737337554715590692) (lf 1597573)) (node (lf 6912532515) (lf 125351036780568) (lf 6912532515) (lf 6912532515)) (node (lf 1646729) (lf 1035922479141011500) (lf 1646729) (lf 1646729)) (node (lf 7315693613) (lf 7453151213295266594824) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 119855827861528) (lf 999910174259494974) (lf 1663115)) (node (lf 1062946280693907596) (lf 1053967664244621336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 8634085135074296856634) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 94567060389932) (lf 14161191059) (lf 14161191059)) (node (lf 12349489300) (lf 131951865233494) (lf 12349489300) (lf 12349489300)) (node (lf 794717) (lf 1080973869248593992) (lf 794717) (lf 794717)) (node (lf 3260685) (lf 882806691967041556) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 126450682986507) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 136347495596072) (lf 15235375299) (lf 15235375299)) (node (lf 15906676901) (lf 8486529214475047567450) (lf 15906676901) (lf 15906676901)) (node (lf 3326271) (lf 828753601236353050) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1071957877524906022) (lf 1409392645)) (node (lf 1333091880732491784) (lf 864793387331960856) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5033730061) (lf 8855464070661142249516) (lf 5033730061) (lf 5033730061)) (node (lf 61030076833839) (lf 6272631650169745866760) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385055) (lf 94568470077484) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 126454307012648) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 8265042170506912530496) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 7453178237092054122508) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 102263641784378) (lf 5838675991) (lf 5838675991)) (node (lf 34638576115755) (lf 1080992563899269226) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025195679) (lf 119852807929940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408153) (lf 8191291198819703324692) (lf 3408153) (lf 3408153))) (node (node (lf 35736342749209) (lf 126453166162006) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026930679425286276) (lf 1053965465221333032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 9150621013826612281444) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 6125057710773940551712) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 3539321) (lf 936849888971980842) (lf 73735)) (node (lf 6862972516324592599178) (lf 1026926274868150296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 900822185693216826) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 101164197068808) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 136349911933048) (lf 1695919) (lf 1695919)) (node (lf 62125695639569) (lf 102265051054138) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248672278) (lf 1053947873035206720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 892989) (lf 909804095509348364) (lf 892989) (lf 892989))) (node (node (lf 50031738707987) (lf 1008911878707740736) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592287) (lf 981886979388424232) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1080987063388209236) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 828755799991205910) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079196) (lf 1117015862219309152) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821735768159698950) (lf 8412553061706957799468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549855972) (lf 909811795379175450) (lf 136355549855972) (lf 136355549855972)) (node (lf 3473749) (lf 909828290536620064) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 123154362793995) (lf 108863999754302) (lf 79791760605864921497911300)) (node (lf 90673421238059478307651620) (lf 128649974677528) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 1116994970223018042) (lf 1712209) (lf 1712209)) (node (lf 16175177905) (lf 7674755336560062316552) (lf 16175177905) (lf 16175177905))) (node (node (lf 14026940557) (lf 125353386082344) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 981894680399265864) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 104576584825607806998102042) (lf 9150620994035402981440) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326211) (lf 7453205263087864905748) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397525) (lf 1026930675532202056) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953518240) (lf 1116998268757737512) (lf 12953518240) (lf 12953518240)) (node (lf 15369789635) (lf 1026943867054456918) (lf 15369789635) (lf 15369789635)) (node (lf 3457325) (lf 7674728322658879438870) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 102265050841112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 900814489246040108) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 6051162634893771505672) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342687) (lf 828755800930730020) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p32873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a90fc093056a0c9c7b38e291ec23ac4077834103da00dc13791b704a1487634e86eea43740e41938f708f871e843e15113809a444a90cc8610e89485e04880e904f6485602080a6a427026c0db9206a33f467c12850d3813a434a908c5d10111483e07b84590185483602490f28e531ca4061520b809a43ca904c10b08d60382903c10b08da038289cc143003644e2902c36d038d480e3d8870c8dfb017c04b86fd23dd480603584050b8a0faa8f5c38b23d547fe08591fd813a0aec0704433813e10ca391c05f01861c8c430870d00fe00148a351fb85ea03828b7c0c322de050221bc09f086d47e603582bd01c147de128800f02c147d60668300a3e746543b951ef88aa017c1c591eea3e3017c8f7c3f507b51c9e0618727232a01fa396c72d018547b602f814f028147ae2f5842aa3d30d640e350e78a92439a37dc05f0df5479e39180c2a28f451c111484790d2211c34c51e58d060c028f1c38f0779478602f8233007601ea8efd1950f0d0f961c783e4a3bb0db417451db8a9212628ecc36706011e76418879ca3af1a0c17e51578186455c0e651d58d060c0a8aec0150186457437b51d38ffa1dda8e8c069037205123ddc7a10f75473e33c83008ec71d8c06151cd8e4a030a8e5c34122bf030c8af8160a1cf030c24c90e70e45472601c805f01da01f48d1d1a3025d471e3d38376a38b465c0e351c380be0394053807d0e3b465438e424b8682092a8e0c517097614b427c513d80d644f28dfc095049546f611c876b10b546ee1ab82d106ed1e5e4348796a37320c43ba51b7814e46d63bb87fd0e4102be04c80fd052602ba3d3c8570f4d46ce1008320a3630af411346c78d8e46be371885510d2219a3b5c83f0ed546b606480d522e91b2635484b50a321b22383c7070fc144f615e913c8fdf21a43f751ab880a12a28d4c2dd06e1215e42c88568e571cac061510f82560c7a3edc8690fb51e563b7910f05c51c2e1b8870b0f29469e0eb8380a34b03ec89f51a38e62218c38751a1849a467e061915d0ee14676430876ea33703e40425111809a44428ccc8510ebd465e3a9919590a21c428c6c063046a46328c9c8730f294646084918f8aca078a8c6c03900f51c6e431871aa287450c17250d58d321b8c86a8844a3171c8c3b780c302ba09428c4c593229b1a648a6880c815f014c0575187812a018c0f6917b049a1d748c2c8630ee1460e0eb8382a2d7018c8bd47638e46218438c470181d209ec17246fd8f76030c380872c8deb1d6c3b186f50dfa1c343dc916a8f6b1c9c06146fb81861c8c39386f50df61c343da916ba2d601fa8c0c0c307b61c9c8bfc8510f6945f63ad917b83da088a8bcc38b09b60f7a877c04d21dd45b68b680c2a2ef029c171871b10c61e128bac04b010945ce04f846901c145c64288736a2df1cdc4288726a2db1cac173878b8dfa1e2a8b5c00707b544fe04c8187227d1cd64308734a28301ec06191410e1945a6418874aa2cf0ff41df516586ce071a8b1c8610eb5458643187468f6321843d8515f8e8e45764318724a2b71d3c0e4515981e6071c0619157a2821d3a0bcc09b02f1455608c8142a2a7071c8a8c12f0ea2453e4318730a29b21cc422514b8dfa1d8a8a4c049010920964348824a28f1d8c06186fd0e554516171914381861e0c8a0c8610e4544fe02880aea27b07bc113483d80ce022a382c705107944ee0278086a2730404042417d813605f23c9c64f0dd91c263848792a26f085c19546c9899a1f8436487078e0e217289ac6b10d89449e89387948e07215c38187a706e11e8e37083728e171c2c3d1513386e60cb4898c7a30f1b21cc3c6512f827e0cb2424c8490d311f7642c87dca25b1af4376512b8a82448a3a0c7070e8144a63ec87ed90e61fb2893c87310a5137626e87d90fcb21cc3f25125869a0d3c1888260a2470bdc17780e0a24307f41618260a23f1aec88ec13f09bd446e1608260a2331b142a684af90ae216440244a5894a033425751178d5a12cc2655115803600bc1de511380ce040c042511180ce107c04550e3872e438a887c8610f05443623b81b90a89442e06680dd03b9442603683e48e7320c439c45b78b6e1704353510786160c72882c0d301b200ca881c61722031aac2cb90ff8dc6204442c886a83e707cc0fa86a6a1fb01b423883e4a1f71b3427750ed80ce042487650f9820206c40ed50f7823e131a87ac46d03661512879c10121e3019c04247f7820243aa0f2c8610fed077e0f280c903bd43be03390ed883a02220f0c30101b60782875c067082e0222874c10706f20c02873c8610f9d439635e86c10bb9438e04f8471085d43862b186e68aab15543734557836607742ab86e6a1bf027c1c890de882311ac03683fd071e0f9a043c067020a104404350df88d210ba86ec6e306e2219c43487a4a1b7084c1068032a1b3146c36884290c26435e27b86e30fda43564398864a1a70b0c13150d18da2184c21485f2a19f1aa43638593219b2154407c869101d432e368851b085213f224dc49b093e0382864c6a90d661b22863c12902ed431635490c38d6a1b22860caf706a62baa85fccd306ae305a85ec615179d42ee30d82d70ce142e6369830706b20d4c1a2422f83ee0b0411750b78a2e1b4429684bb09ed42ce24690b2a16b087411c46c58d521b12859c3d107f1) (ReplayFast.packedGroup 6 0x89a218c09f086110d604f8434845701ac115422980d608a2116c06b0459099e04e826684bf027412f4261813a0982131c09d04c5099604e826487cf01b41f3408d80ce02320a2c06902890226033808887d7026c8634177813605da0bac09b02e905ee04d817a87d301b41f443a580da0faa138c39721f908be08290ee8187013c3fb408780d608ba042c3a5010a410c83b8fb120c2018c154809303da093c7f2819b01e609c476f826f049a1dc43bb88630ffa1c9439080c3014e00d401b8043010e39ba138d077049e3f947d890611bf237dc3af8e6f04e21e6c793436f8f2a0932138c23501e6066c0f680930552018c0898151233600e48c6836f0e1a1c3c388886110c6214437987450eb61dbc3988753002a1d1c0b1917b049a04c40e48575097e0d0c35c82710a3a43527d5d1c500f53c760d8874d80d24552042c3a5010a3eac8189059012606941a082b503da09443bb87fd0e9a1d1c3cd8f1c8e8f024c0898160828701a40d891b70285021604283a50e8e3e9c8158e57034a093c7e9836d23361e6c78c517d8b1200ca3cdc119028f01a40a347858636400a3bfc83f0efd1d1e04283a50f0a01a43a3879b1c5a3e4c8d6917d1df147de028808aa35b0db40cf919b81de05448e2918ca2ef1d4c0e3479b80d245dc3cd917d8232051a8bbc2ab03da044c208479b855602540f6834104a21dc4431879b034a48cc77f4747812a0aac7d08fcd034a0d041b6923710c61d1c3b891f6a1eb44e40e34785849e0e92244c0ef2319093e0d8814980d20522058c0fb011702640584085874a01a40428fab2062416404981a506820ad40f682510eee1ff43a6808b0822044c3c28f1c8117024c0878160810b0e94155824f010a3e9c04984891fa603cc1b6875f1da6022c01a804d200608c413d9176811701a40454785a35a050a045d0f51da5021603182ab00d202540f684890ebe466c75f8f9301d209bc0cf824d0ee2218c3928785018645f41188f9b009a0214045810508163ee422b8fb6a3370aac0f691b700d2466c1188143019246b4042804d0822044c78551b7821e10428cdc2ab012a07b41a082510ee2218c3cd81a5233609bc9198ec2a3370aac04a834104a21dc4431878522fa3b0c074918b812a0d0412887770ffa1c842088003014d45f615580f306da0b8a39bd1b70499104604a81a506821042127c2ab20563e8404a81a5068212247e680f30ebe3b441378737049d44e604a87550ea220c443187750e8e47da3afc04900d2466a244c069036244e21d2c3a50912410c83b8fb120c23de403182a90126068c0f6875f1fca03cc1ea8edf04de09343b8877710c61ff439287210186029c01a8043010f4264033808b010e100484e845721351d7e9068edf0ebe44fe90590168ebf0aa404981ed04de09343bb87fd0e4203a490a4489891240c41938f6689130f54244875f064e3d8287ac0850116041420a9069088a418a3afc2ab012a07b41938f431d6206941a080e904de094439bc7770ffa1c843a680a700060582208c41104a11226155902b1f423d647688095034a0d0408a826f049e10463bb87fd0e9a05821f6c55d21e90f5602480f921e10e961d28411208641dc7d890611cde3de403182a9046a024c84081ed01de068c1ea814f029a3f9479380fb227d0f5624481a301de07b404982350552018c1ea83ec87cb16841df43d5822a03bc0f68093046a0aa40318039231a1c3443086f30eb6462c00a822308a60e141ea909b00da0f92244c0ef03da08d4154920f0e6e3f921f6cf2707da461c12685a70ee61dc442888630e221c943c2807b0106030c172803d079e12221f6c26b24750f9603183e507da1c342d3886122f90f9603d8083007a0fbc1f290988e6f053c08a81a30126018c0b187490e8e214443187110e6e1d7c392875100f6020c8f682230186072401e83cd0b4e121c912520f834603bc0f68093046a0aa403180fb24460534793913f830e44fc90f8269213e09343b888630e4a1e1490782e3244e4272911c115034603bc0f680930552488c126877310a21c448c691e11e4e48ee18d9016a44703bc0498269234a3c9c8c6870d10c21d140b1474b8126488a208c3a5082240c48158e4f1f423d6404a8341034a04543a58160a4731dc443192378f360d9291ac31b1ff548be90f90548e9704540d280ef0682025415587490e8e1d2c428886310621ccc3a8877504a2093c0028269245e3f340a79204a45f469478a814d025d10461d28063056a0c9c7a18f671c523d8404981a5046a0d040f682510ee61dc43bb885110c61ff4388875f0e4a1e6c3a682230b4e10447c5922f1e8e48ce1b68364a45f069407d81b3245e0d9c0ed92318126061c0b081131de148be15a8364882303bc0618453241e118c2338f8906ca3e0c7c680ff08220db47be8f47007a01fc1f78677245b1594256522b83be48a62b086e6a43f06cc2ad81dc874b0e9490f90312056393c7d08ed1055602541a080ef006e09bc8db824ea44f0d9c2b281dea43f0c9c90f8f42878f01b41f643a5a08641dc7d890611cde3de476f80630552024c0f6823501de068c08a803704de09348c387730ee2169c42888630df21c443928785002a01fc06182e5074a0f1c244c489244b426484d84112139488e0b391b904a143ee1f790faa443192c37851b9a372)) (q (ReplayFast.packedGroup 6 0x21a488990591e1543e687c90591e4d43e6193910d21f20de49308f20a21b41647784e7b801e0abc0f6809500c60214932922f24a639bc7058e3b06820c9c04c913904a238a40e48775230a01a42a39169239a059422984f10a5e3a040dc910d01c239ec15f84651d05494e00781ed24a649ba932c00f03da02149388e6f1c16104419381131c52387c0d8818724c949c600781ed241a49be76f8411064e044c758882d1d3949b684081ed24d710440898f20a4d306940d18f78a45f06940cd8fe4a4170124045515580b6455287ac6830951413634086e6a08f0a54373456385661ed2007d20b1c9e158c76880e5006e40ac7d0808520860ac41a081a50082003c89c8ffb0e321c34053807d04d20fbc9178f15208e414c826810b1f9a43d40e483670a8e0be4933c0df094d41369058e4f2056410c15885631da203940208ffb006e3e84007870d00fa1c640538269245e3c54823905307de0214083904d01be498417c504d820e129c254868121c1411e02b83f7209a411a932c1db24c30de478e921a8ac740ac7d0904324c23e8481585631f9a410c158920b1c9e03b41a0819b22720724007870d2072021407e8093245e01f478a923507de151c02f81eb04a246148e68453090e414c92cc6830959158e9058e4f20563e842b181871e2a00e4821922f8226003c3974563a416393c042903920563e841bc81e120a603c482180af1ff607ac04982b1068206941288773230a465491741e181fa1a0c0f083030ac60a5c373522f815e3fec01d80fd00be473403e925920a611649175263801e1c3403d926180060014208400f86820ac490c919d24b6003c128525f81fa49760299250a4b70d040d28160a4b30fbc07e83790d060c040f080df0ac64822905cfa1010a494c9058fcd1da2039c8159043056201048898ffaa417416478a902b24163fec92bc1eb10d2410a92ac62b0541494e9258084a4a30a4c059524f826e047418e50f5833643d2926c38707b1492e0338848a49305140179108a48f1c6c3a85245806e1d6a921c477074949062be8608a47f465c0e4523d88ee442291bc0e70e261d540e3851b21b9010613a8040a24300dc0729120a467044c01b80e520ed489e3f688010a99489620b883ca3c701648f15223880a442290ac46b221148461ff9108a33716848cd5209a4024822907c46b094d482607d84a8a40319f437351f385321b9a8f8c0ff031a022a8f6c3ef095147ae02880b4a3cf07cc10a51dd8d9a13aa876c04921d9456e405915aa3b71e6434c51c9871e0f1a8e2c30b06a11cde07782a7012a09bc01b8736a37305848dc8250a3870e3c1f351c19cca391618d8e44a36b0e1c1ed51b18f5a1b8a8d6c03f014d466e1c783ff078143be87786e6a31b048c18f47eb8fd61dba397c72f025d462e3f684f6a30f151c277517b8fda14bc27b5179833600e43ad517581fe02ca826c3ef07ea41348aac5a1071e0f028a4c1eb007609348f9807aa28f121c0e44041808207ac890c0a7236a09321b7c09504d607ac1b7511b83b60e560f1852703290e4e1ca83930d4d43f60d3880aa1df014c14c80b2a18f1b3419a5077a34601ea82cc1012063012c8784fab8fee20242a648738212129a438c407074921be1f784ec90db1b342f2486b8ab61594835845920d102c60288187016121a6089841086df0a9c1b748678562462a432c063228d1bf622e86fc8deb019437a441185621042125c0950495218e22c91da90c30aac8ee4859812e47aa428c45f22f1213e08991c8909b02448e141e1820e0782425c067242121260819148908b01b4904483f833a47b241ac45723e120ce157918680ff017c03f407b80be01ea040c05f010101f602f807c8107017c04145f38d9e17ca2fac6cf0be917c636785f08bdf1b3c2f744ff8da213fa27dc6d109f513de36884f68b2b1aac2ca416181260582126c0950499058e049816282cf024c0b343db80ca0f6a053c091014d0f6603283d887bf01941ef43dd80ca0f720b2c09302c9088e0318222828301840a044cf8d5a133a269c6ad09a5134635684d0899b1ab42664251812a0942215c09708550d16369834489fb1b4427e44f98da213e21a3c6d3068d132e35684ca8b2f1aac2cb45918d5616422c9c6ab0b2520b6034917490532164424481d90b220723f4c8590fd11da642c87689023216440847d790d21f5a3e3c8690f8d1df6434877c8df3214437c473390a21cca405c86123cd1bce43086f28f83218441647af90c21f023d6c7af0f591e663d787988f031ebc3c0476d8f5e1db23a1c7af0e85202640588088feb202c3fa47eb90161faa3f0c80b0fc11f2e40587ca8f7f202c3df4823907e20a240fc83f103d1f2641f87c8902720fc40946ff90e61bfa40cc87310451e86439881889831e8426048318f4220d23ffc7a10ffd1f563d087d48ffb1ff441947598ffa1d623fdc8310ff51d5641887548def218c37b46e390e21b8a3fbc86f0dc51f5e43386e28f2b2194371477790da1b8a3b8c86b0dc51a6642786988edf213434c475f90961a6237fc8450d3113063eb84c0802b1bfc00a46f98df2005237bc6f700291bce37980148eb703b402f8faa8e8f066c3a3474588d64802398c06b23611c9636891c08e23027489044bf813a446a217c09f085d02d604c80b481670264059422780d6) (ReplayFast.packedGroup 6 0x76c0ef886901d6036c84e849d06011d6e0ad8575241a1bce76f83271d6115d673783271c51120687c8e1e87a7194437540af815e41740579061001e15d404286f30466400c18d900324be3b4c7d381a5056a024c0318f19064e3d841e9810702163f4c834844520c6016c2d0848104d21e1410a81c9005a15248e8906a890300dc42680a709021d8a1e9cfa72006497c7698f1901261cbc7e9818f0eb609a41e98785822600dc8a8475b806e213405383ef0e321c7c405875508a612040e490690a8e4962397c3790362446a379d0611f4e06943798a13069e0d6450846f386ce0de47e9875b22f200ec3c28f188aeb02140578e57090f040c241c41f01190f3e313862306050d8e08591e48273448434186791dd2116c775413188b2202a057cdcd001e0abc0f6808502623ec405781390332067c0d68f931f760f3c1b1870c879f041c75f803723c201f47cd8faf06f2120c13bc55d03c504e66e68131010a003c0578ebf006e3ec415781ed012a018c09c82331f3609dc7c983cf0196042c7dc848300fa1c34389919d10161d54126845b04d23ef433c916505f5120e7dc83ef07ea0fdc7db91551f650f3e7c98ebf006e0abc0f6809500c60f3c03e870d0e2646744058755049a09a40e381c909060d9c8ea8fb8879f04e47d782331f360c6c7c98ebf055e07b404a8063031e448413483cf07a7071c1b383030cf219fc3038a08879f0fbc3a7880b08a6120487a8fb884ef3ec409c8faf04663e6c18d8faf06f2041c1938f430362121a09ccebf006e0abc0f683cf04a20d647d781390eb63e4a09cc379142502be7d880fd027209dc0cf8f9307a61c348f0807b1f3600e405781871df10f4e15781ed06c746741b18250827303f47d881391f2609dc7d782af03da0f4c3868713233a1d548f4825087a7478403d8f9b00720c6c77c4277846649747cd41399f620c9c1278f428263373400780850262033407e8107021648bc09c8edf1fca42740f682af0082405c03182c7210249ec890827904ee00dc6fc8df7012a044c397921910161bcc0b1845b08ae0e1491b90a1213601f42de83ef07cd04e691782af03da0254031834104a21dcc3ba9185079e46548b48755239a08cc92d8003022601f409c83d306363f7c8a3909487a73f148a3902282733bfc8a38f38826302140988199034a069c9179081213e0de42ad81e282633734007813104660abc0f68063010a04e41e9901721023b7c7728fe524f600dc089857506ce454a772c37924f615d601b809502264484134830305f2199433c868301be428484e845b0e561ed43fe91950df2190403e83850796169c1f783e721350f4e042800f1b9a04c411982af03da0254031834104a21dcc3ba9185232a45a43aa91cd08a615d4772925b000601f41f783d306363f7c0e4848d0a8e129c84a4ee5a4b6000c089807d1dfe0fbc0e4848d0a8e129c79c4575801e07b419380851b9a04c411981390aea3c741198f5106363dc22bac273036249ac1bc8487872a056e0d8815a874f21a4785427390d23bc209cd233055e07b404a8063068209443b98775230a46548b48755239a0c9c09c827324b6000c089807d074e014492883d387de114c7e281c90a8e121c92c9022874f3bfc78581c703920a4c1b3848706061a0c79c427380d2114c04c81b101c20afc139818b24b6000c089807d07de061c2298f3d08b6482479c4273836202bc807815b86f2076a09cc3411ea202bc149923124b63d1c00181c7039201f41b3848706061a0c7c441319b9a003c15781ed012a018c04283d3027209cc0d2922f0aea3b7c01b807b0e1a1c3c8ce914f04a209340ad82751e3a1bcc80b8f27070a04c41d390991dc3016c2d083c28aeb06946fc8df7245e0abc0f6809500c649dc8d28f27022600e403d870d0e1e458c8ce86f3229e45ac12885750d720d0c09884b70d321c2419643cf855e02540318773230a46548cc91cd00f6020c8b58453007a00dc1f783cf0b4e3b848e18ee484e702140078dcd07a6498c8409263248a04e416390771e4e284c91d82af03da45248f082730e1a458c8ce916b04a21ae41a1832d24d344c41b85077822600e483b524586ce49a493c92631dbe49147f2527986ce0abc9318fe522f249e4793526986f242040f68f1d24d50f4e1e992631ef148ce92e901687a749a41939081022a0f4c80b925d1dbe48cc93dc31b1e4d0f4e157832703da0254031803b23c21c3439a916310161bcc0a0916b08a60e141e985a7078e426a93cd27524ef09a41499149202d49d602880b2a4e7196c375527188ce11647de867b1f7149be30488daa4cb040c81851b9822646e28f8d1f10dcd44e689c91cca2f7188c3258606a2730be48c282690499373600782af03da025403180851b9a040c083810b1c5a39bc71d922f1cfe0d0489c82510392461424191cc9b9b003c15780851b9a38b473dd24b1cf544369068e7b9d7e01048898f9a9b9f0de47d74dcd801e0abc0f6809500c6021473d910d245e49946e68dcf1cde38ec1a0841110ce44e4128811704ee09e40e48775230a147c8b491cd0f2a45ec0b25265855e01049329113202d4996157804103da21a41939265105a444c7855265a2263d42886c1ed221a39bc43483271c3e3c74714513f857e0be2886c2af0082443489f5253857e19e417e510d83da))) (q (q (ReplayFast.packedGroup 6 0x1e4c17f474b864e3d1a2d5cfe5029e3de21cac2af03da16b2139c2af03da1fac1ca82af03da018c72785ab10d248bc2d580ad08a60d04139874b1412100c924474b8ab247442a2810f09e21d2a1cac06303da0abc91785ab015a21a41398395236e47423f5c367245e16ac2d6c341247209421cac3951e7116ae79381511fc909ce1398f4702a23bc2139c14d029e3bfa09cc04101020abc0078085027209cc77c87eb1f72373c2d5810701b603740d881b31f623d0c7dd85ad24e2118c2b284ad08063eda3f5c2731df23ec46e782af0fd616ae2d58fae8fd7041c06d81b31f7611642d681b11e8516b615781ed00c602540d491388b57041c0ed818706363b92139c107029a3ebc7a183790362078c2a385650ab63ee47dd8fb108b2377c6ee82af03da018c04a81ad0e561ca48e987fd0ff60944126833f04d209cc89f8fbc84e706b432385af0b5616b429b853909761fac2704139810a003c040804104e63a0c740813885ff219c13482fe9d033a04727c0db06c504e6042800f0102010409c82729c8b163435341399d0604e47278199036206cc72290809c9f42040f68411021e04540a28f708273041c15781ed00c6025409c80db033206c40d98e45213a393c84f4e4583da018c0568681864e391209cc107055e076c0c3813906361a0209cc107055e07b403181a5015a104408a8f0b057e0be4180826902713c2e78e8eeb9f12116c7c64e8386f249848404273a4da09cc1bc8e8103da06c47418113029a10447bc4e839e4e0c9c7784e81820e463a504cf271e763ccc0d28463015909ce139926c872b116479d4273820e07b41ca82731e4e05343978f7884e7041c1d3872f04e50e561bc8107072a006c5048f27029a3de4714c1b10289282615781ed06820694714825101b61dd40ed9169064e050c918439586f2041c5048e291e4e05347bc839502b538a615781ed00c60d040d280ad04a2114c3ba9169064e38a40d881b31c8b3e2422c8f8a9c5302640ed80e100d248c2504c10701b60e540ed43a7822a05342088f26808302040f6808514120e9c7168e3b0ec639947168e6f1c8a0abc0cd81ed00c60d04056832704a238a43ba879d00820abc08c8eeb00d2114c085809901c206e474084671d0619ec8ec83649dd7036c0a24e459cfe3bac73740419c1601047224eeb833607b403180ad08b23a041938e291cf704648e843a7810a020493282af1cf60abc0f6911300ce21241d34a0981020abc0428107141241647758f0b036215d2785c1db030e382c02091c09dd749847374a09855e28248868e2c9dcb3e6c0208ebe94130abc0f68a090ec5393e22c91389413444c90683a7874e1a0676f8041202d0e9e20883a70226010474e41e183da28247dc4081801e020472781e11f9a05440a78f150f363d621cdc39b07321a9a0f0c0811c9e003c04281e101e203948298ed10d023c54769d1a500a20a5c8f84681820e053481c8f5906f212060d8918e83c340e40408e4f010a003c7d0805f03c23c542408ed1208648d4158804089030de408391a5030e0a5c149855703b6077c82190e11ff641540cc905303d6116405641e1820e017c7d08113029a40e47ac83790362078c2b2855b20a641540d38459208602be04a82b1239502060429265010102b604a82b10682467a040c08522263fec78a92571f41003e042800f015e038c04081e11cae03b407880e51fa641a40568ed2872b1e146fc40ada0c20c9c7b080ad20b9078604080af010a07847e980e724963b4a0f0c0af01c602049068ed301d610748344081815e038c0078085072a03b407880e501023e4c7dc81e11d7d0f2e028878523e107867d883271e863ebc056c1b106f21a02040c0af072a0394076800f01023b0c0568edf064e02de78e8eb0815b3a7408980b71dbd0206057839501e203b4007808501020f2c11980ad234a061c149900f20460de40f043cb810202bc1ca80f101da003c04283cb1fca0d0424043cba34a061c14b8f1d0796373470fd21b210137361bc90e103bd0f2e84e83271f1102b692f8fc4810302bc1ca80ed001e07b405c80bb01023f941e58efe81030e540078085010208cc05643cb868246e2056c0ad022602dc92f9016816f07b420840ada4be3c2a040c0af072a03c405b80bb001e02146e680ad1e42044c01c908103da018c1a082510ee646548cc86f9010245ac1c283ef0796169c6fb908c8d03078c87082970d020c0a0a1c1ed028502b60788dcd06f2038c70f868303c202b41814e1f81c61e140f08df983161b9a6fbc46b07cd37360f68a09a13a21a479c4395815e02141ca8e2d01c6492c426cebf01d63ee420ec41d01191e1614b80b28eb71d6c07380f51dd11d6e76180eb1fe10f3e41487f109ed0e560578085072a0f3c3ad92651c16039c71d475b872a003c042924b0f3615d2240c34f14210f3e1ca8085001e02bc0718481079e1bce82c8e64879f038c93283791cde382c2ba834101d606c473f81e3069e43841e78a4e890304ac050818721f21d6c7324395801e07b405780850ec60e5492584810226104476f80e71fc9120677f80e71d390e56007926d001e07b404280af01c61d8c1bc86f3241a12040d883948ec739bc4348e1e8de7038c2ba920d011a1bcc0758763083a42723b1c1ed064e09ca240c0e3011a0de40f684810eb6) (ReplayFast.packedGroup 6 0x376e0b891c49b9f1f6c40785910d2a132a4f8c211064127b6185832093c31e5440c85f293af1ddc41185f4939709641a8499f8afa180a4a5c1d706fd24ae292890582e2143a257c4af0d89235e3f0885d0d89219e3f888058fba13323bfc8550d891d6e40188050fb6215c266868b0d891d2e2c0857f00651bce34486c489ff148c37342858eb61b9c37986df09fe1fcc41187f110ae0a144f0884d13da376c43342858de61b7c14284ff0fe6208c3f88857012e025431289ed0bea1a246e786ec8de71d6c37989f109fe1fcc411890513da183c42689e10dce18b43bf892a850b0a144eb874b09fe1fcc41186f313e218c446b89ed120a1b9c43385f90c4e1a7c1a5892b06aa252a482c6f313e21864373877f0c4e24aa3bfc4ff0fe61dfc048809505060b5448248d7812e025430785f291030bb48fd46f38de61d6e14289d70e97149c46b46f389fe1bcc3f944ff850a275c27f921d0eb60a144eb84ff0e9622040478093012e267c46b85ad1396143c0b584a30de116b628c85ac8947194c32880e11306128c2b349f58ca603824dec7a706e5260e0ea81d101c11bce41186e70c1a1bca3adc9830eb513fe04980970a5614f44e589bd097613fa4c1c521133d1d6e14289d70e961d6c4e5853d13064874286498393e2267c14289d70a7a37744fa89830dd527d630c809701221abc35e89f50d8a21543e3844f076627846efc6250dcd37764f88619012e02544f686f10c6217cc41388570dde376e3578dcf8d7a1b144fa49838bee1b9a3adc093012e1d6a3a5c093012e14542918982850b0a143a586190c2627c44f68dcd8c961bb2504c2f30701113612c8604850b0a1422685150dcd260e4e5875b8b5a267a226c2850dce024c04b809111ae14943ad899f139627c42d687f30f921134227848d0766260c2eb89e08eb7024c04b8525133e272c2d6875b0f921fca435c30b069520ae1798684850b025c048860d0a3e0a144f886f30c5220ac4f087cb089e0ecc4cf4869858621260f88260850b147c306874b10920a143adc09701221d6a142c60d012e025414289e10c4a27b42f987cd8c621bb2142c7cd0f0218340488095109a27b4313892b050a219e313892b06aa252c18586ed0bf20d2a426c097012a1a02424c51f0c1a025c048882b0f961d6a142c285040a24123a5c51f0e951fae362876390ae209a3a5c74b0c1a1af44fa86af012e024436288550f8e209437989f10eb71244226474b937a1af44fa86af01261d2c4e587250e5e1fc23a5c6e70a4a235a397c8570d891bce04b80950c52188c4f089ed0d0315b42fa45ad896a13f2005c0630f7245fc8a587b50016088a2d5c09708c2202a2bac09901f60382240c38f242110462d983cb903e1d7a1d3c055011509e61ed920300fd09ce2c1860284a3149c0cb41e1807a0fcc1ed920300f9070e15f867b08de198a0ddc50907d5056e05392470391050e0818139809e43aa05bc11b035e05fc0ba40858c4a4902020c17502f204a4286400f810a003c020902b090e395c05b8fd302a2053c78c879b1ec102e61f791dc816f417405b80b91e3a3d8205cc32720c102de08384871cae3c640a68f61016e08cc801925f0e5d02de7d3810706f206c40f1855b20d6069c2b2906902b6149c4358f190072065407881071f4e024c03190610dce0ad414b880b0e1a01fc1fb9063010301540594041801e0214040804101c602e407680f101ca02dc7f88ec303da0f2c7c98eff10d23f9205bc139016e3ebc05b81431da63b620a1d26d016f0de405b8ebf03763be40a684811e8502de1bc81ed028606ec05b811508223b7a0ddd1a5030e0a5c6e6414383da12041d38ef110d23de209ccee9212a0de409c8f89029a3ce48d28187052e48aa09ccfb9055e050c84e40b98082021409c80b91c5a3e4c03380e710923afa05cc1390082020400780850376078405c82af03da499471d81c30b5a39ba0f0c1ed0ec6038c20e41bb82720104042875b0376492c07a8e7e8273078409c86f283c304e47d7813924da020209cc04104a204e478e81e084a3038c716920d1099078604283790082038c04081ed027206c40ad81e30a4e1d8c9068194827304e402080e3010207b40f090590ae9078620e8762827301040428139037a03d43ad924b1cfd04e609c8081010a49942ba4139808202140dd8041027202020ddce3b24961d6a09cc1ed03c203ac3b1920d1d3a21a476f4041801e010409c81bb1f26054477c814f0f363d0a0ddc085001e0204020813904f209cc12881ba888f106443642ff8216475a0ddc2ff0f3606ea17fc74d245e042c0f680630b5602b4229874b029e3e2c23384631f1a3e0c33d91aa84a304e49178085001e0204020827904e6111c0dc85ab03da0abc06d8363068209443ba879d05fd162e2c5917c888f39ec236922f055e07b42d5834104a21dd48b4855902ca13c42a2427984e61e6c13c4395872a116423190a8872b42c422b90aa84f309cc13c922f055e07b403185ab068202b412887750f3a1d2c0a78eeb05fe032406d91ce85ff0d9c1b242798e9a48bc0f680630b5602b434081ed055e16ac1a082510eea45a49178063015a114c295839506ce1d2c0a7836b1f12376c6ec8eeb0822059422b82bf022e3e0c37482ff01fa3ac44338279088e435a17fc06d01c200ac04c83c71d62)) (q (ReplayFast.packedGroup 6 0x14ac25887e5223d24761d984ca918715ac2d848bd884a247446086b51c9e249c45e84b51286149449148bd8a3a027c04c86c510aa21743ed88091d6a132c0de8551088a10e476c4425804e0ccc4e88425118622f449988c09d6f1b4c88d4943813e026c25884b50a26248a499c6b50da61aa47278927123a1474362885510ba1f6c3f788091d6a06f42a785510a56250c4998eb70fad250e28e809f0132026c0ca8511128524ce75a809f01321b940c4852520d2248c49984b52196132c19d8ede9d6f1834373818920d2184c4994eb58132026c0c9818f0a4a250e095902b124522f675a8eb701a200a411382c71d76250c75e860d0c4e1ad4369809f0132026c46a88db0d8a15b442a885b101e1c142c886710882111476f911b067622f275ec6b5013e026404e82a104021b1442a880f11aa185c2c990630ad249ba75dc099013a3ae631690769d6f3a941bc8eb90132027418d8eb705413ae604c809b031e237275bcea506f2026404d86e50326237275ac099013a0a7c14d860d0dca189c316820121621ad43628855101e236c83188d49187109448a894311853a9604c809d05e642324a1d0ab0636026404e809b031e06541bc86e5053d109619989d1004e03440148425044e230c7278947218a21544a1893c9c9f026404d90f892871f6c35a809f0132026c862851d10ba20247278943096a1b24265812b031e06f42a88439088a3b7c75883271da1393e28e8099013614940ca812b1da62502723c46113ef191443bc7fd0e551096212833310ee274245ecea51d6e0c9c75e48778a2a43aa212c027066627448308269013e006404e8029084a0de443b88bd048e3ad245ec0d10052089c04e809b1e823e741938fa490ef0064879837920c203440148227013a21dc4fb8e4f117a3ae47238237204d3ae611982311ca5393e0688029044e027480049f78dce006401482690b3e085243bc37904d2027c04c8019013a00a4123834110ee3e44764487784ea09ac76a4425804e0ccc4e8906106aa09a4354809f0032027401491131d7610941008215010a236c861861510aa1df413f8427858e0e02212cebb04d23bdc7d1842513ee0d54369809d117a234446e86b505aa1b1488d8fd110b6152c72744259f463ae477b8ebb01a200a4113809f0132023c04e86e70c52236c46a8f951ffa400c7628ff31f823d241548877117a109421380a3014a067408a821922b93e8e75d80d10052089c13480c5013a0bf4373862911aa40047cac20511793bde13480d1018a3bda75dc26901a2031475d8ef79d020bf41c04ebb848e236a4e0c13f13813ae6134809f003202740148eb9048e3bdc75acebb1d6a3e4610a808511b53bde13480d1018a0bf4373862311b53ae60688269018a027c04c809d01363ae47a08fa71dee3e5413d8fa305fa413421d8fa89def027404d8f9106363bdc0a588849d77026404d827504d63aea764cec904de401a88dc6a90d8d444e19989d120c24436373860d22261ad48865113813e026c29e8510a21b233c1aa86d30d52146c36350618132026c83090f98a4e075c0c95069813e006404e802920d1418683090eb8c4243861aa86d321af1aa4866d1af21854186290851f133140068008f49064e3fca7b0c42909ed377635d912e93a3009c4a888e101a200a46ee82272162026404e809b0dca274449c829f06f20c6c0c749d18a4a274404f8019013a00a41348215010a27e412384291ec241826eed0ab1272433437285150a4a26b44e886ad096a3774815812b0642132c35183a3076616944f5502b896a13326eec62106aa1b4c6ee4f619ec20c9c81550cd8132026c0c981d709d13e5e2b68247085217d275ac099013a026c75a8f9504de3e5a858c09901360c6c0ca50ab8132027404d829b05420de4850c6e50325427e25d90caa13b16d4353509b88fe1ddc3828668a133189c373508d8c560a7a840c7771026164283bc21105410d163698355068941ae3bb87050cd941a60428609042a1a8c19049f7a0d227dc30d8932a0d3183c30a8934a0c715b42c950558da60d12829c6b5065a1b14384885e8e0f1c1c2664027804e033c0a250438e0a1dda402c8050ee1408e6ee84caa02f192c3424ffb972e0ebc5c043458c2a091c3ca9193068907f60fd81fd0d4d3fc685b852d1fcb1fbc401854e9fbf0254153872a9fa707bc1144fcd812e117c4054fc5856a06b43da4edf8872111476f4fbd81fa0a2c0594fbb8bd209827dcc1071f6f06cc0704fb388f20e927d8c68308d612a27d7c2bb05123e860f8825e9f3700bc09b4f938c2e3b927c6c56d219d3e2e2cb8f83a19a1b127bcc56d0b293d661d983ad12f93d4621d84391d313d1e3548f3da18a0d5c8d74f3b86ae0b5c86e4f338cd61a36382885a8663042407d8e9e86530ca434683309e4f20c43bc4161834604540b0471d8e3a029a790c8090fed3c662f586429e2b049c0be4f0b80c245ba77fc05b00653be615381eb04d60932778c1b51dd704840a24e6f88e239ba181c29701fa02ca17dc30301960bea774c37f03121b9a772c56b0b253b4e25984cc9d871e8440646db8dbe1b6c36c856b23113afe11988649d07046c0ba4e818c461b9a737c39707cd0f16408882687770eec00f83c49caf1ddc727c7050ce138ee1c883bc9c5b1a8c2d24ddd8fc21fda426c6111099) (ReplayFast.packedGroup 6 0x5347a24fa7829a3dca7d2c14f1fc53c0e0a6814f1e053e8e292817103212006400911e9f3b25ec44b81c512a53e660a781511de53e5e4d981c512b53b8e3668ee29f2b08744554f91818e03642534f4185120be277bc5250dcd3b8e06c80d701aa031c035806900ce139c2ed84130832421c84b8f732076399c2a28ed5046a08cc83a901105fa0a4c14a8edb0dce140421f90949dbf01b403480671ede398c0a78fdc9dbb22ac44b83d111393b56444813f11e93b1e72182311cb13ace03580671c9240b411b8ff49d4b08d411990049c8f08744c04e1f8c5a0844716831c93f301a40338f731cce053c7f049f380da019c731823520e120063f2880093d703640638ed493d30aa443249df8dea088a4e2c1a3034a44ca4e0d13106e526fe0f489bd856e088a16cc04905b126e60279224936b44141f349b188f20f9a4d6c5830c1526a606e80cd03c512fe16081f7051a12fc31182fc93230e44217498d855a03a43da494f80c206ac395494d873e1a9a43bc50b21c51d9602c83c285b303e404442d380ca16bc04b85eb03da0b4c432822310661d9416c88310c810b4e169824d0ef2461441891cd05be1902169c2d505a621dc3204949838a25064de90c4927b064c128811b02f9248e23a85fd073e10c2490c51b0a42355248ac53d0ddd244e4c188ce920f1ddc41185ee9203208c3f948fd80d608a401480e091ef2154407859091e7193c472c6c10dd5232630e88c891c3012c41e48db876223562b68590919f149c2b348c9875e1642463c6e510f7064c93a81908f971f2c40a46db8c6615cc2f7429f876e0ee4019408f811e003c46388c9053e1b6c04c809d0c1a185c150821112011b6e21288c7053e241c35c808f060e003c752887b120e1b4c2c786ab0ad6178427188f711fa23cc28e84b321aa1dbc36d87e104023b4c456c12b064522968458e6b07e6424a14fc00f1d76027c0138425053e22b40688029044e387c0078ea5013226fc09f8ead0bc210ec20c8f72853f003c75d829e8ad3392481a83f3206d0a7e212800f011e231c46480d10052089c0138ea501a6034414f8663043a027c04e85e1082610642718569114a387c8148f55207e17ac4e048a5914a226c24883b32091233646688168ad3027c04c88a91372233c70f429f843a1ae404f8099013a189c304829f0542181c2b482c7040218c42d98821119b1db411c48c98da63a9404f809d121e27cc183821d0d723aec4f486ab119215ac31386070c6210444e284b31351232675280d301a2198c89648c7801e3a9475d85de9127204441d487b9d762402047c00f1d762524013842511260064015893d07860ecc7b6813f1281003e007808f129e109448a802701a2031401488e505aa089c17e884b9ec640b4193906c811f10940078915004e03440628099003200a411388e5118e086c10e894d109617244a48215040a390c76380e51e9a026c7cc809f201e2534332887b011e068c3278e472025231e48a809f0132006404e802920523b3c81c826f04ea40b47fa8683042a168481d88c1887240d245ec7e509bd003e0078e4f117a23042128e4f004e233446388db048e0274442813f1ebd231e466809f0056006404e808511aa138c4648885118e0f0409f83b11ed9233e09f888c917b003c72788bd11c1228635c857321a91e4e3608792801f22f4007842501a6031445088cf122612aa467c425117a003c49c88a113be233c4fd89138bae244c4d689390056006401489eb078608541d982052019233e4d6809f0056006404e8491119e27e404289eb07860ecc84348cf848e417a450c9ad13be034c062802b0032233c4c6418f840a165a007c00f111e22843698921136a26441aa86210a3a1ab404c809b031e248c25a81bd136214940c9418f8a3a1ab404c809b12461fdc0de87e1031e22d609584cc9143003c466488f8d7a0f2629586ee814b184c7cb40a38ce61baa007c3c9004e034c068809f0132027404d80a3014a14ac44788a10d7a1bac09f84e70bb6174c20c84130cc617a4446800e911f027c04d85250a2122364468eb308723aba446c43b087e3dfa052c0a3084a0f2401380d3019e1af476f85450dd6026476e80d301a2027c04e809b09ce17642ed85d30cc617a400780a50da6223c44d88a5116a223445483550a3a10fc10291029dbf027c00c80290136149428986a509ce0c742ec821491a30e2c8ae48a1914214b445240a5827e3dd2051c8c9004e109446080a50146234276ac67709590f2606882458052089a052c0d1019e03142ed81dd05fa0e0a051c0d3018a0264047802b0032027404d9109094e0ef446383ad091a3ed47bf906521463b8c0d1811500c2090c12283c9079a0294051915c93a3443c76949239e42153a467c4a7077a12341d69086917b22f449189d1119e44344684eb786aa3ada764c52b1d8b18c437849278d2a0c8c09584d0919f109445e892313a2027c04e88d10a46249c1238ec5119d249e45e892313a2234429185150dca0c1c35a83550d521b4c04f809d124e232446788db096a18242b490d49d8b10a482e4ebd8ede3ad63f084ca93a3393c4a146c78a421b1a4cac7e10edd250e36184e8926718a43734923924622f2493c09f013a185430f88db010a2352491c6a9013e026c87585150a3a145c44d89952186144428988531322)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc00183cd0a560fbc06c806d00d2009436690a31dea3e1483d81ab01de08d439b8e5b10f2179c2d389e90c4a117c21883949ce715947c8473781ae031c0368017004619f4311862b0ce63b7c39b4e5b81b2035c063806d004a005c01185dd0c4a18b425484310cc61cde13080b3215242bc83387371dcd39560018e1907de395239bc5eb0e6d395603691dd2105000e1f791dd07ea0fcc70c83ef01b2031c0368069211a3db400184a7029e15947ed400387ea0fcc70c83cd07de0364063806d00d601a48468f6d206a12a4001868320dd06060c0808a8fff091c85c45398ffe14e270cc3ef1df921f606a80c703120772001c46300ba06ac26d887d01de08d4154880b1e161c34001807a879b3ed41f78f03079a0fbc0338025002e386472a8e8507e20ef473b4e559f6a0f3470c83ef0ab6154c78683f100ce009400b8e5b1caa3e7272dc06b00ce009400b83bd1c95395603480670dce3bf47128e37033a0b4e366845700ce3c5c72a82af1e363cc42f386731dbe19fc73c8e7305a6396a798c0d9018e019c01280170c5a02cc2188e071e5310ec7394f1781ae008c78b82611e37188c31285e69e2f18b431585e69e1b0f3403380b91ccd39fe73f843f1c193bbe7ac83af133538661e6806700da02e4731486f8a3240aa1e6cfb5079a21bc70c8eee9e130c6c80f4ef581b2031c779c67d095138661f983f707460fbc06c80c71de6157c70c4ef380da01ac034908d215a413c7c2855b1fde0c6c076814f033a3bcc80f4eef9f6a21bc1e68ef50ab20fbc0368025002e3bbc1de9013210d3bbe1e68fb510de3bd42ac855b1e123bbc07683ef00da01ac034831b1dfa3c5c1fa8f7b208a3c3480c4f1781da01ac0348f7f20924074786c19d1de53c261f7806d004a005c1de8fe707ea3faa77ac3ef004a005c77a8f0907ea0ef485385651fd93c260368025002e0ef48524ef59dde01b4035806901da3bd484890511f0e067418d8ef320413bd677783ef07ea3bd4781c55f1e0303640638e189dfb009400b83bc9deb03b40358069214e3e3c82b819d20d24094779d23f23c13bbe1f78025002e0ef403680691dde0fd48528f7b0ab64182777ceef214e3dfc2ad814f1fd53bbe2ac85651f02053c7f64edda10e15648444e0f8c561b9a1e6ce0f079a01b40338e1d10de3b72707c3cd00da019c70e8e0f1e6a3cdc0348eef0ab63bf40a7806d00ce387470d806b1e260fbc0128017077e16847e88f089c1f01b41e68f370ab2383a70cd2010951383e43783cd00ce01b470e806b1e260fbc06c80c7095a1a0c7798f1a879b383c43783ef079a3e4470c4ef3846a23ea70cc3ef07e60fd470c8f2e9dbb228c03c88fa9c33009400b8e1907ca3c3270cc06b1e2e08cc47d43cd87de383c1f983f510de01a476e85591e461b342ad8f0101da3e640358f171e4601a4779805d113a21d41e68e19056a3ca276ec0691e7e3bd479885651e0603640638025002e12a41df85c91db943ce28589909c3306743948755033a04fc19a83670399383e033806b1c2601a4707832700ce38623dbc6c50dfe214a004c7b722fe1ce43da8009028143ae1f78f9090df151c4ad854710dd430e3fe8644a16315b43088592a157179c2f2857b0b49428e06b80c70cfe179c31682fca12f15ac2c850939eda053c7ed508da11e41de1f99086a0d3009400b83e4a0cb3a947595061829e3f9a7e8c23311113ed61f78ee392b613ba76fc0d9004a27ca763c5af0c8939ae06a80c703c63bea4f9c623086127be15b82a91cd619e472c495b9dc627bc366895b1dbe0fbc06b80c700da01ac0338025002e3b1c731903720260f042ea8fd1060227ca763c3ef01ae031c0358067004a005c1fa83f11c9239841e085d51fa216841808ec69dbf1b3403383ef01aa031c012801703c6228c76f83f507e23e761de8e609f2f404c731495b92b627bc44b88958d9a035c063806b0bb6174c44a888911660c047ca82dd2059256e4f786cd1f3a174c03580691f2e256c4738963027e08747aa4f9781aa031c0f1806b00d23ed47cb81c5027e3f047aa4fb580d601a47e48f45027e3ed27cec0d513de031c0f186cd00d601a47ce8fc91e8a0c9c7ec505f8a3a153a7f9c013000a09e24f7c33313dd063e30f818e9c8f0bcc1c149ef9c8e27bc77188a31fe6176c24888b29fe701b40128017112e0fd41fb8ff30baa0f048414e4793de391c2e9806b00ce3e547244e4793de225c771806b00ce009400b905f1c92398472383c0a0bf3b8c036806707e2398a795c0671cc1386e0368e1b07ea0fdc7954e1b80da019c70e83f11c353bee03480671df5403e1238f5e876b0ed437b49ef9dc6403c27385db0ba627bc2488fc093df27bc4864ead85fa0a4c2228eaca04f04f409d915ca0270fd41fb90829c8f391c7e888faa01f1b3403580671c92139c209806b0d9a3b8c0348f5501aa031c035814f029a40d47e48f1103ba40060c38ffd888a3b3a7fcc62d0dcd3fce451849511653f462ec85d511d612544864e478b9617547238fd1092a27be10e89ee83c30e1c0f04fe380da01ac0338e4d1ff208dc8174e478b9617647234fdda3be0b927e8c21d13a93f064ea821d11f53e567ca88889f6b26ec10e88f49df73bb477d8e1700d2019c7d4c14b1c453bee0348eed00ce38d2776cefb029e05447764efb9df6) (ReplayFast.packedGroup 6 0x5641208350a14712d481150918766373a846c205219d41fe1ab87f69de70c141a849058dca3bcc48284750de141ee1208680a03b407440a50698f42214a833c56b0d62433a39cc1c50e7141963d691baa0471ab481150618fc61d0c0a950578d7a1baa05ac05301693bbe2928eee929b0e744a650518b9e176c698501981be033480c504f90223942822c61d0c4230f280cc2f920314096290851f161d4086163829ca03f08c41b8501d8fc2134a80cc46908ea1a12808c69f0699403630e887893af184c4eb4edd9dba1bba7f7c4b5096635d27f6c4b50f6d3fae001897a9fcf1b3c2b6861121fe164a483c6cf0ada18444834fd18d7e171a7e2c4af0a9d262e001898a92a7000c4a94985800626127ddc8230d013ed60ac81929f63471c36246818c221a027d3c819106d1ede36785730d621eda2bdc6c10af6171a7cec7e110293e4623a82c31f213e6636085c69f23099c01884368fd71ac43f586da9f1f42dc8948f009f0f209441c866893af15cc4eb4f8182160c027bfd0f70d4d3dee35e83d28b5b12d42d6912909951e9e3d386c49ef315cc8ed4f3f9052209c2fa4f378762445a4ebc6cf13ad3cd63078dc49e63000c4624f2b800625ba790c1f70582099a78dc6bd0ddd3c5e36786110ada275a789cdcb0c2e370a4f0c6cf13c124f6293893c82b7039c0ad40af834a02ba056c1a50159382623a8e08931b02444c64f0d80c63f1237ec0f10df939463088e50937b189c4de48db8c22236a784c10b1f61092e158824a90c703d4431486181e6218242cc45d10b121460328850909f05444274ef58a4a3bd229cc1b70a713c0e3088f788db7183c36d4f018a3a3b4a4cfc0ff0f091c46312899e837706dc0dd45ff8bfe1c42482c433086200c41ce890504c93bf62d789de9deb05c42884ef38dca3bbe0b8850f0d4a0d42773c47709013b8e248854c9dbb1a7c1a54ec783ae233a742c1ef044d39f6102861f1dc939e615e822c9cef07bc1154e738c2e1642738c6710d1a4312731c30b0699396e23a82c30c02198a4efcff313bd395656f835315e139461d98f789c9b1864309861d1b81392e55083b3150138f608183009c730ecc6b6471d806e1c72449c8930cd538de20d82d89c4303e49054e1d95a20ecc5664e1b8b4238660f882148b0f161c0194e0d871e48524d8c5bd1361382630084308e3b039438e807a93df040424149eb8a4e383a4dec259053922b615e8228914b18742c848798d6215ac47b86c490eb187486740b98b5e26f2001c0b900051eae28c84b509951cee36685e68e733c842a845398a1605da244c19d01e63c2a1f2d1bf23a63f7a169c091012e3b4202ec55110121eaa001c0030256017477d80670a720fbc03482d31c460fd47398fa685a7000c02e814d05a6019c001812b00ba3bec29c83ef1e560fc47398e6685a7000c456801707de00941f2405d80ce12241f7805d1cce14e41f88efd1cc1017603380690912388c70c82d30e761cf439c87fd10f238d443a819d00ba151c2ac8e4d1cd1017603380691c46067429c806b1c920fbc06c80c700da017425689eb13de1a0c4528e5908ca03cc39448798a72019c0358e4907de0364063806d0aca12b44f5866513de22942328ec685a70fbc06c80c705a6019c2448539000601a4711811107de38d40ce814109b63b8c03380690912388c29c889d09b6156473447378cfe1b9a244c48900ee2222244c53907ea0fbc036806b0e6e1224846903b23c241a4808448980061cdc29c83f307de036406b80c700d621e481a91e10912403483791d70d060a544f484ac90f3000c01c873700f60fbc012801710f20f94832487981b2031c87a47379c321cda41fc1ab09b6050239bc70d0e6a14e41fa83f3000601a48438f6d02221cdc2b28edd1fb6136c41f47378a720fcc035903507ea421c38a878b0e1a1f048b183ef01b2035c063806d00ce008c25689eb0cca1a0c452906f08ca16bc156823505ca45ac32082691f76416a29cc0b900da01a47b7806b206e0f36193806d20fd0e5616b835706ed0b4e2b284a681d31b9c33f82fc800703a487580031c3201b403382d31cc639841f88e6685a743ec074c0031c320f340368067072a1cdc72880e91ce238e470e85651cfa02c42228e0881d338841f7806900ce03a47128e370356159437382d31ce903a607485651c420fbc72540e987e2118c710854701ae019c02e88791c3638f40d584db0dce02c47068e551cba14e40744e558cfe43a2074c091055203a43964e518e6e000c70c806d00ce398c7308e3507e215947334e4d80ce01b473180691c46136c23185389c9714ac78085669c57036406384a88e6f0f3429581bd1c32000c71086e707de1cda710c021002e157c293813710f1386e03480671c4a0fc4715487d87de3bba43cc0671c36388239bc6e51dea159a1cac0031c320fbc036806b00ce393472583f11e063942001c3ef00da01ac0018e5507ee0e5481b8f13209e1b3443c8f00872b0e5439b887d13d3157c373487d81b21cdc06383ef094d1cde1ca8e5507ee000c036908f1e6a0c6c80f82330e6d21e60108017026e149c277473780d201b47c28889029e3fbc373856110f90e5672a83f700060fbc036873710f20e540f48ef51e1121e60368ef51e691cde72a83f71c320fbc06c80c700da3bcc84643959caa)) (q (ReplayFast.packedGroup 6 0x48dc21483570d4e37c425887e88be712d435685f314ba257c51a45f3885244e418584ab05f61af491a91b70cda24945f88b4f22fa0b7435385f3183919b6214913909560bec35e92110cda12d4356895f86ae1fa644790d88cdb0c2c91a91b712be45f43538cd90be704fc66f8f66895749746af405da3b617cc2558dab185a36a491c849115222ed467481c500ba46ea255c5f3061644e48ed84ab224a48e45dc816910d630c46d682d5092219b41c082bb05fa098406680310e731c9433186c1229d1c962a286f08cdb06f40bf85510642201c106870504c219b416186330dda1b046d344ab8d9e17cc89c91db095630c46ab8dad19da12443569274895744e48ed82fb0e4a1ce46068b9314ee12ac66447398d5a476c89c872509221ce452d927714651ce68ed91390e4a124439c8bef1cba2d3239cd1db22720c2c392849105f646bc35e9235236e498c39c895d22fa1a9c3f48cd7027e299c66fc125028d299e7b38f6922ea1034755843f1ec91fa65b984a5107a299c65e472599d61ab46aa45f3a3b617cc3f49125247205646e584910e4a36423f4c6d122721fa46e58d711896340c2488aad0e731ab439c47e98da244e417d87e919be30545cd8a7f19a212ae91b8491038a41946f084ab1be5337e24886ad0da244e466f8a3b24ee298a66fd13919be2fdc5a98e5d838a0b742a888070e0a49c43364cdf896a1ab4368873919be14b4400854c94cf01e472e47e99ade31246808aab179e1ab483245f3a272476c533912502b221ac120923920fa48e44358241224a056421484910be6452c6a545f3885212d48f287f10fe61fa441186db0be618c437686f10d8214ac554911f1b1d41f6214907d1ae624048f2507d8bea17cc2b986311b923f5e36086ec94cf44cc533924b18322fac8d78429145e0bec5a481c505ba3f5c83e84ab8212078c06e84aaa497299c89991db24962a0c3689139235e295c17d9237085212446f89277a0d649c6318912ca497299c89986d123b649c466a82d70852124466a9139173e0bec9259064a4e344e48ed91af05f648dc3688429092237c48a58739198d48de16b82d516dd299e89991db246e299c2148491229628c2533d2372266476c9388a6709221ab4368913924eb0b5c91d5271896a1ab489c91db0da210a42489227229614ac52c90570c6241aa91bd13323b648dc93884290922452c6125271a27249c435686d109221ce45bf52718d5a1b4489c9065085212448a58ce2a46f12d42148491111e489a8d8c6d1085212448a5873916e141f6214849120f944ce368913923b644cc6b98c1719a642fc8d7842915020bec5ce81c505a246ec6f891b0a26712d491b8a3d085244cc6115237896a1ab489c9261246e14b45455261896a1b44214926119c244ce2969132a4df000c4c4526d8e5e20ec334526b8d1a19c2932c12b0d9141ae16b835720d5498e16b82d516e533ae6178bb71526419467552618d5a496a92ec6ad19e630e492dc3570f2a1fb492091e4a44f145c91384f6a49737c49258df2a0cb0d5c0e290650dc549662398432a46f299491b8a3ca4af0b543355251896a14648628e7110aa216c3ed876b099a1eac09583f70642080411f524b88d210ca923c491248b0b54738524182b2398a91dc3571cad48e61858333063a0c7c1a6859f030a1b9a6dbc5d519e230dc1ab8db6a46f0d5c86c5235826a084c1905133a26642da919c809108148c625d852d223d48be21490cb09f61a54915c52b0bde48963189056a4370eb481151d785ae19aa41bc7a1106d36de8eb8c371b6e2efc16a85d91cae123c696521185ae0b545ba520d88e610c2905c3ad222d482609591e8a40718c437546f983d61be43b991be9de707c48b249d78ae6275c37f82411de5476e29091daa3f714ac47951f191ae1eaa8e1d1c31b3a432c6dc51e98322065407d80b2a3cb12d486551e1803a00c41de51d58fb61f5c36886910d9e47542654d998da21b3c6cc51db8a3e146c6a651d98a3e342a8ebc6130c4230da8bec5810afe45f28eac3ad1a49473e36886cf1aa5471e16a827ea38b0b441b851c39b3a12d46b051c18966408a8dcc003112d16b628c85aca29f00b4263914ea36f026c1a647258e4a14b491351af886611cc23a9056a34b15cc31985f0a33f0aec07e82fca31f02cc0cb434f869a0d3c04e8310a313026c04e834ea2fb0c44019917982da0d32189c0cd0a890c461888313006544961a7834d013a1a7c892516f81be033417e5011a0221bba8b5c6d10d9e36aa8b2c2bb04c14496892834f05861bb28aac631104a43422ffc34b0bfe1a9a8a9c7950fda432a8a8c3910861453e18885810d4d452e2969227216d44e63099138a27f44fc30a860f1899452630986211895451e0ac90caa1471b44851513f9b96186c62551398c32188462451338fe21fa488f51318fd21fc2897d12f0c36185c61e512f9b82187c6245129897613da39cc3570e714486246854ca22740ec11a8e66965f147c597510d8a363542881cd59181e39f45ca50ff8976302a415c62b105543ee5868517161d1c0e38186c4a1f318c416386849f0718447c188d4a1ef187c3eb50a98a3242a287aceb511a943ae25988db8762236c75aceb5102942be25a90ad896635f2854c3b30b59406680c8432a14f18741d990229647146428e8b22a14b) (ReplayFast.packedGroup 6 0x1ad47c14a7780ba149c8524a5d8a36354a51ac3350639275e25a84b319ad161e1858586916b14f449547e78a3212cc35d813f20d6137c0ac87e703221f6c45a49cd80ba268629386e6925f0ccc1bf4587920a161c497895d8a3614846ab492f82d224148bc81450a36148402e84e3077624ba4abd14d1f2505a60b4834c925f34fc6848a77075e04fc39cc6cd1ed9194e32986ec8b0f01748db85270b0e075c892838102d20d2c15d826100461b9c3178675224616b62a086f08b0f1fcc48287390d7a24bc77a89a1120a1af48b586c10d5e1aac4ab85ad19aa35b41ab84290b0e1e540ac89d6925f1af44e6473992ba1ce449789a1983216b4625492f92ba1ce477a86d10fe624bc4abcd712316340a497c95d0e721fcc35585ad1dea33541ab915306991ce602e85270dce18bc271834d1de205a40ac91b70e7243fc4ab892f1842128c35d8a3b0a5641124abc3bb120a46bc2d68c0b17fa0ebc2148a2f027e3df239cc34d02d205648db873912ae12d425d8d4692af017429386e70c5e1b443f989570766408c26583570fbe2dec409818e92af351c4d084a30d7614ac8228a7e8e731fcc39c84b50976331c1ab8a348e73017429386e70c5e0d340b481590fe646dc35585ad0e7214ac251895706ae161a39cc4f90fea1ce466386bb19d604fc52b495d8fe624144ae89cda25e45ac6ab8b731af9257648287f312ba30b46068c1b0966257a4aec7f3120a29744e6899312ba26bc367907a94bb0d340b4805d0a4e1b9c31791b7094614ac482805d09c6447452e8d790966354a52ec9050fe61a443558a5d06ae1ce45f787e11839447602e84e30fe62414355917d0db21a1c36791cf23aa35e454887e7223945f63f9890522fa33a46a9918b87660d5c811517d920a297435587390fc20d5c3f98c1d17dd297652e8cc88947149c25186eaa1ff12d487f4ef5896a12ec6a5490580ba149c29e8ef5120a1b9a8a9c1590b0f1b3c28d91528b0b16142c3514f8d6a4232899c031042942362b68611211944c629592029f1b18447c6512f99da0d5c618511f8efa1e9230fc61f0c22312a381c2d70e05247630f86ab218a3cf442a86910fb624726f0c6b5076647c260ec3b3183a378426950d18d6a42fe362909110a9429631786e687cb0a9c1f2507f81ee199c1569142983b1aac3678c1ca0fb090413f5063901e1f6c8318de1099941ee1ab8b72a0d71aec822405d80ba13a2827c335220d411609f8cea9fe31f843d54ceb99d613e2728d18b1019297666b8a5d076612cc75a8e509fcf0ebc68548938c220b7444990629fcb203c41c8f69a4e219aa78bc171069939c60ac81909cbb1efc40a4df38ad6211a6f8c5171fca42da6f0c12b236536de897860f0c2a184461f4db582563b4a6d4c56d0be1367616e8c489b3715cc35c86331b3308742d94cf3a25a11ec78d4ceba262137a672c4730a89240648085ee99bf00c42634c3ba25a0b0c4354c1da09e1dc2601c8150f7e0fea51ac6ab08521b443ca8f17214a28d22d6c42907661eac2d687df02b2208c83d835080bb01742734bef8d560d5c3b88fe7102208147fd88d4975f15ac6214b73876647023f9c6132089017602e85db0fe5299e53d813f1a8529765f7820516e51fce185862f0dce398c0c283210fe621aa52dc6ab1fcd28d63f68819245d28c61d987ab13c33e742cb495f876643d23f9c1f1225a0b0c13047f18062453a02ec05d0eb705c473147398d9e185483f405d80ba0c2c1a6816912660614190820d10d617cc130472f8c6212ae295905680bb0c2c39784ab1b32017489c91db0e7230dc7a38cf08e7312ac6cc805d2272476c39c8c0f1e8e332a39cc4ab1b32017489c91db0e72309c7a38ce48e7310a48ed805d0956366439c830b22721d6c5f88b4f05ba494460185cd0fd630d23adcd990d52484492d8b750616494465f84290fd6173467747398d520c2c89c8c3919e60d5c3ca87ed23ca05641a644ab861612ac397d12502d221ac2f98261006207c4190817f07020bf406687388be7037c16187248957017489c84ab0be61cbc67484910fd22ed2397c72f17ee12443f48b528e5f1cbc9238b7a8e5f1b4435491db1e7917ce354913923b636a46248d010da23cf2255c05d2272476c36784ab0be612443978bef0fd22d32397c49124c61cbc9238b728be712ac02e913923b617cc248875b17d62d243f4c2dd1ce11d6e91b875b248e2dba3adc4910d9e1cbe354923a8be712ac02e91db0be610a4248914b17da10a4248914b061628c436181c5066a154418f812b0eb517ce02e84ab23b644e42f9872f248e284a397d1db2272124402e86cf0d5249d22f9c6a9248e46c2255c6cf00ba1aa489c91db19d61b3c02e86a92272476c25590bf08521e543f690b71a9112ae8ed8429095628f45fc81c51fe2308a255c4ab0be62992336c72f0fe247922f9d1db227201743678f46895744e48ed926080bb01742559125247205644358dbb1b7236748e1824108521fcc41190d10db618c47eb8db4895701746cc91db0be612ac6ae86ad1b6d12ae6cc913923b612ac5d78c271a9a366c67282d50d5a0d5c371878110d644b41208631050641ac21d89e08be7366489c91db1876358467a86ad06ae1e543f69241238512ae6cc830b246a46dc89c91db0d7a46bc17d84ab0be6265c6078ccb22fa))) (q (q (ReplayFast.packedGroup 6 0xe92385d0b906b21c2a122c24501c14ab601d92aca57b00ec03e47898eaa1e2295dc11502814ae608a8162a56f07f412f50f388e643ca95ac4f10a6d4ace2398990a56307dc957c5bf0451477e8ef82e2a2af0aac8ab473b8b421cea25fc4bf0dcd4ab611b807aa557042c2544e0d87fa3832954c38b08ba0f6a953c03700f94a9606480dd095145462349150a53f006c94f4347860e0d1a951c1b902914a8677d888286df3a4c746836f1d214a7e01783bea53b116c13d907ea537052c74a5145812a0a9c1359144883b041420e52998c4e268294bc1f70582089a94ac10103c511c62388397078d2196006801310c94a4e209886ca5230e44906528f88ce116c2a64da98c4a36a2946c06100c60cba945c5230a7a143a8cbc2c5045940be16386709fbb03bc7ee807e9fd711cc2174f87887219a21e5c3cb0b6112ae2b68813104612ac2c945ef9f0e17ba7f1c4f51f3d3f060d781748e4f017c3934fa58b8a47227c5c039022603b40b1870f00f93d4e04e82c101c13b9622e838b07b13b8e089819b02c539a620d81051bcf15648954da98afa18124eec64b0c09276e3ed87bc93b3174c4a249d58a56153a4e9c583089926ce1808e42897b044425e84de844308842d949979eea3e94734497b8a3e3b8a4a2c0d901ae189c315866290eb15ac43a492581b2035c2fb866291f70c1c19548a381da071c8cb807c90ff14747e2472580da01ac383d03709b640f2192c3050dfd080e47d8203064a277400185db12f51a5e38386c48b530c1c1ac832a8adf184440788251dca12ae2558da8864b000c4bd82030bae274c30e832513aa21e41d9899689570804120829c864b080c00185d112f5080e4ed84ab000625ec2e989dd0b52274c30b83250c621ad4362885510b6203c382866b1146080c39282c7040208c47f1420393b60c9431886170d6a1b1442d87050cd219ac42a8825095621fc22b82030caa276421c8a7684070b3416f86b50d8a214c3c68855101e185c7c585910406081c11886970ade409c1974725a16219544ec45a9895617347f544ab8956277426bc88f12b512ae19289d50d621b1442d881f0c623f042d988530f1a1a5c19788a3027e26ca192c4ab13b6036406a86a90d863f5c4ea86b10d8a215442d8853103e1e347e0928b0c662764192832b060a0c1c4a2834d0e4a1bc428587110bbd0c964ed863313b2036406a86ed0e4a1bc434d89b3064a189c37385010c050c964ed80d7018e01b4035806905fa249416a902f1ea6379c2d484d7064a211a945cfc113aa036406a85b30bbe15cc4ec87110c4a1c9437885010dcd1136313844c89572774255895aa46f052c94550fb8c4648da53bc61114ed2e862928ba09b5318446d44b23964643ea7c8c6011f21235630888d49e13101478451ad81ce46b26f0c5251bc1409e030902691431b3c45049c583362712004c06100114a2e0ce91b28ec30fdc01e807c800b1d84389807b000a088a87bc6ab21ed0bc617882eb01c14a2628d8770a4bb148c92e511580b2445409b404b80960222943c5430ddd4a162ac9056a50720c432352818d821984376526ba4d61b120e1c1c30de1482e290920aa4ff01641de527d861e0c7a93dc55b0ddd27d632889f4a4f3235c769527786fa49d615f8fb8a4c71bb415f91a6a4c307641c0525d8a7a159a92dc6130c32372a928c04f1079492e1ac8370a48303e4059523b8a361484664470fa2c21c3a91cc1d704a1476629091d8a2d706bc0be4fa9a06608cc72f42ed85420a8c17682669ddb084c8b54e35848e09fa70bceed1c6a3ea470b514b8a2e452a91bc6490c094026290851f1ac1400e766900904de400a8e1c09f238548be2908b5a85f3031406882f89bc305bc6f052118576098a8f8c0df23e1480e15d825ea3e3033417c51d583e209928e7c30b063d47161aa911aa3870e4401951c1886a15fc1c885a4a36f2e5410e8d5a8f3f0d9432188310f3d46ce0888140a3630bcc151518b8bd609328bec39d085d45e61ab91c4868b14741a250ad9dea42b46ab516ba1b644bc099831ea11b00e403e45f1903217c2752c1c52375390e8468e431d4a3fd2092c1250d4d3fb618386a91fd9454e304864d04bd451e0998032a25f0c341878032a14701548ba47b78d521eda846d0a3211944ae23684a6a24b000c475511d8d16132a868c1c50a3e12342a850a5866a0c8a851c237046239224a0c35906a6250284fc211054542368168ea51cb141ee2598c80823b047408f86a6a0d73d8c193902ca09b149428650458d9a421a69fc48f1a7d3cf64c180e1015624f26f0c4c50a1d34fe30c8e5699d7186488d4cd7857e0c02363c6a90d8d3076261843097df15b44644919800624625d0c1710a252dce1c783e894ef15b42f745878616161a48ec4b5096635ea2c3c587123a29da52ec4b31741247602e8e4f03ae149c0b4834b07020bbc82682611d8e008c89545878616161a482c5212145161e2c3890517de29745b98de1185a148448e4b7387662dca52ec05d0a4e1b9c30689050d56473c60e8c1514ba3cf260ec5270dce183460e8ceb0a36335a675c429218a21543f788250d0209041a890ff228d335e3558f3c983b303435a908d17252fbe4828bef00ba148429386e70c1a43425f7ccc919a21ad43bf84290fde2094340824106a2331c0ac909e96e7) (ReplayFast.packedGroup 6 0x6c474580f5036a3a24049819924aa3a3c0318e97056a06e475093391bfa0fd487386650b4e3c6c2f2534da67237f29a5d25526933a3c9a3c3271d2d4d0e23193431d350016002841d1bf900160028e96a687119c22f8ea3269a3a72002d2551d1e066406e80c901b60ad49a38e87036a06e40d88e891d423a2c04980ed26920014749868326864d3c3a781cd0a8e4d2a9a7d2551d1e018c0cc8fcd10163a7423384631d463a6c202934d872e26c29a1c36706c500169a493471d0e06c474580ed036a3a2404981b91d424954747819901ba032411a836d000a07342a39343269710642565343a4aa3a3c15a80630332199433b88611d464bf43c14005a6924d1c74381b11d1603b40da8e89012606e475092551d1e0ad403181990e9e1d54405800508c6169c9a18e9aa69321c4751867708324a929a3d255268b0c9c74742ff85120bfa385c3530e15099e0fe8266a687117c74e84031cdd4d0607980ef267f3a2c4f78dfca67b03bc95653398192120a8f6c2b91d2d21c643893391d1521c606d814f1d0e21c48f68e8e90e3037499e814f1d0e3a54366933f1d3603b40cc805f1d2e0ae40da8e8901261ed48bf887109d60fbc417c413105e0f6a99fc40709d521c62d385af10e23a6a99cc1b126723a1a99ec46508b6118474d8e9f1d3a4cee2018270a673053c74581b31d894cde26d83dca66b1064916525581b649541135333a52e0254748533185120bf2997c4731d4147b6113802d028d3f7e00e822893ef169c4fb8e9f05823a4415e8e93058a3a8c03082a501be032c7ef93210ffa45fc32286650b8a3a6c8f683dc93ef0b047488095057a3a4c1628ea300c20a9407b845b0cce27da996c29b04d608dc5a3412582460492995c14f26194ca626d930ca1cf1164873532780ce040c070532587ea156474f5323833e0aac4055321812a0ac43da51ff85520abc74991ff1d214c7e198845708aa116c74d8e9d1d4611c62de8470a63b101490a4eff87263bfa98dc12123a14c664dc8f50a5630a9415382a9055a3a4474792b11d454c5e1f88e99009e0fbc41e53158356069c9838e86a6273a4c11b80f7055a199c04382e5262309ac748401380261262299c101066237f4299823700761f02987c1f903ee0d2a986c1451d0d49560f781f906413c9e1bc8e94905f0e1c74c47c181e201fa299c3f507e237f40618e988a0b0b0c23a86011cb610c421980310a0a383c130426d8f8a3a3c0f780f70f821f3c417917f08ca0fd424c80130b4e08aa009c3f508ca20d48f783dd00263a74299826d1d411de62f58ef90ef220c478c46418566093479386408803100492a530b833e3a5a3e4c231046a3a346fe87c5045e3a7a3e2c7c5222237f23e2c0f7056e08d42fac3f51df9113e32085e908610e360d681a51d42142c744426d88ae0e34417917f07b60e1c1368e98871b0ab433384570c8909b6959850b1d12069474b4013801a0ab433380f708ae019439687d510621264321851f07160e1c1c68013001a03dc22b80651ba2374c309844f0f8a1f2440c87770bea09b48b6835307c94c260cc8148a60f3bc4744509d8526428a2ddc5bb213942ae2e6862d21554c0e1ff89b09e9702ac0cb4eab8d9e4c0a753c057026d09d6753827504d63aaa753cea704de3d2a982ccc91ec2331a981c6d10da63252980d0931cc13cbe7a88f2e9e734bfc79c843f1d3d4bfe22284391d3938e671c8dbe87a715041e952fd88ce202a1e1c05b07853c661598f18a5f73c2c004801180220f62433c4b510ce13da025c10500952b2e1ab8acaa5f30ccc65c52f7820649560278088a0ab0d4c183835920a9449e35986c6a17312442a84fd986aa091c16b870a9e77431489390b89ca7026404e9254920310a4309890109ed241e3558906935b027c04e89ac8be32a6c12385f10ef5390630d8f3a9c7f464c85c4e039fb2053c7b548d188ba2342700d189011d37fe7008e3f1bfe09ac7014e3f84de09d47204e019c0238fc13d8e529e8b1b347a252f595c2146456f52f3813a027c04252f184b226f4977c2a101fa022a976c6cf0c1e446a93bd107239e015c93b47cb81e20782228c61d08a21f2c2cb48218e122082260ca6d152d00562608014a29b45342c852eb8ad64202974c0f10ec149de12c825d0429366635c8d988bff0ccc2ff4cf3836606bc80845ff99e63c6c93b912c83770d240dd85fea4ef49dc1bf4f878c663e1c36d502186a60d6485c837104824082973c0ab05454b9616e92e186b24376369835321b94b5e2e984e69c6b0e74283843695370d5471a4a6da5ae2a5453c83b315361e4c25283bb153229b4247904509dd2a6e97085d315354b8696b8a9514f20ecc29092e1150a1acc6e7877ea5c709541a852e1a5ae187454a52df861a0c7296ec61925b7123c33852d986a6492a96bc6c10b962a6c2e48a990b9a431442d870514da186424787cd0cd149d623d9274a5ab06dc1a648fb843a23ea713c05f00c2019471341cb8a92072a969c05f01de0a9c39451dfa55a08dc8ef52d18d6614b488c52cf8a46149c0bb524180924902966c05322e9394628c84b50ada0ecc45284291ca1137688b84b309b93d8625d8f60a1f7160c87d52cb8cf2396a964c11b023e143a77ec4651df94b1e072807ea58b198c23d86eea5870b0c13352c18d7208742d452bf88d6)) (q (ReplayFast.packedGroup 6 0x24117c3f124a23a6210bc4871d26135474d841d1d3e08bc74787c9042d135620584d504e23a7226ac41d1d3e49447a8444f82ea3a22223c45707e246d2117c41f26323a7422b8487011a20f419f8e930196033400e801f0f720ab433382290ffa169c22742179d36199c4f78e8b045e3a3c3e285af1d1a26fc8cc8787042d08be20f822f0f0e45fc19fc457011a26e441e80cb1d3200741f883870452169c1ed422f8cce27bc745821790c23a5a0fbd17f26520f620f3cea308ea3a7423d8ea1255e0e2c04b81e700ca4cfc2298dd11ba6085c0f781f71d1a3a44153826b262a1cac3da83e523a645fc77c83d907b617b426c84d508220cfc74b422da67e0b041628e971d223a8c0d480951fbd088e2be85a4817b00ec15693411dfa01fc747870d00d6467400282ad1df23bf47488f531d1d002e00581051bfa17f474986771d2a21641168e8f046a0aa474593410252001411785a70b7a3a6c20c86cd0bce02f44ef83f31d32168474681e90446458c386932b255902f609480bd1d42021c8e88e86845f19dc2238e94845b032c2df822c801711bc00289b50bfa3a4c154822f1d2a216474593410cee11bc094800508321b3425685e50ab2169c2de8ea11d3602f40d09329001508be237800510ca3a3c11a822f1bf926d67478865858a16fc47e4859821219dc23793348f870e3c98145fd8cee11bc0858437883212a21f4c5c5228a08a21f1c1a11f9902f62318e9b080a4d0a043c0bd07c6001404382bf240d0f8e0948029003200ac04f8e9d08ba3a6c2de8405136902f60359348810f3a2c74993471d1e3a5c1b68dfd07c6053c05e80c11d0a3a342df91df010e4c421f1c2c5269104a601783e31d360fa4744812702521f0c229846508c611747518ea11d3a142c2fe84368f873a5c9838e87268a219475093071d0e01848f6800524aa037c16082bd058a3a4474b8e931d4602540d493410e5a1f0c42c89f71d16156c2a249f7a4aa472c4328ea105823a441628ea3012a47b415e8e9326824c1c74380611d2e06a439687c310b2202c3a780df000a0db48af89f6a39700b4115515f835215142a3813f039921661f48e8907c63a6c278850b10b23a72790c1a91d2d219674b88ad1d1e4d347499341260e3a1c0d583e31d36136c016822b13ee089a005c00b10ca0f7a456d30726950fa69838e8707d24d22323d1ef1d390fa6016864707d24d044568e9287d3191c790915f05823a441f48e96a2bf191c9654f2187c63a6c01684651d460b141144647805a191c9a087311d25191e9838e870b4e3a5c2df8ea300c20f8c74d8465034647b4049872b0ffa0fa4748915f066e191c790515fa60e3a1c04981a3021e47b4030915e87d34c1c74380930346043c8f6806123950f8e01783e9269e0f8c8ee8e94a69f00bc2039108a69b0af492a46478bd2191a29dc53b0e514ce62398e9c8bfb17f4985c6e90d4d4c1e0028148a59700b41145255805a089a8f6d25523da3a8a957c3f5262e37f292ad1ff054a00b495751ff9d1e0ad615a8e96a3170adc751800508de47fa29dc7fb0a75451601883e9880e0fa2873c1a121cd450e22d846508c23a7c74d8e9d013e211283fce8f0b7e021a3b0d33f0ec23a641c9807d07de0fd474d85c507d13f7e22d82b90f6938d674b81a91d0e069498342ff85760bfa0fed33f00c627bc74585a7083e1b344dc85e51d3219940fe83f11d4223b4873422f846208bc7464723a62a119415980951fbe38d42d787229c6b0254159846500ca4cfc39687bb07ea001471a4fdf80ca4cfc39687bb07ea00142d38e35a66e0524743487188ae11cc0568e9d23de1ee43fe92971d220acc2f5864690db3a440f3873b8566462a056c5a7015a1c8e73c8e8e815b169c22b933f00ca00142d78ea308f60afc33185e91d2e1c8c8fe80e11d22026c0f680ad1d111c8e03483271d0d07f698c8e9d08e6027c00281fd1d26040c8fc86791d1e16bc75141fd8b4e07f48888e8d04623a3c046883d01963f7a0fec9ef1d164c2c39192b1058e19942d389ef1d164c6474e8457267e0194033820110da1cec74881fd1d4616bc0438e8e83fb032c23986730c0238d437481fd05460982436c473013e115c99f8065000a03844368e8f0b5e3a8c1618e971d220db48a2486d800a3d4c1628e911d460254135907e8e7702541359142801300241ec4723a2223a32002d34d0e46001474f873b1d3603741fb934e8e47001474f92551d1e1c8c22c8ea103724d2a391d34d24aa3a3c39180931d1206d49a54723800a1cec74d92551d1e03744388ea30b7a472474c8723055e0aa47488e9325963ce2391c73b1d3621c475185bd000a3a7c99f933924aa3a3c0cc8723046a3a4c74a8679080e21b2438c0051d3e4cfc39d8e9b24aa3a3c031819901ba21c415b87b5232a1d849a7c4811d314d2e9a38e86a67f03c407a933ea673169c39d8e9b000a3a7c06e933907ce39bc1c78f511d394ce639d882f880e3a6a39dc0051d3e495474780630332115c9a58e87036a06c474b8e891d160ad404980f50f6a45fc99c8dfd07ea1cec41784131d3200f410e87268e774954747934b1d0e3a5c15a8199036a3a2404980051d3e06c474580f503723a8403193391bfa0fd4873866508ae1ed48bf934f13be0f6c11983871d1a3a5439d8e98a69f001474f934b1d0e) (q (ReplayFast.packedGroup 6 0xb1c0048dfd044a39dc746836f0ef202f41b6866503fa3a2a112c0091bfa08dc73b8e8c83cf00246fe8e9907e600d400582c11d2202b41638e77265a3a3201ac00b058a3a8c23282c11d22025474b82a501be034403580ad268200246fe85a70b8616e411281e71d3a08a474c803d070e0fcc01a82788453091487d915083cf3a8c7488095058e00246fe84210bd60e2c3058035171a0fcc74c81e71d1a0a6c1358b5283cf04a40158e94806b169c2329341001237f402f8129000a08dc7468e9500563a641f983db22fe05143da81a91d0d00ae18a8efe801701ac05680091bfa001401a8e9f22e63a740158e9b001608dc7428e8c805700d474f806b000a11ac070802b0b8a10146fb400b806a3a7c03580ad001237f4002842103ce3a842368f5301c23a440058ea30bd608a412583ef017a3a347e989ad1215092e23680091bfa12b499288ee8453002c33e86071215079e01a8e9f015a079c1f7800b1d464c54156838b08ba025c9a080091bfa017c09480050f6a45fc114932907bd08a61569341001237f402f85ab0f061c3409480050b4e3f4c74692ad05d60ab42b2919106ce0ba433284a483cf117404b80351d3e02b49a080091bfa002c75182ad262a1bec39385a700763f4c7464035815a00246fe83e91d36115c0f385a70b7e3a8c15686670026001c11b8e8d04da1912003d341001237f41048035000e00f401d88351d323a343dc85a103de1e2c10a826905c9004e3338457001237f41fa93410e1a1c5c3d887d50025079e1f48e9b015a0b1c0048dfd000a3f4c746803b046e082438a878b262608a40f388fc845f0a9c11740ad9d2602b44568e8f057a0fa205cd189084902b605c80ad0d0610da122c40f095107f61f7922c815b02e474d80ad000a3a7c0fe8e9d048a3a4404e91fd23f23a3c0348e87001237f479082b50df9091674d80ad001237f474f81fd1d3a091474782af268e1bf49848e86848b02e4002806b057a09120fec0b90252001404f91f91d1e3a5c0f4c327261903a615d933081a70aec7a040b99d3602b406f80b90dca03a406981f706c60c047518e9f0cca07a41258e8e83d309a422980091bfa0adc17f82331d1a0a24748872303da07a2069c0e908a602b40048dfd05623a3c7938e8b01da034c74f81fd1d4611ec23a82ef1d423a748bf80971e1a3a5a0fec0091bfa0adc17f82331d1a0a247488e350e461bf40fe40d3801237f47938e8b01da114c06f80d901a6017c0948005240e11a48c58ea11d3a068404b87b522fe214498642ff801237f499f85f485df00246fe800b08ea191c74f42b181d21b94125d297227a0a82074c0ad01be494c17e8ea3001237f43418e9f07ea4cfc33291f108a6017c094800501d23a3c89e8e8d1d2a0de47458e97033e4a5c9958e91257a465499040e9801237f41fa8453056e3a541bc8e8b1d2e067c37e8e9d08e63a8443190c30fa502e606f80b901d2114c06f80091bfa017c094800504d21b9c33f828d052a3a44746809503d608cc7478e9521d23a2c0cb8e9701da067c158872b0e62474c987824b089d07a63208ea10bd64ce205cc0ad1d3600246fe81e91d3e02e492984751d3a47bc3dd871705de082205cc4531d3600246fe80ad03d23a7c99f83f50dea3fcc75180b91d1e0bfc74e84731d421c8c25f8e9085ff114c74d80ad001237f40f48e9f07ea4cfc7f986f51d4602e4747842108fa1cdc43841e9815a114c06f80d901a600140058683240e11a475182fd1d4207a474e42ef8076411c74641e984d20bbc74781e91d1a0bfc74885eb10650bbe1c582ef07be1ecc8c28731252e21b2177c129000a4ca20f4c269137e07a43ae91850e761b9c1468e9084130fd43e040ad867e3a3c05681f71d4616bc74d82091e123a7a175d32b1d15082605681f71d460cfc74785af1d36169c2038e6f25fe2dcc74c41f78cf2335a056c33f1d1e169c05686650cf21a0c17782f31d463a7c15b85af1d36101c99f800522860d9c0048dfd00be0f9c73784771d3a3a8404b8e97035a1ca4396879d10620d943218f19066e17a49088e90815b0cfc74785a7015a494c75185af1d36101c89685e4815b111c4178447067e3a3c175840b1d3e169c0568ea103ee3c6c2ef41f79d3e115c1f7933f04d200246fe8129000a163c1048e8d0b420a2474c8e91070e025474b81f71e19111e19f8e8f05d6102c74f85a70bca111c74d80ad1e35082611981e900761f0410487590e29111e2d385e5000a0f9c23b922508f23a8a1f3c06d07ce0382205c5a7000a002c75185af1d3611ac422840507cf00ac1f3433f8b4e39e2117c26b05c9085e15687b483fb4cbc74e4009842e3a8c0048e9b081626c400f883c8013085c75184871d264ac420e8e9f267e27bc74593071d0e06740308457083e002494d925122223a6474683f1045e1ed48bf833f088e3a3c11881fc845f02544768e91046241fa004c2171d46107474f89ef26323a7423a93071d0e04a4002800909b63a8411780931d1214e428582510a8908be4f78e8b260e3a1c20e8e9f267e121c74992b1083e115c0ce80610f6a45fc1178a15067e444474782311d1908be20e93171d3d00264f78e8b260e3a1c20e8e9f267e121c74992b1083e115c0ce8009045e4bea004c4871d264ac49838e87083a3a7c22b89ef1d16067499f841f001a) (ReplayFast.packedGroup 6 0x4c2485c5211631241637692750ddd01ee01c80ed02a201ea47ec095054e1ed247dc5210766407411648ed8c3a1884620461f8c3e310430a8dc291a3445c4ed83f8919318643ca48c78ad623220ffc25703fd22b61f485c690ff0d6493492c084e7195413948738c2635ba438c5731b311e2602d919a85c703cc171878903990d1e1ac834690db21b45508611155521b630b860f153d099e34f86a504cd05d60ba85128eb3066c3ac48678c36475a321c61d0c8511e60cd847890cb118c99b48618a32219a428c6151535211628d8f608bff46242ff483d812a4b4a13bc1b304ed161e2c785868be7036c2f9475d88061d72145c28b233d20ce07292a6906300dc963482f9dbe2492410c62313b9201631591b08097106c02542c182fe0b023e9c0ff074d1f263588cea8f8b1ab475e47b98c46454a176c62b05d91e76308895e8f0f184487a47838c3a28c23bcc61b24891d8630d92468ebb11ac2dc418181f606020f4c50b03d11d6607381c88e97068c95d400b836e046c0c2800a8e8b3e5c84744bd8ad612f239dc38f22cd13de28f90be867f1aa425a87f7120a1fd419f84f68e6f147c85c47339cba42ca393c56b0e4702f47ce822c8df70d6434c45098d4a1a743778509069908a609f82288deb1ae447d45fd91920ebc60144bd8bfa445a097c4b30d661474362887f10aa214c42e87db0fca2024769911709be12f42a68045033a052c09780f50e6645da135c61904d51a661838ddc8cfb1ab4402465f9e661b12324c4b5205613e4323c12b1ce1190e29090908c831b7c81783828c0f15ac6cc45fd9f3a16422fac353223517c630d91c68bdb380c72f45eb8d561ab468645c3842242922dfc095234116e62b28872880b01641e04275880a09d475445ab820e078a29cc21d0a6704fc19744d98c2214844af44d59f923d540a78e48868340a41a09032886f10dc37742238c4a088a25fc6d3060e211a257d123070112b628f912088fb06740e4447982a23e2a229c56b0d6e1a62227c5bf232d111e36085410cbe1baa21bc37f06fa49d4376417b82f62b241a98ac682f70d5c1aa8ada82eb05d40bd81b70a1910967948e74881722347be4405814209d47a4827b1eb90fa61cd9108803b0074016813687b73fec1ed83ad17110f9e09a81330b090f6e1d98ffa871b4474362436f8d821bba1b2cc65038a313a1aec469085d0cfe21c843d1f550cc60c9805103210bfe02b805303290bbe04b88d085d723ec4108d9885d31d2c10880c0858b046c0bb42c1823606bc0bb42bd9c5a0c8215ace5920ea0fdc83742b185620ad471982331f8d0ad611b82311c610ac67e18e2f046a3efa14dc62b118d09e6016801b04290136026883c84db189c12c82a084d712443344227826a089a125c6c505ba46f2122c64913a508be35d9278845b0ecc4524229a18a054c3a0885c844f083c4f642258d52148486642178c32486a0fec517244e153434584ae83f3027c2398fb683df14b46f841eb9ee63c8c0a68e6683d306dc67241e78c5612a20d4c30f026627c2098c60f234904a63198668818318b42d240bd89660ecc056c5210995021e00d813323d101fe30d86330ae617c201ac459035a202a015c0f3042d002607a8130800f01548e14005800a47fc00280c11d2e0aac03f8e92800b001c01a931f006a00240028007021a021c74e80ad0055021e9838e870012118422f8086800b00d40568e9b000e032c002810b22863a7c751845508e23a72056d3071d0e001c004845708ca118c74f8331010f3a8c0438ea0806b4c1c7438e97268a00d47498e9700ff00246fe913d1d1a00ec0038e79260e3a1c0838e8b029e042c74f81a901c6017c398929703f23a442e19321232a1d8201ac0091bfa00d411b8235017a3a340f78e8e806b4c1c7438e97268a00246fe803500763a340f780070196089a01ad3071d0e3a5c0d480091bfa017c00380e3015a202c38680351d32032c094800522824cac7458e8500fe3a3201ac0091bfa00f401a40bd800e032c0048dfd046a089c7474035800e038c0048dfd0252001401a807b06620baa056d3071d0e3a5c999934480ff001c06685331f4a3a6a01ac03d07ee1f02015d33b1d35004e2de8fb2800f001c74b400b8a0605da003c0071d1e04a400281e8800f02b49a080091bfa002c15282c505823a8c7488e97006a3a7c22d866700263a6c1fa807f1d1a09b400385a70c89001e056800b058a00d416380071d2a1b342f185e50c521a12009c007006a3a7c00580df1f4a171474c8e6f25fd001e00582c51d4602b401a8e9f05823a4474b82a5268200246fe83ef00fe3a34015882f000e169c73b40078cce004c003402b801237f4056934100160a941628ea305823a4474b83ef00fe3a340f780d100d604a474a84071d3602f411285c3005502f674c80091bfa02b49a0800b054a0b1475182c11d223a5c1f7807f1d1a00d474f83871cee00246fe805f025200142d38835028a45fc1168e86806b106401a407f812a017c01d823704d607ac03f870d0e2a46743c58ef9237e08bc171835d0c6a202a01ac0350e8a3a6a01ac00b05823a4404a8e97058a3a8c15280ad268200246fe805f08ca079c01a8e9d22a20e4486f85e91b520efc1c6805b0e563a348e98ef8806b002c1608e91058a3a8c2f5803508ca3a5c06f80ad2682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27cc01082310256258c19089ed11a61a940ba88bf00d2019c6ff8275040a053480188b10852227a118c0170046085406b8261018e02cc0fb806b00ce0084118813703ae0ac411b88eb116e229c8a788b0846f24dc48f891b0a4208ba118c06b00ce0dfc11b8e130462385211bc233046e3c3a1bfc06b00ce3c1470882351e0d0de61bc88b7218a21541bf852b079a12dc2938882896f10642b343cd83ee036406b8021002e008c0eb85610dde0dbc37881370dce1a7c33189450642189410a437f8fde1f6c44c837f079a227c29186e70dde0dbc378869d105d0f360fb85191106149c0eb864886ff1fbc3ed855b0aa614f444f85190c92220a1bcc3790a56156c2a9837f0d6a431442a88530fb61fbc3f2853d079a263c4d785190c92232a1e6c13f09be12ec259899286ff14ac4e389ab11be1f9c29e89ce86f30dfc1e690c510aa0de44e1898f096e11fc4f48779123e190c31689b6896f07dc76388ca86f3431442a87db03ee04fc20c84131d8e12dc2b386e706f203640638069004a005c011808b081610c42fd86250c4e254c10a8275123512de06c80c700d2009400b8523085e022c20543cd83ee106476388de86ff035c063806b00d2019c1bf8725079a12dc4e3472583ee008400b855b1df6252c09b43cda18a0fbc06b80c700d601a403383cd096f04fc7aa8e23046a08cc20c84131ec63d347b98ead1ed90f3642e874110aa1f6c2a3806d00d2263c392889d127e12dc1e68f6e927f04f47ba81a102a522760fb806900ce04ac70b81d7119512de2a381f700d2019c0108017096e3c9449f89968e4b01b4035806900ce3d5481b8e49207a04f40a684b788c612da1bfc06b00d222741bf836f1f2a1c921bfc55b06fe07da4b4c9330429259e2b584b30f89258e0fb80c7002e48e44f580b292a702f4469493f83ae04da48bc5290dcd23ae034806704ea053c6ff41f7a18e07da29ac59f0dcd133e3198866896f21bc29a87f922fe49341ec84b7099d239e20c925c905f20bc28648bd9206173447544f399ae242200ac4f3002922ce30790d491231ac430786330cbd222636892888fc718b44d046738c623f5a27bc61d09ed0dae30e92ea83ef0dac0fb8898868f0d4c1a343738c3a446a0fbc36b0ce622dc1b588e703ee1f8c1b988830406227486488550fde1f6c29388910dce159c306847f093a22cc3f488889123149c295853d113e1e8e28c864886e70dac0fb80d5018e06f40ed88bd113a432442f87ad0f460dcc0958353239e224245ec3591122473c0bf8e628f47432442a885f0fb61eb43d18ed28fc7151c33984e88e4b1c947aa4743834207221b5c8e70ce6245c1b587e3117a14ac01080171df604dc3a184e8917b01a403390c510a61f9435a899709d2263c29e813f132612ec26f47e386d6245c77d812b00d2019c33987e3132e13a435a853d0d8a1b244d78853096604fc45e47e38042005c48b8efb026e19cc274852b11ce1d0e20c88ce86d719cc1b584e88bdb0c9c2f6436b8ce626ac29089171df6008400b81370a4e1b9c30686731356245c77d812b138e3b4c3f187430fba1ab40fb8efb025601a4033806b09aa17b41938dd502a60dac3b849178ce624fc4e38673127e26ac48b812b027e06f40a989530e7d24fe06a80c703b6245c0bf812b037a07dc73186b50d8a21743a08153027e250449f49538fb61484769491781aa031c0f1831f0ab61a7c37748e789d619ce06b80c70ce6173c18083c903ee01a48dc8003224a49bc4b9889585ba04fc7b146738ce6225243ecf5910fa25ba339c5d5079207dc06a80c7004a46e4339820303c639ac0e284051e563d647ed4673879246e406a80c7225a19cc43a8efb1342076a44ad12d0792178406b80d90cc6135c31288750dce26842b092a090eb008400b89a1026d0f2635e83c919c907de4a9887512c622544b686b103ee177c4b488e701ae031c1808ba100da01ac0338e430422245c30d82d520e240b42d7865e912b031c473887512c62e8406a806b00d2019c10e84e3112a078c26a49618d6a197a43ac87503ee25a42e985cd12da258430b86b5219e15b466b896690eb07dc5d080d7018e01ac03382011366239a0fbc1f712c617444a941f790ea07dc5d0831d0d3e1bb243ac9530bae25846cb820110e9368e887886e90eb1ac443a41f78c96259c2b9863112a62e8406380170046239c10e8d990bae07dc3398eb3103625842b782149b2f254c2ed896c99d7184483141298c1e04a25d0c3351742254c672c4e312b52e862958ba11e3625b266bc06d00d6160c32a8f9897431b0c19a431182e209744e583111741097635289bf04ba0d421a4c6a706924ada664c2c3085e11d406f825f0c090b0e301860905864ada627c48d092231b2601c6cd200920de41b866a878b23541e28a769713148c26347818f02214256dcd970f56356a283c50708e645f2564d095210e10fc76d4ac79b82361c4228da2953710a48544a318d561ab46b44a158a422c5a4fbc2dd05ae2ac2430c42910c1277e1c3806508ca46024eec4bb1991276e35389bf898a130c019488d9a0a0d6465b440b911a102c75884451f1126d61b6916c93632f4c5ab82d716fd116e22d86670931240628d85730c662402188c42d062126b612c834a8e1f3b8c387807a92bf024c87e4925880e17823b1d1350ec6) (ReplayFast.packedGroup 6 0x8de1138068832f3e7405e40d581aa065c89684e484073734910869f0d360d340f4860281ab1b443678d250c96349c32a8d230c62035465e86d106c9065e36886cf1a4a080c35e8d29046e18c432581971a4d08de101869f0da21b3c692806b046e096c1a5423780061b443678d2500d6080c34d844d1802035465e86bd1a521b046918d170a8e25dc4ba89790d0e1b5436c85ad0de2150c07080e304aa199416b8237032e1b1493582b906be18e442a885f10161df43d6874f06ee0a0c31285dc85071b5436c86030c0a26442178241005e0a0c0a284451bae04fc0e442558da21b3c6928d270c46095211bc6870db21c0a101c2970da208dc1018d29225a1b443678d250c4a19542f04365970a0cae36a868f05ba20dc6cc42978da209564d08afe846f1b443678dcd1a49080e36886cf1a4a080c6e68d2684071f340cb41f78b123faa0cbc6870da2035465e86d50cbe0b745c240d5800601ac36786870daa1b448c480d5032e14f42a185411a4a07dc69482030dda3734318865d1a4e038432f81d9084d080e00180d5032e14f40fb86d10d9e34942a0854300d6462434f86c10696096c07081d90702448c2f241f7800617fc0354197800601ac2ff84ec81b3000c2ff40d580d61b4406a847f01b2031c7638afe81b33c6c27640d59e3613b403586f10c623c6c36786870daa1b440638d251a5248849368d26818f1bbc34e836f0de23b7480885230a0a1432035c6d30da2318c0638c650a7a1bc434386d30da2318c0638c6501b206f406a8c6f0d8a216c382925d08fe1b3c63586d500d5035636986d118c6031c06a8c6480d718c4325806a818f1b4c3678c6b018e065c0fb8c6f1b9a1b04634866501b21b5c34986870d1e1b1442d885310ba207c3c6880916b208746cc832b05724a3c0cf879e83ef1b4c3678c6b024a065e3698c6d0d9e31ac62781f718de065c378852b040507de78d912d0a5618c40fb897a84071b4c36b8687223231ba0cbc6310caa31a489a868d04d5036636980d918de065c78d41f7a46609aa0cbc6d30da2318c630853d18ca14ac36b8691148220042a741258d7a373206cc6d30d9e31ac09280d9244104960cb812521ca1a1c36986c510b6207c3678c6b01b21a3c37586310caa31a46cc8b58832f1b0c36986d118c6148c27741258da61b3c6ef8c6a81b31b443698c630dae1a1c295853d1f8a3192063c6d30d9e31ac3688c630d0e031c63780d90a4a04943738e810c4e31b45eb87a7072904963698b59037a1b443698c6301b214940638c6f06ce1b3c63586d514820d94740925d18da11fc3f440d98da62b7206bc9d52441031e3698c5f0da6035c63286cf18d61b4463180d90a4a377c06340d98da6290406b836706ca077c3668de281af1b4c3688c6301ab14f478d40c78da6319c2a386cf18d63a0462784a507760ecc6fd406d8c461a12035c66918d901a60018eef125609544df4067a2d6065a012c1af02fe076a011c003026a451a010c1250289005e2128e068007000c0fb80670666441c06a8323004201b400b924f03ae149c43a831d018e008c92e8f150f0a064a011c1f700ce0ccc0018323004201b443a867f09c638aa010c4d700cd000e0fb80670666000c011802112e5008e1e48066804300840358023004a04fc77d812b00ce01ac4ad82030ba608042ed84190bb213cc4fc873f0a92054a012c0670ba6226445585d90e4e229a011c20300ce256c296852b0ba6036406b80d5018e005c01181dd004a227c82b85db0a4a198c2ec90990429009606380d503ba019c4ad852b0ba6036406b8069004a005c011813f20ae176c42c86630826176410a89d9213237e4292842f081501ae27180668043008400b84e70006225c0358efb026e149c14b406b83ee075c462406780ce2444035812b046e080c86288550fb623d478088f0846f019c47881f700d604ac03389110042005c09b81d70d6a1b2447c90c510aa1f6c47a83cd24b901ae274806b046e019c45d423783ee035c06385272472258c11b86e68e4b1a1c34886968dcb12cc33e44f3901e1f6c2798f01138626dc7c989ba89e7266c4d38f9313390f3606380170abe15944788521017a3b4c45d88ff02563fe48c7406b89d20f3403583ef00ce036406b80d5018e00940108017004613cc47f88bd0bae1c943728527259e148c04588f9085e20bc042909f1cc6097a417c90d12121de621487ea8e4b035c0638069002e008c3738ff90b3e189447180b304c23b5413a44f380ce0f3427987248c9314ac47244f38c921ad47c184f28e4b019c481900d0c930ecc47843cd80ce2442036c1f70042005c8c1813680d74494033c0671316019c00186b500da080c79885270dce01ac313862d130a21f47c1897c80db019c8c3406b8c1a000c03386b500da01ac48c83cd1312431416a885b0cbe207c31886490c4a26146cd857b1301192603385e6879b000c314862312fa453c4c2437f92f644c41354379896612fa158c13f08150a5e0fb80d7018e005c01186e707060a544b482fc80cf019c2744237852e0bf2118c30704360d84195406786f2019c70781f70ac22822033c3790bae009401080671712005c29381370a461b940118215064227b434f86a31992237c45f88d3229e2362033c3790dce24cc33f80170046085406b8e8104c2031c059802501b2)) (q (ReplayFast.packedGroup 6 0x204c46a8b04846f149c4f58e810b0d03565808d3700d2149c0358e811c1e1fcc6028357224e3462034c069197203546898d0d1a1629a40e28b810922185c16e86711082202439b40d580d22bec0348cb909d604946868d071342344c30b89710bd601ac61d823717fa18bc1ab80d51a12146c25d87f7078a1fd42958e6302b213e211bc97117020b741b2853d046d0d9694c8d11062229a468389a11a1246bc21483650266051409f872486cb29a468389ed02920a5409f8f6680d301a41b28cc519821a2c275436580d233145778cc10c2e32ec2598521076602f43ce87df1986204c94c859717d208145b6431186164b5478d406980d22c1c03485211602185c2f5806b07660c4437987f70ee21f84408875e862301a458081250616148457e84b30f3a26b4582406980d2139a055c003044e462418586bd0c4e09644e5831102da0d9426b860880d313ac034873f015614843bf40d5a31214f406a477f934218342f5806b0fee1dc43f0881107661d7e88b8bff031e2e0a1e2c00300d6415c318865b2136244a055c52100064a64092830b02d230ec8c48527134218342f5806b0fee1f8478d853d0a820f144c180e11b6a3d2a034c125061605a41ab873f077605240348bff0ebe28b2034c125061605a40a4873f00064a64092830b02d230ec8c486e10a4e01a4295853d0a820f144c180e109661aec7a580ab0256064c26681590fb21fb43f284f909be04fc5354069824a089c94c918900d20f1425986e10efe1e7453943c59a3a0f1468b477f87761d7e09f83b30e711cfe68c812514de30ec78d872f800625fc293852b0a7a150469089830fcd1c963668f708e070cd48e746f395962bba36bc53d251630742884197832e425a349c4b30d6e15ac3e246918a4a3a0225ec3b309791a362b586b712ad049627384eb0d7a2454092404180821442345c66d197d1a262b684be8c9318c432446878dc20ecc2ff86890d163ad4739466d8a420ecc30b8dcf100620e44bd872f04d513de29083b309ee1a243458eb5114917fe321877e8bf306f492e458b83e220822c4c69f1b9914162b98994867b4b0c3764303860a0c720afc66d21610576022815c824b14140af81250bd60c0c6848c5f1a1a344419e84290c3a146c03585f90bfd0c0e282815f024a17ac343858b0d1a0ecc30e806b0b9e348c18185888d1b0ecc30e83c5096a01ac2c485cf1a711a1e290806b1a42319c69984b50c2610a482885f98ae617e2336c781102d18e618388a08bff173c68745f9860e1ae441483cf104e48aa2c5cc63078a31aa0fbd17b03ee2082282c50502bd16262b583070d724532282c7930bc50d0e2b68429096a0ecc28d8a9b017a1f143ef83431f75135e28286a6886f000c21b415f89ae19b40af8d0907661622279c4b30f0d0c0e2598d1682bf19b40af85eb0c720c0c1e28d13078a10a428d806b1192241c3f686310bf2415a181c15f0cda18e41e28d1312e210a426b858b235e0d4c2798cb915f6178418184a50bfe342a31cc51b0cda135c726815f0b1601ac68883b3096a18e481143038006111c35e89a1060618ba31cc003130e1af41a98639198519b626b815f0b1617ac6868d330cda348421484b50a3634d403588c921b2206429586db06de34c2336c00312fe1af41a98cc10c730ccc21b45ff892242522c5cc6b18ce317c63183c5876610a4728872f07890bfe18387b682bf135c72685eb00d60bfc6848c5f1a22343468a851b0852162c68786c102be1e5448387ed0c621bac2fcc52b2252341a0afc06b0bd634246888d0d1a2a0c1c35a815f067b12ec683415f8ada10a43af876f10461fd4340833d219505760ae815f22b9162e3f58d12866310a41d9868685ff17ac26b82ff0b160cc41d985f90b1334942c488d48bf317ac26b82ff0b160cc42908e4d00d618e42fc85ff06aa0ecc360866d08521a1e7289131078919b600186c1130e34f46038b050d6a13dc696844706070c0c9318f3d0c9f06dc37746398a4217ac03583530bff1ddc3b8881310ae0ecc46a822d0de634f22fcc4b50a421e7466143318a4239340358d211a6634dc2fc8cc1219a34d469b86b50cda1b0435a8b01085212d40ac833d060634ac24892270d8a14ac42a91550dd50c0e29386e703ae0cc48508303070117e669084b506a643642eec52b06dd162e2908c6b18ce318c25a879c85ff39342c583b305fe34a443c8d2285ff148425a82ff0f3a34e22c5cd211a6634dc69a87791a61162640a87e1017a345a2a7c9a109cd00b60168cde8a0b1a748be850724e513ce1a992f889af179c2f084258caa44b21e4c47f0a563b1a17fc3b3212e3fc440a429786aa1f2212ec6c10caa1bb206ac525000605c417f892b026a0972035c06b01aa3c6c29e84e680d71b3c21280d500d60f2469c86c10c9e0a5a1e4c06b0d9e109469e8d1101aa0f2469989330a4a2c121e4c3b3079101ae06a806b0a7a1392035c36f084a1b3c69e8d1101aa01ac36b8d39226a217439288090256135c295853d1a5a417c58281bd1f45135e27280d500d6148c37786f10d3a1a7c2868e5b0695109e100812b13d9109621284e485ff27b4185817105fe272c8f4442581aa148c29e806b0dce21ac1e6c5f90de10f2636a868f11ee44d21b2c0030b150a5e12a84e485070b5c5a3425b8caa274a12ac53d0dd5) (ReplayFast.packedGroup 6 0x2dba28ecf871f05133e0e2894087cb147c6ae43d799e2017428e88ab135a446a170c995166509262ff8ca6822f18543078bf8802b4314429878d10aa1e5c35a86a9060e0d1c79d8249097e4a3408b8014845322f41ac89491865088651b87ff1495087e4448d5282af36f41e88d32825304fc86288530f1a1bec42e874110b61c1440f86b50ae608841eb84cf0ec618cc44881290b660b84031821f07ca46fc0df87730452055c8ca80390f810f5e2b9863d07ae16c2110c5730c7e08824edca05163a2bcc37d8ae48bd72bdc0e28b2c8a7f148c29f445b86a617aa07bc0f708b5072e07a81ca93b31a7c48a4277821209da28bc6a914610cfe28b833e85d71ae417549d580be4502177c06505dd274e28e911a939f172485545ef8c1e17ba229c6ab08a5271e07993228013068400449c38c4e4bc20e5c1a103950ba675d82e88e5f1cbc47b49c180b2493a4dfcadf06aa2b324ddc79b24fa051a4dbcad506aa2ba24d9c35706a628a24d7ca0106a627fa192c56d06490de635a86c510a61e3442a86e10db21aa42b689af06f20d54628832518a50de6354898317da0de45ea49af8d6a15b436288530f1a215437086d90d520d5c1a9898317b60c96259832519d526b64c38bf706aa316a4c3c35706a62f8a4c2caf506ae2b5248ccc85130a24641b7491192a61b844c383530bba24424d5c5ff1ca9269e63d835319a1267663e835319a5266e3628855101e2fba11bc69d046d265e1a98ae8932b17fc58a49939d56435a4c7c52114cd1326354856d1f06132437f498b99a635bc60b88bd18f9262625d84be930b320452384b31309261e6388c73148612ec4c2c13f12e5260e5f58bd918161bec51741bb8d8221ac731836f03761bb24c0cd47027e29fa4bfd2d506dd25f64ee8cc6918b23145594979972648c45c849779abe48c46a447c5896a1f124bacb171da62c7a4b9c5dd09bd22d635a86c510aa1f6c3708d43099a1b2425888b51ae925c6572835515a1255e4ab8ae492df12cc25f885492db336c7698ccc92d321bc6ba496380ba225a4adcaeb06aa2b5a4abc35315e5254e3608914841b08340f7416b819205aa4a2c5210a3e2e523c2c02f028d198622388e50cc21e1249fc52109a524de017843092572cfc56b8af70ffe2baa48fc5211625246e2908b1490fb148443e49198a5621120e1c1c3070107de1b78543250207da154c2a91fb9244e2b983788ceb15cc59841cf8192073c14d81b7070219d43784911a60a3342486c573085220da484c6d30d9e2d9a483c5210a36353a45fc52118ed225e45f8896920b359460887ff199921ee28f887a92072b4c1aa8ae691ff0d5462b48f987661f1247bc31d064604d439248f580460c82478c0230e4a0c7a475c52115e114fe0e9853e91c70c2c88388490695237e18e831f04f23a9a0f7c30d03dd23662908ab6906f0c1c41b48d397922d445b288bd16f1232e28d8b268f9b24543e648c98da61b3c65941758a4605d2462c355156122fe1a9835717bd22f61238f3a917745d485048b79b520214458c65b085d22b608e813685e30bc493048738c3221ca455c6d30d9e316a453caab0c2a28f2452c51f0a42356a450c5210a3e357a44fc62d213d227685e8b548a7f14fc2b348998966429a44bcbf306aa3162441c031003e085243ac6d310e921ee2908d5882d7073c292816b10f52206018825e8a2705d408d851290fb146c58644c586ae2f72261c4c3098a10c47e0851090f3007c7cd43b58da60ed201ac2ab006921d63678ca68cb3046c09b44ab8c2212aa1dac35521ed0eae1d583b48caf195c32c80e090831aac84045458a8a1bba101c64b0c46080a1f6ca090c9648841f6882a906f091c79f482fa58a1bb22c2c6c10b0a1a9a414c0cd01ba076a413cac91033206421d84391dad206684284451db1005e00b88179cfe10e42228e0a9003150c3fac6630de11f36943817c80cf019c0ca4699848e18cc0988fa710cd17ae1ac81c513821a622d6c51725a113be123870a871b03f418042378d421a94456412584f62d1a034c12500d2036427541ef803a0c82063c2f7018d03560bb82c504f227b2063c38d0ebe16b2055c53d018d01a606a8cb9046e13bc6868069024a17ac68591d915f618745c0806b14d207148328bfd0c5602ac77b8d111a1210a40f78d068f4f154c82b44ef89de08de092806901aa343411b8afa81ab035427340038006276a3cfc003137d1e1e001890485d3000c17441f9800607e23c2c00312251616001858487cf000c1f344af800612ba3c0c00322e5001e00180068eff000c77f42f180060bc23afc00313e91cfe00191c28e5f000c7764725800644ba379c0031e790d3e001834e853f000c14f468b800647f2329c0031f7115d6001888089af000c2ba44a38006260a24dc00324250e360019122848b000c86d40e1800603820fbc003093500ce0018032832f192c12c81f681ab0e34092806901aa091430e8afd0b9e065a1e2c81b1b31065e58183b3032d0e36092806901aa09145804365904a206a122c237000634644bf86bd0ca60c44537872f09450356034812501aa330411b8aee83ef07dc37540d580d2049406a823701aa01a409282450c3a14842f5806b0fee1dc43f08857161214841d9838c848b1b7c3798e0f1612148c1d98aff10f21eac58187df048a))) (q (q (ReplayFast.packedGroup 6 0x88435a86c510be1eb442d8705103e1b0c19a811702a6183c02382fb025201d616e8d9b0cd618dc0df83770bca0a141f7841f080e104c72c907120de01d44ef41bf86be06fc1ba41298d8613ac1f780151286045c0a980470b9a149c09482d706721b9a094cb4b02522d4219cc6c31122234c2cf904e82a7005436183770442045c0a986b50d8a21543cb83390882005436786c3066a16cc30a85211e8d16ce49a8c23188a1cbc09f821d006200bc11581471ea9110617d86c3066a262c60b8d49239e0b4409f879b1ec50ce63678b9d16aa22743ff8f4716d214641858f17176d054e08b801504421ad4362885f0f5a21543ed87970d860cd431682110b86387c883902102560e8c49f8c7c822f005411086b50d8a216c40f86c3066a011c17d8153022e366c361833906ef1734275433999ba25945fa813f0e5e0b543c28f62822f0054023822102a6045c361833511d21cbc01786b50d8a216c3828855104a1b0c19a814716e204fc27584130b9a3db47c38b7882a70bec361833512d61cbc018802f16fa1b0c19a8ce1028e04fc7b184eb083e1734711822b046a3d52023c9430fc6005611086c3066a250c02380150d6a1b14429878d10b61c1440f8af3166a183c55e82dd1b3619ac5988b110c621b0412a89db164a49948e74015808e088435a86c510aa203c36183352162080400a8a01220e110450540158d6a1b1442a880f2162080430880471286088442f87ad0d860cd40a99107002a0ce497688d905ba1fa41bb837108fe06f41ac925d25e90c0e55988bd1561005635a86c510aa203c8588201220e184436790c121ae0c0c00a41538d6a1b1442a880f2162080402386c3066a054c19c84c991d64bb219cd1071355054e023822115ed011e11086b50d8a216c382881f0672011c0a9886d1542287c16e8d9b0cd619cc54e41538992011c19c86b502a616cc97688bf060e0d644c790528b67011c19c89430d6a1b1442987e510b6207c42a87ef0dc20d4c3b18b631b3632944a9891882a71324023894304421ad4362885d0e821b0c19a91cf025616cc9768907131e054c0de88e70bcd16ce3618335239e04ac82782290616462419c84c90c1e011c4a186b50d8a216c382881f10aa1f6c37083570b660b746cd866b0c62171c76988b48b8f30446b1820b0d820f9c7cc839b004516ce5cb8ed317491326023833904421ad436288550fb61b0c19a8d670d9e184c290911b06a632a48e7812b1da6361a023c33904421ad43628855101e1b0c85888d50402413c0238e4b08831ad4362885f0f5a0e2416e92d90bfe290a1c4c5ff142d011e19c82210b66184435a86c510aa203c85882010d860cd4827831d060a011c3f488d50d9e0e2422090d68713088419c85b30d6a1b1442d881f10aa203c85882010d860cd4827831d060a011c6cd89430bfe0d4c35a86c510a61f9442a87ef122231e2023c6110d6a1b3c4c180158d6a1b1442a880f11aa1aa4367856d108e0e248588047104a2134429878d0992005463e45b38d6a1b1442a880f216208043618335063a0c1482785b30d6a171c4b192ec8b8f1ad43628855101e235435486cf0ada211c1c490b1008e209442688530f1a48bc26480158df600522d9c6110d8a214c3678b9d16d213242fa43399286088435a86c510b6207c42a86cf0d520ce467d8b770c1e366c67b8ccd0b661f5c28c895319cd16ce29386b50d8a21543ed86e10b8e16cc44b836f23e6150c29e855b127916ce36183350b66473a2e3c6c3214a16ce095896c86731ad43628855101e42c410086111286088442d881f10a61b3c36183350d520c7418285b31226366c19c87d70992333c4a9923a86731ad43628855101e42c410086c3066a413c18e83050b66216c40f89131b360c34351869f0d4a429435a86c510aa214c3c6880f11aa0e8c412899b00d217fc4ac8c51199e008c1f083a1084229dc3408631067244dc2e34983a1ae17fc4ce496386a617fc5ad49138bfe334a110c6c3044213aa482c17b11570c2c88391cf11560d32110c5d7044122ae109865884cf0844133463d860e14e2176ca11117a283a110c6c3066a0bb4110863d0f822bcc57288bd15a11f0688391cf00ae3864435463d84421ad436182ed0d8a21543ed86cf066a250c31e89571c1e145430990d68c7b473c707812b0a462c444378b24855308d41544229a52e21aa110c6b50d860bb436288550f2e1b3c19a863d06f2088411488970d9e268430690d7117e148448242298d6a1b1442a87db0616473c4e6834d025618340b889071e8e30444378c2884431ad4362885f0f5a21543cb805d12c608841148bdf16c63a9464d47638d9e184c63b835321ad18f635a86c305da1b1442a87db066a1aa4666863d18b21e4c66d891319ed18f6666830b239e0d34095817110de339a1bcc62b05eb26844a142ed8d6a1b3c36183350c220de41768f831f1a0804883817b21ae23641028e1c85db0de435a86c3066a1b1442a880f21620804133d0a5063a441c18682ed00a2022c31580cb05ea099c14e43798d6a1b0c3b18f8d040228d482783050c7a4314429878d10aa1e5c35a8f8d0c221b3c1bc90d70992260c3ff820516b51d8e35a86c50c7a215440790b10b6608142ff8bea8c7b1b0c35a86c510aa203c8588201146a4294827830d05da063470745b38bfe) (ReplayFast.packedGroup 6 0x108c5a044419d8a3662211c3330ba61af406c841d811e10da1f2cb9b043a35aa1ebc3b113c23cda1dbcaf502ae2d021cac76b0f210e1609f8f5482af055c27343779c3e08441afc9c106450ade356877710260ec42c886952045055e59f83331376055c53f8d1113022e6c24780791ee610747114157856e246c19989bb06ee055c106822b0d7a0364047835f0ac227bc3c386e70b3e390c560435f8706121c1af8ba91512362c10e84d486bf0d7c1c28ac086bf29cc552848f06bd0e1626a813f043a388c03c8d3882af36146998157091e0de61d688d086ef163c2f042b7866626ec15b8a7f1a2226045cd80791c46121c4f78382856f172c7268b330666172c1dd891b13760ecc39c83770766172c1dd85650ab627bc82290891cc2116407882b7091e347215bc1ab0b4e445c26d87df2106204c13885c50b7a16442cb9085206a422c2b88097056e3afa1bbc3b31b9e20e46fa8383090e39848498a8914e612cc247864120450dd62b588fa86bf0eb41e888d0865b146c56743039576146455b42db8d660b6a176c52107c90b6e46b80c0857b203c3ed85910d2a134211dc84f04750ace248861904d61cdc4bd8671251e0ab40d0915884cf0b64724424d90de1eac09583a3057901c603883530989092e1ac901f0b5108c6729857525ce0382114c69f061e1f32060c2110181089676e88690de1030606091168443213453b868105661be20dfc5ff18e9050e16c8143054504a61088ebb1c3e0c741db83b90e49030676983a3025604a4060415393ae25f20a0c6cf0ada4532094c6a313e101c647f8bf0808f3aec10881a913e21a8c186829f0181005600a86c3066a1ad4362885f0f5a011c5318a2300e228ec168917906b2293c11488e310d6398c15d8ef1109501c600a804714c6288c361833504d222bc35a86c510be1eb4429878d10aa1fbc3cb8071149e0d4c1838359068e25042d48f3b04620cb41b889c50432093408a82db0ee61dd42df917122d21d540a081630392108c85b40718d6a1b1442a8a7f220e08443218a9e808f1ad4362885f0f5a00543618335008e04a44c2807102a60d6457488ab0d860cd43e0415386e22b041688ad48253011c35a86c510be1eb400a86c3066a01c40948ac102a6099c1704153932e2ba41ac837105ba2cfa094c0470d6a00543618335220e08441704071808e005457a40478d6a1b1442f87ad002a1b0c19a804700e204a4112898702a606fc12582ed05f608841ac8be319660b4430d8def0d8d092e35a86c510be1eb412591bb22f207141ac8c9e84972f8c2678c36837f06fc60a4153930e1ad4362885f0f5a2d9c0a9835905da25245df42258d860cd40388129008e1ad4362885f0f5a005402e830b0452473c1a682ed02563bc40b882fb044a0d5c125822105a241aa125cb9b0d922ed2112cc150d9230b2110d1791b3a0dc20a9cb53179e2d9c16b924a82531b0c19a80150d6a1b1442a885f0f5a011c038822102a61df43f98643178630f4168917906b204a465342219aca2e6c60a8587037f45e41ac8c7a82a7261c1ab8587187901c602386b50d8a217c3d688550fb61e5c00a86c3066a01c431682110b86387c883902102560e8c49f8c7a80e30054023837900e21ad436288570d5239340a98d65111214846d0822521ad054e35a86c510aa054c32186b50d8a215c35482211ade0b743f488891f6211fc2fc8d5280e31b0c19a80150d6a1b141bc86df008e0d4c370885f0f5a216c3b58303178627944f18d6513ce370465382dd0fd2441c8e781bf09261214100820b0256008c125823f0d2e0e1410c821b00e212e48ae43038d6a1b1442a8643002a1ad4362885502a61b7c023885f0f5a214c3f2885b0ed6203c3618335134626944d38d6f220e473c16e87e90402082c01181bf216a197c11c823f0926121424785970b260e1410c821b00e21a5481389df09c2351a112c75b10e908863548d5d111207146a989410eb631ea0a9c6431735011e35a80150d860cd45bd804717ee0884668815305f6340416a861b1bde08920a9cbf702a60bb431083d685db18a44d04221935a0c2c8e7834d025605c466886c919d1011e00a86b50d8a21543ed86c3066a08842e18e1f008e3342110c6b502a71b1442a8cf90c863342094d10710d6080483e407580f23962023c12b074624fa00ac221008e00540948a011416183c35a86c510b61c144fb88910cd619cc5034015808e005411086b50d8a217c3d6885b0e0a207c361833502a6183c176812905f601d435a8303120a14549764303860614d488342ed82a6011c00a86b50d860cd409489050991054e023801504421ad436288550f2e1b0c19a8129115624aa094c047002a1b0c08bc3350422170c4e08e1e808f005411086b50d8a216c382881f0d860cd402381170c1e054c09482fb05da0b746cd87e90cd618d4275841f080e104c72c90710f9641ba176c6b50d8a217c3d6885b0e0a222c1768887141e01741ab839505ae219c85d854706e203d431b863506be456a19cc62d134213a217ac491152d054e08b8047002a1ad4362885b103e1b0c5098d9b06ee2982094c62d05e9045e023801504421ad436288550f2e1b3c361833514ca045c51e88a70ffe3d1c52885150a6a413a08bca650d6a1b1442f87ad10aa1e5c3168211220e40845284047802a)) (q (ReplayFast.packedGroup 6 0x19ba44bc6d10da6291a446cf130c223cd2444c30b1cc60b1406e92d50fe91be66188fd91b55132663f8cd5183235cc26486f8868b32dc626888d1b760d146e5463599aa222454145f58c6a17d22c6c879003a1632436c61f0a2e219c5978c7f19aa132444543a18c16145c67e8cab1b7e35a41d08dc3215e1ae41838f7890d3226c67e484d8c2e2d0a268d0af09a11fa63568b188f333734426474582f61d143ca87e90f1a21b2372c86924b9054e8a4895d02a61e6485784cd0fbe1f644099193112e0e82114c527063e08a48f445138dca124a287c5130862483406e8e830a1d22766c780bd1ad902de29e8523016e143c34e891491370d64655489999fa370c65590551881225e1d985948743370c65587ff188100ce1d0803291231b443698c548c131824301865d1f41222e4258e3f0f291cfe00e873e8f8b182c8048cfd19fe335462e8ced076615ac35c83070f89221e3568887150522266a58c7f08b63582434c53d02fe21a4377482994a60c1c41447998c16355c6a58d6d1ad231fc4448ef5060e1e6422941538c162fec67f8cd518ba054c6768d030d721ab448648899ae230643ff8c7e910f1ab46ab8d710a6a10a46ec48398a7a3784352869f107116562ca8f030ad6371a414caa9151a2a0c35c850d8ad612cc47c44c38a7a148c41484c30dae143449b8fc090eb1a6c410486d96421bec57648698d3a4a2a433c6d30d9e32d2426d0d30dd9193e3278cfc90970d4c57648398f9a4a2a3a2ce4115b105f60be81b70de1193e3a28db082f3193c0bc47e986b2294a136c30b13da272c0c1826c8c0b270c028826c85b7189c14e86090c0a007c458420995020b6c545403b807608223e5c7c1116e097c32e86f085871a9434f82c313b24acc37747c18dd23fac301479fa0d21b122c6c58d1efd0e863cf83a08c6f188c32586371b9a1a1434d9203104118de6e6835d0c6d1ee676989688f4f3fac37847a18f421e523c8c52122191e1636986d115c102de74180b7254a49723bbc56b097d1dd62908c748ee7339c67b8cfb0da21f221e6c3cd06951d8e519886f145d1d165518cab08b6362239fc34d058a098606d826106951b8e1a987d70dc61e943cc90208e73340c1a98cb48e634b2409b46cb8d9643021bec37d002e1c960a6840a8e17326463f87e719191be616b870a8d97395434389568caf195c55746958d961a52372c56511751b2e1aa835718b91b266b986e51b251b1e6b985191b591a565f3835317f513266b884c918fd15d635285748d03186430e8dc48cff0d4c853467d8542063437343a1885a0e8214ed2ef053913162628b188c6f1a6c31b46799ae222646c846738446189439f82c28ce31aac3568a7a8caf04fc6c946418c32187455046378c461ee43014635a1623e4c6e34613a15e19f2305c6d10da632622fec6d10da632422fcc6d10da6325a2facdcb14b637122e1c3b31ae516ee30c861d0c4230fa2c8c4b309b1082e47b820b041e23c22c1cc4306ea305208dc3bb0235153e55083b115010e265618ac50c3225821bbc37717a10e0e50f8389144d0df679c8f2f1e590d7e314854e85ef028c27583331296139a13ac13f04e907be94b844f1b51074e2dd8e488237124c03440a386be028c0e9811b03de170c3118e4707060c74883867924060bda08dc11b06bf074c05186230b21046e05181d30b86188c72383830cf2046c8e7831f1f5e0bde351860482370bdc00e80570632085409b85f902360d347d741d389d6160c0f780a306660c74883832306be139c351924f044600642f0892f0ac207640e990990cae17d4138837d2406182a2facfd10e620df22ddd03707ea40ea2c1c5c30b0516a613885bd0e21160e2dd859b0426160c8e785f50b5217922fac0d90b0516ee2c180d90bcd160e2c184ea873b0e742dd45838bea160c199837c8b07028c0838faf0bf2160c2f345f9842217e22c1c10709ce15843739099227a189492985e10b063f44138860a8bf3494c6d445f58702028c7d7892f0bce179432a8da88b8f0164456415782ae2d4c2b98b5082af2d5c5a58b4516921aa435a896f0d89028e2e3815709d6139c365855b014616422e3c5c302ae139c1c1867f0dce19e43d384ea878316841e045c5a0e241bc1f98e588b870ccc275420d936e264a0abc20d02ae13aa2d9ca7f153e1e0c54843c1a2660f021dbc367076d0fa62e083e88b531b044564003a3120c2c001459385123bca1cdc39b220a0fa22c8d22909cd001601c80370009161e223910889271d1424990771ccd15d635183a08ae3490c7d99056841b08342754535827e352a282d2a30ddd0dde2148bb8841b0ccc06c86bd041a01a41bb84cf801e10da106c3330d7a036426789bb0a0a0834501841d0b962c7455c856d00f2123c2fe420d8666138406c8571041a172c29a420d8bc208341bb8265027e3d7c71180791566091c558457189661af419980d90ae210742e588a9086d15c629088da8a0b2c2c282833301b226ec2708571027e388c03c8b9716b608341bb8265201e2d222b8c33309c226ec2c78535827e0eec7b68e2300f20f6a282c3330d7a226c21b44e191c2444419144cf86661af446e84368993091c60c44c58a322ca2249d01307e23982243cf0109661ab435d83070a090bae2b9863305d50ede57a8423076d121615f86628847) (ReplayFast.packedGroup 6 0x88c16d825702ae104c17b41578422088c75d81570d3e0c3c6e6829f0bc9055e1088a34828312442d640b9897637ca052cc91190a48c4525407f8d721aec6c7400f801e13a200ecc19188e309462583b30d7212cc0a0400f803a2764052807f001e2cdc34f8b29017230641988c4a817323b428b8884814b00744ec800f01721ad428b8305014a3aac362885510a6203c0ab817511c643fc37f856d175d05d61028e7d21622ce20abceab1622047e59284b50dfe19d459940a58d6a1b140ab8855104a2af42ff80a5173502e635a801d13b2003c18285890b76145c43e80b9023e17dc36286d9137e240c42a856b20ce211c10284b50966306a08fc5bb12e217f488d40b990fa16ec46285f680ff007400785890bbd003e007801d062a01fc34f84ce801f13a400e830f00fe0bdc186800f053e1a8c2d2860d031e175c4ec820d08462b145a18b2911a62cf477a857316321ab444288b480ff02e408f820102ea095400a834500fd05d608f80b9003a0c3c351858925e618943048245085a159c35a8174823f02e400e818f023d09562eb84e4823f185400a90a5025613bc08f418f861e0c34351869f0d4a162411186730772179205cc01d13b202e445585d709d502e612a801d062a08044ec85890c4a1b9c28a818f0a2a0b0c45886b505f605ec05c42c38d6a0bec0bd80b9019d095600e89d904aa00548a48ad90fd2221212ac6a30c4a0b0c11141d9a27e3aac30986c9183235b436b8d70823f00544338cf519fe338c62e8cd5090e340a067c6190c422d5205bc0151681007627480b7003a237a05bc01d019e0c7402b8659026e02dc08f928a816f033c05b82f7003a0c743cd887903b210d42eb91390a1d07662be8625117a182470488b6831f2b6456288d115f20b4429f40b981721b14429878d031e186488d88d71121063e5fc8be52582311205cc17b017236a431886212236051c2fc40b98d8a21543be82410be217e4310911a816f007406780b9016e18a427f801515f22b1456c901916820b440ec9211031e091c576418f831e41720ecd073031f10a459440b7831e14f429184c3096e02da0c7c2fb002a219c8a48af916862b1416e8ded1652146c3a240b98c4a13fc312857d003a033c18e80570c1221e445688b70f823e44378401d89d20954067879b02560cd405c82f7103a076424e91eb10f2007443e87650c6e1fcc755858d086a1abc0c78ac5166e2c6426887df1026102c5f38c2518960d0c61844d187661342205c2050f9616520c7c87d0a2e1b1442a880f0fb6209446e840b031e160c2b688e321fe21bc25f8bd891c717fc606418f840a063c1d988e688171ee420548dd90fa055c55c8ed3172e238c052cb5b014a2e4a45acc4717ce12fc40d8d9a903b09542ef47cb9cfa38e212ac25509d11b5e16a85118c6619ac41d881d1b350956067831b066a0bdc3e585d710f21e6c89c88011d06095421a850f841a221c4428ad884ab14f4291850f0dae144434e847504a91f2e00e88790afa189411184ff0f96171a1a2c8b5196e35cc18386ad068922d646e8bfb19fe317445a8d0291bb44fc59782dd0a7d235e16e8dee80ff01fc5e94785977617fc5ca44ef95b20b442774615802a24245e88b7f16ae2cbc30a87849117005467f8d051b36340a277caed09de2d02442c60b16522c845768b3d16823bd421486b711d51e165e88b9f16d6091c356888a8d1f1ad443e85f78d8a446c42a86d10d1e1b4c2fe880f045a31ca2b3cb4315f22c8c56282dd15b2186c29fcb1915da1ab4970407f97a22f345ab8b6b136201fa0bad02502f61e1445d911a819f033c18f414785aa197a067c0cf028e0cd417b817509d2076629e8523093a159c29f81d90ebe1bc22c5c5010dd508e627f84e882eb051c190823904f213a427f862f02ea14f42fb86f082eb14f490e81748473051c19084e90b3e13fa067c019018a033c013808f03b643c419a8e171109051e18f83210472051c46b820116322ca43c18b36828f0cd417b88d704f2220c0a384e90402127405a858b086a0f0c75586b50d8a215440788dd11ce12d436288550fb61eac40787f30d52387447490b115ca243459848eb8ae620da474c5ff1665239e47190b10817299c20548e39302102a46ec6c510aa203c46e85ff164923766a990b11a9d235e19a88d58bae0bda11cc4e90472177a1cac829154508e61908201072a08345a188d304722832469c6b91679200606d80dd1001083643e86b522721b14429878d041a18f245fc4291add083635a86c510b6207c755820d1162446c6cd8902872b0c7c19a83210c4a1b9c45e86310cba3e8445b8085129a1abc10088bf141a2d0c11ccad9158a2c845768b3d05aa0c1c10e813f04720e5419748d18c42186462648bf8d6a22ec362885b10a61c143c688bf0c7b18f450548bf8cd60b1c2b083808c7b1ad458f8aeb158618f459d48bd8c4a36a47d08faf01961bc42ab83809177188430c8ad68dab1b5436f8be10f922f9245ac2d500fd22c646290d70da21b4c5af48af8be63e822c5cdcd0c6e1a6c2c548ab802a132489f86ad10950ade15b806890972be443384c50e8a2d0a37dc84b15f11be665a8aad0df63642363c4c90d8e146464c86f919d922a64338ce318ba33b46818cd5114f1aec1a1489b996a2ab46818d9108b636e2337c54d2466)))) (q (q (q (ReplayFast.packedGroup 6 0xe9a051c00f0146047c08b902501721ad446481568173003c051811f1c9a045c05c86b50d8a216c42e8705101205243438b0f12f619241354149a04a052205cd0250d6a446c36986cf017102de2c586e68147173405180150caa02dc0f7857a822f003c4a9887d0082003c12e844708661b040bc8eab022e0bdc2e6850502be05ec35a81578d8a21540ab885282f705ec10382210d521ad436282e10d122152110c315161612ec58642079566092435986c510aa214c3598eab0d5202e40ba8f8d1f06081c11042498d0e31c2110c8250ada09a425d8325108e24ec1848429075208820bdcae5164a2ccc58e8a0508520c1c09f905306763d0a0afceab1c9a435a0a4cb2b09221ad42ee9118828f15b44c44041801e010417b85d109d2003c020811f12a6051c0a483b712a642b459b84d91631051e00786c10dda047c0a48db70c62051c0af8971137e1a1c4ad414786060cb446586b5028d057e6db899282af1aa458b8b35163e0c9459f4149801e01042e682f68083003c360817b00821e6487d85c9002a05244368b2f0ba2145c00a88990c3e219c15b414991e61b043cc90fb002a172429e8b37158a2d042e890ad098a01a40a48ad9040a0b44858815f102a323463f87e11e6d052646d8cd48083003c0208117023e18542778af8823f0974007411784ba005205bc5a90bcd0106007825d002a44fc26486ad12a6212a007c00f02ae02dc0208e0f0c560bcc28a88d506e618c408b88670492047c59b807f0a2e0c1c0a484ab07721f7c44e41499ae236446e384b30291092603f8867178e2dac1838342829308742b58410823f108c6554117816e003c02082f306e618c446a862b02ae047c08b86b5060e1b1442d88530f1a0dac2558256822f1ad417983730c6223543158116823f02dc02088d5156e1ad42ff8abc822f1b1442d881f017212ac4388ca48173092463d404189d202e403f815710ce045c05b800f1002242c92d8149076e2bb408f8517166e0b6c29e8523008210841838365047209146c78e3909e50d966b68d73048b1b6c1b28d9a823f2bb4433862d042213fc8e090ad110e01fc59e80c1860e08742b98411097e18cc3c78657065d02e6274811702ae02e448d891f07ca285205cc00f02ae045c12286b501820dac1e286c510aa216c40f80b90a7a047c3218b30823f15cc22040b98d8a214c18386d30d5202e408f43c582ae045c06083c506d71ad417040c1801e055c08b82450d6a18b427f836b078a084431686c510aa216c3ed881f018209346bb8d9b1af50f9686290691b350f1635a86c510b6207c1e28d9b16250f1635a86c510a61e3431e436b842218b435a86c5060e215442987db0f1a0d1412680c11af10d161f28981065d091635a82450a2a246c7fc8344848b1ad41228e4d06d60d161a286c510aa216c40f83c50c8632921e2cd9b15d50d163cf834486d731ec6538cad097a3222122c6b50c5a084427f86c510aa216c3ed881f048a0d14060824d19010d1663e8d9b18f1091663d80c11911045e5628157001e045c35a9025048a39341b58abc848b1ad436288550fb62adc0608ab8822f003c0ab8ac111b2200435a8117048a2af405c853d0a4601042108ab7157e0bfc25987eb175509161228b62822f2b0431684ff15660c1c08b82eb05fe2afa175c4b514b9045e5cd8b9317322e4425d87b6816f003c0ab80b71c1e145400a86fb022e0d14125cc8d196a32ac2c88c7e816f055c00a807f0df6003c05b8b2f078a045c1758015165e219c37d824b15d90f1603f886717a22f345b58bad173e2f4c2b9830709661ab445940b782ae003c05b89d90a7a148c19a831d063e083c39840b7802a496c485807f10ce1bec58c90ad0d5a10b405b8b3d0df60f14183821d0ae610443198b42878b0f14658442d802a2f445e6863916d5108e65883b91969092e355888d0fae1dc43c787a510362044445824b0be90f1665b87a11b350bae1758caa845708ac73b92de85d7370c6e28dbf10d20baa1dcc56d0ade0f121b9c62b05ee20ac2508a090aae1bc21b5c6c510b61c1442a882515822afc28e8ac2868b145c59b86d316320ecc30e90a725d612cc6c74343979a2eb42868b9e847337246c985c312cd055e00786270472055a18ac4b509662c6a106c52d025d063e25a907a82af055c0078627122d055e00786270dce14540ab818f0a2e08341f6868115da0b6c59b42c385862a0a16dc30700fe42b4305882905b60b0e03f8d6d1a962e7c29a8453043a1c24197420d831e055c16183150b12083218acb19166e01fc8568517109a182c16dc307076645342b58b3c8587063c37d860b02ae145c00786270dce14546588cab18fe0ecc1b5418f82ae003c0c783ed0bbd02e636288550bfe0c1c36986a9161a2c2c05c8b1284af2cc458e8539140909165ad8b6516ba187425e418f82ae003c31386e70a2a063c12b85890586091212bc20d031e055c00786270dce14541618256841b055c106800e85871b4c35a86cb06e5095e0c78157001e189c3738515041a09164ab86b50d8a217c3d6877306b20dc459a82dd1579063e0ab800f0c4e1b9c28a82450b12063c2fe8957194a1f24654424582ae003c572818f041b178c3258627093a1a146e6869b1042180c14487a710f20c820c7c6cb0c3a1a3a0bac5ff18e5055e00782110afa) (ReplayFast.packedGroup 6 0x43fc3bb4019802a0bdc2e6801505ee003c00c91db003a009c31686e70352084402385d7025604d40c6867d05d2227c2f983a3058e20bc35786c510aa214c3ed87e509a6010410489771aa90106439865f24d6010431982f515b635449188d44808312446ae402997222e6c4228b92804f007400c801523b60d9c01388d5227200a40338c4506aa0102033c6b100ce0d546248c171fda30ba033d1391d56476c88d402991aa0d9c0138caf0d6232cc64b8ca108521b1442a87ef216e322a013ceab23b61aa43329139004e00a4047828500ce310c6098929185630d421486b5060e431425a849103fa215442986970dfe49ac29787c70fde15dc2bc82cd05be112c0ae91e4811f199489c91db011e02743588307218a08741f2885510b6214c42e8c2d186e24c449687db0e0a1e34404886f065e1cdc0a582b2813b0f9460a408f8d623ada014c0290145009e01381170cca44e41f2808f05aa2f8a047c6b107ca49ac2488c9e804f2d9c5b28b6116be15cc05b401d8032003c00a808f23b60bdc1f7862503de009c2eb801d013a1b4c05680cf025243846228c2f023e30e2094c2f707de18942eb801d013a02b48ed8128823f1ac486289d310aa214c3ed87ef0f1a047c19d86f4825343842f48129050a24a46158c350d6a4314248926b2232216c16682df0a6214bc382872d250609aa094c6b10da6431488d885510b6214c42e87db0fde1c143c688090dea0cec08f8c2704d63b244bd411f8c4a15f425a84fd049a108430440cf801e005417b83ef0032023c31281ef004e175c00e809d015a1b4c8ed86b5019e019c60b40cfa3b63adc6078c0d092216b460540ad8c3202b43108c44815b033c8ed821d226a215442d885d0fb61fbc3b588090c4230bc61c84b510de02b4126843d0886080427e823b0aa1033e30c8621182d027600e82f70bae476c04e80cf195e045e64e876117c1033e17b85d723b60d9c067818f022e325c645820d1941045e89a885510b61f6c38284cb0746088c4578da90c6219ac33482d509222f72067cbd918fa1d8463a409d8c421b52013c57d05ee0fb409481a90422011c111831703fe0a7a00ec2f70bae033c8ed86a9003a1b4c0138bcb177a2e9c5a88bb3092214b41aa8faa804f033c8ed80270da602745e08b55176e2eac1aa852d067d027636987c906aa2d3c5a581411699009e3698b49052e2e7200ec36716c22d6c5af820d16b90066354800f13421834312862d0c521ad400c86e10f22248400e83e5218a148442b821e803b3aac9178521004d006600780151342189475586b50c5218b43068019013a007408f8117218a215442987ef0f1a435c1838355147230ac60f8ddd0676479208fc0671885045e0338c12803b007410e811707ca247417f4117860e431488d885306aa1e34610832f027e28ea00ec6a9022e0f942b98d491aaa007460b4117a38a305204ec9a10c1a1894316862900321ad429381d7013a32b46438c9318f2431425988550d2e1fbc08f409d934218a4312809d13421894314862d0c1a045a08fc64723c9045e0c785270d8a21543f7811707ca1edc64b8c8b060a4794117923502b2482208bc7ef0fb6149c0eb8be31966325416a926b07921e8a04ecc7b07ca31f200cceab00320274051c06716a1027675580298d6a1aa401382eb060e00a4033c35521ad00a63db8b52804f2e6c5a48b93172215cc00ec429097620da00ccb6716ca2da43bc8b5e802b045c3c98179002a052400c87c512ba3aac31a824b0c9e42b433f4019822e00642e884ea8033045c00789eb029205e400a801d00ce00a404e80190132009c4e488b905f224e410a8274803b05e40078015066a045c0a4811f13d60e848a480a30456145c018888304ca28d4182869f003a0f4c2058205086620347ff81570f1a091c37c406782f2003c00a8335022e05244f588f7040209e4033812b02a5019e293822900a6019a0a4c00f022e18a44d08254822f05e400a8207022e18d444d864f215a136208bc20702f2005408b811f915233f208bc179002a081c08b851712ba496c08f89fb25ca254208fc17903b2111c2198207001e26843178015066a082c856851712ba496c755814918fe35a41a9811e829342b44ae925b1d56179c1f082130e720d4c0a442138c26408c09583a30aea0c7a08bceab16d6045c5e3420789d2003c0bc801524b63aac2938ff90992081c095869512ba184a0ecc5df09d20cd40bc8015025244fc05182070256005434a86c703b1081e19a800f214a084c114417b8c3a18645e24179801e05e4740852709d105e612e817909d104a609485e482f3003c4d086250bbd057e311901682af32c45b58c99196a0874214903881731d941e18320816f18cc21484910bdd02a621482448147219c5e68b6b17a22e7c5dc837716ae1ae42b986ad096a20da020c8c921ad003e00787930082003c05180b901521bec17b80b70b9a2c8458c8b370b222d0205bc6c10c4e195405b82728173028c007825d0d8202a437d83b701722ca41988b18829331fc3ce8caa822f2f445d68b9f114e2ee2054c00f0082097405180a90a2e045c05c411f860e1dc433c88110ada435435d822d1a95045e485886724b62d043b8856d102208b458c40b9801e010412e80a901462cda054c6c10c5a08442e689cf23c20cf4150829d0152)) (q (ReplayFast.packedGroup 6 0x7ca0b4c16902de28aa0aec1b31e35036e06d815c82df0b741688a3c82d30b541688a6482bb03241804157852a0bea052c2d101490556227912c81bf037c8fa40d181a2031417c8e530601054e2d580db020e0c020a5d197225905269218fb30dd5051e81b8463207905062908216826307b415785be825f186c821925682530ecc50b411f929a10d206cc3b101b1045e1d78733118d03661e886b7222e13743ef852b103e036437540e98a3e148460740d98c62230a06bc5211995035636986e2819f0c4400740c781b2003a060cc3b001d02e6355868c816f03d487340b58cc64b1423a847b0d3a4132055c51f1cad02a664787ab18e9028e155836d05c5023e361800e810f1a8c2bf858111e900a67d4900a804f1b9c2a986ee803b4bcc00a4019872602e200bc0c90625003e007830b010e0d2c047801709d2268414691a6802f13a4007830b010e0d340478f1702d23bc40ac834b05ee46244d0801d234e252c063852b05760a2c24d92390256028c317925922ca1fc4360801712424a4c00c80c11525006600c8855218a372c4308d7280331f6c3f7886f117e13ea00bc08f001e021c17b801d0a82469c185834b0146459401881692312031c4d0862f1e2e1fc436083c70dd21abc0eb852705760a2c91c812b05fa038c1a6849b264e14ac7788159252e09040138017215a257400c84cd0fbe1f6441187ed09f236ac0988da6802f389c17b801d24b2252c91c831b0256469c16389a10c1a075c1f790c524d6215442d885d0efa1f6c3b58741252600a43b18017015211141404017802e3b2c21d901a802f005c760843b1fd100a691c812b234e0b1c0eb80290152111421c8ecc815302a411988168153111421c8ed0805302a40148ff71e9e0c9c80a40a9847a05541938e6c805302a41198fca804f009c86288550fde00a417585210d2d028e0078087011e0c2c0b491a72312031c4d0862504ba177a047c00f0616021c1a59189011e028c107829105120e0467980ab06e619443af82f109d102ae373830b0696094c12c834d231248a4294910b0a1205cc28185850fe9028e047800f010e27b40518a0901622012051c00f011e27b405180ab09d1028e185834b04a609641a682c512fe2222047c4e9001e02ac185834b014602dc77980b5011e154c91040b5801e02ac185834b014602dc77982c7016a08040dd834d1de203a48b780c9021603540bb83eb0afa00bc353842f0d5e1c4431885a1019e28341588b20819f22ec862865f10aa216c3ed876b019e2a9c85a8a24819f21f41c4823f0e4a25d205bc0870702003c05180b709d103061588d7a816f0c2c2b0855b0dce0f3411240a3801e0c2c04389ed014613a200bc017257a08cc8ca82d320824124825819f1fbd02a60a782331ead028e1a680ab058a0b0406d80c925aa0e0437882fd0c961cfa043c4e9001e021c4d0830b146a028c148834a8147003c04380a9061628d405181351c320d2a054c4e9001e0c2c0438a350b3e2682052c35704fe447c8bc40a38e06003a04ec25910ea065a047c30b12663a04435834d03e2098406a40198032355a005c34d00161bba043c00f06160cd48e7910700ae19641a6406783e63912020c52502de021a00ac65d0cb60382007c4e9002a254c033800f002a14940208e0f0bbd01fe3138ef680cf003c19c8041808213a2023c6251ded010600a800f0a7a010400e82f68083003c00a833510720c7c372841909d500666b98d6d015235c200ac4e9002a0bdc0078e4f00320104940844703ee1bcc2a18ec68083003c4d089eb0c5a177a00cc00f002a0bdc00e85430a82393c0eb84af001e006400a81d70a4e0bdc00e852b008e009c95189a10c1601043179259110e173418390ad12ba01fc033808f013a028c2b98429079d028e6c787e71551027655687e71b21023e03f8da7018236aa033cd571ae635b44808d708083003c00c801503ae149c17b801d0a56011c1838027215a25744d0860b0c4a097428b807f00820b0c1ca8067040a30c43f38c2480cf42b44ae82390f0635f43468da6808f1c2c5294041954636946b487e71b11009e5cf8a2717721f9c5d6401d9c9e075c76381f7093e12740e191a70de2197417e4019802a0bdc00e85d1004e006400e86c104ba0104862885d1012214c3f2885b0e0a215402384f706fe352454092311aa9011e35a86a9014a190c6a08d4d028e3572020c25d218a216c38288550fde0104360836f0dda14ac318826b158d010635a8a6d1afe3654362813f0976214c3f28972803b003c00a80190082011c01386b50d8a217440488530fca1e3442a880f23b61aa41b3808f00ce027418383b50bfe007470783ed068a42c410088050316282204ec17509ee31c49188a4280cf1f6c3548067060e028c3dc8fef013a12fc5438d830ae608746c2832f0296035a051ca7b1a9e48c46a1408f811e029418380a2811f019c183808e815b18ac1008230814b1ad40df40a38bfe29e46a091b70a650276097852d1b3e14e4547408f9afe36bc29c8a9480cf029464d4047804e006435a86c510a61f943c28383008e17fc4bc4047976248c45d240278032005417b800f1342393c013928103ee111c76385430de609742e8862e804f003c00a82f71c9e26840eb8027008300642ef4027893a073c7638541095d00766088c0d1826) (ReplayFast.packedGroup 6 0x24406b903b00ba0324004870d03e10216048806501ae40ec22c805d01c60ab407b87cf1016257c0d58f9f001b3bc47aa4001817e40dc032903d00ba035c81d80fd01f640b47e480012072025c006903f055a199c05b400da072035c81d903d087240d481c809701f63f240d080fd205a03e4724806501ae40ec02e80cd0196003481482a70dfa02dc2d386650cc602142098068801b015481c80fb1f9203f481680f901ae40ec006803b051e386a01dce491c8600ec7fa400d812e019406b903b08b20654386400181f63f240d080fd205a019406b903b08b201740718001093203dc332903f040640a415388fd001a45fc0eb42039c120e7472d400d81fa40b403280e3019a00341c391cd206a461402a841301fd075e02e80d7207603f481680f7207e116407184990cca03ec7e481a101f2392406680c907b220d426d85a71eaa396c814883d0ff614dc278842f005e0512000c0fb1f9203e4724806501ae40ec22c805d01c61f3c00080fd205a04261559032817f04240eb9039072e02fc76780fd040502fe81e810903ae40e41cb80bf1c92040c101c207205902fe0eb9039017e01740718209205a041c7e482031e22054491f883284130e5c103c2ad054e40fc70490288407075c81c80bf01ae40ec22c82030e1a079495a90e2840701bc02e80c910661d3426a41f788763b3a0ebc0d7207610ec21c8ecf206a03f481682ad03ad042606b903b207a01740848ecf01f203f407d902d03ee03dc101903f20721f0c46041f79c92017c7e480d72076116402e80e30f9e0006000895f03ee1352000c05f0fa21f3c8ca8009000201f2101c05d01ae40ec07b8471207d07fe4af81f79de23e7a0ebc7c3207d042e21d90388213035c81d80cd088a120481a405d82120fbc06b903b019a042c3e185bd00ba39bc07c881882170424066810b03ae40d48e485c10dd5075e06b903b07ee39240b5c0f91ff9042e06b903b02120fbc7738271206a10e481c410987de035c082d03b03a640dc1f89251206903fe1c88e0908620efc81485e90b423be47fa40e9809e10ec71d903881af038c08580ff020a40b47678e49006e03a4084933d00fa3fd41f780d7037e15a206bc0d7207e041472480ff1d9e03a4084803701c601f41f787c3206a16f473781f2821304247e480a50e261d5407481091f92042c81680e3240a40ca074c1051c9204247e480c903ad035e0828e4901fe3b3c01b81091f92038c06b80e9207a07dc2b4816b00fa07f626a81511cf63c420b5c1f7206e1194074903d021640b415681051c92017c07f8ecf012204247e480e30e1a05ac405819b1f3d07de06b903501fe3b3c201827103e710fc81c40e981ae042c81682ad020a392402f80ff1d9e00dc04881091f92038c0648467034226348e6880b232a1c6c3a7841903e215a40f989d501d23c448d682d1038d03a60848fc9034203fc76781051c92119c071810b205a0ab406b805f131a465420c80c903e215a4074931d257e0e6418c85b683e7041408480cd0192492426a41f19c923f240ecc83303af13540acc15102b105ae386810b205a0414724805f01fe3b3c04881091f9205ac0cac9c7206505ae2328461206e21dc81c40d79c1a40dc232810b205a0ab408280ff1d9e038c20680d7037e03a20acc74d1e2103a60488e4900be473438d902d242e3fd206bc1091f9202960d0819b033a40f47cf931b1ea90176724903b03a60fdc8e49034808f1aac30b8794808303a402080d7128a0b448ed90250dc20174102887b03e20dc43d28797008e05aa02ec0e90082035c4a282d104d24094052805d05da0764428877b232605aa052c0e90082035c4a282d123b609a481285150dba1b840f88371014a1e94120877d0f2e0a1c0508ddb03b221fc1a388a502b243ec0ca82fb200e0c6c836416b8082035c0748269204a017417687ff03b10106007833305ee174c452902523b603a4134804102d605144a2822b043a148428f81d7070a35020b8c5d305ed03a6074800f0d7a0ccc17b80c70ba61072074c00f23b603a4450894501ae0b7436e86e103e246a43d487051ed1000e0b8830b25c6000a0f8d02506b21d6c0ec40d78a3e035a0ecc51f0ee9075e28f8a7881d3145470780e8839f17ac505401d803a198a0e1c0ed22b506fe2d083ba8377142c7f541a9812a158a0a1c00f00d2172c17b8cc5171e050c636830b0d7a01a469d91dd220e473c10082110b36167c0958c090d4e1b9c16884b10a2a42d468984cd0fb61d9a0a1cb0705ee33145c786bd00d200a40a18d2f0fc647742828a7518120bec09f82d11ec5050e01482f7198a116c53a4029a3ba01a400782f719762e0c0d48d1b0baa347c16e814b043a40b417d862d0422387c883814318c20d6401441a9801e172c034400587ea001403e408381da020a0cbc5d5001d063e032809708ba1ed20bcd2a31e35034e00786cd064501b602e826280a7003c1af8e1900a605e403680cb1092080c7d0406d80ae0bdc0f880d3031e097c8ea864d00d905e62938e8123aa030442440539c32015c17b805302f2065c12881d12321065e02b81f1031e499c12f418f8d9a473a0bcc0cb10923e848ee9276828312cc0a04177a59a0a642aa417580a647cc10a41738baa01a2008c7350f62136c2318011107d05be01e807d25d203b47e7402d805a))) (q (q (ReplayFast.packedGroup 6 0x3d544dc8e49029a3c4402c806d0ac2252c3738137249e168c14a827880db02fc0038fc9019a3d540008ffd206a26e4724814d1e2240cc0308ecf01d607740bf8ee91f3e045406b903d08b210ec0579039205217ec15d828d00d9035e07580011dce40dc22b80af20520aec0fc810a819b001c1278fc8817f001c7e480bf018b093c7aa40bf817e00047fe9035027239240038fc9029a3c440bf8f9f03463b3c0628e4900be40b404887c30f1240fc7fa8e43253903162098ecf08fe074c062840501930e4408540c5a05a3b3c2d0859d1fea390c1518124817f00047fe90350272392420980bf1eaa053488a8f10817f104c0038fc9000206c417b81da816f38a47aa40a3800243c2003c007011b392402ec9b9206a017420d903b088a02161ea8ece80bb00040464021887240ea003c06f037a0544788879b09a900060648001018a008476780f9017e008476780f91c9203f48168007207a03147e481a101ae40ec2a4805d01c602dc814808504d20a3c72180a3206502de02f81a10a92116404a82a7107a23f405b8755232a073416e8082810b008476780f91c92017c07e902d000e40f40628fc90342035c81d854908b20004351869f0d4a038c06583491f3e40cc049836d22ad008606b903b088a40d401080d72076033421d8084818b032406580cd09ae3b3c01080d72076111421d9035010b264481c402189e2008201ac4452069008606b903b000e40f422c800100ba038c0108ecf012202147e48101020e3924816805f006e03dc0748f5501f64ae47cf80c5014e40cc01a871881f700dc02f80910e9245a48ca871f0e5220c416480a681ef001c81e81ad206503a60918e28810b40cc003903d0342035c81d8549037a000407180c9010a07240e5836d205a040c05fc15f09a90216003903d0342035c81d854908b21d3c0f285368043035c81d8007207a116407180f901fa03ec724902d1f92017c010903306da0aac0e581ff0e9d008606b903b000e40f407d8fc90a9203f481680f91c92017407180cd1eaa135423e87530e9e1d5c8ca80110faa05bc81b80f7206a47242de903e800f001c81a80d7207605ac0039035010a3f24052805d01ae40ec7248021007a11144518ecf01fa40b41b69032807710544704007800e392407c8ecf082a035c074903a802f023c513400988f23e7a003c0851f9205947aa819d00de008402f800101ae40ec0718ee7206e115c00b80fd205a00ec8ca88fd205207ec0048097012640e47cf8127000d00260049032807701bc000805d01ae40ec071807d007600e405f400980de02147e48ee7206e005c07e902d01ae40ec22b805f00ba271c38680090075059600080c902bf048c0a24021810a0004351869f0192008426a4085810a40d42ad810d8826139a042c0cd0196032426b8084818b0004351869f0d4a032c134826f018902160428ece818b0d2481440bf86323c42000c0bf1d9e000481a808581ae013e222903a800326e40004009882616840344001818a033400080cb001240dc05f80171f92194c76780d7207610ec2229039206a0e4402791951dc200ea027c001017e3b3c06b903b087640e422290352522031406680cb001240dc00b8fc90ca640b402e87d1009e12440af84130285013e05f8ecf01ae40ec000843b2072141c02e80f7207e248c98540179d9e392406b903b00ba06f4042810d009e1d243a982c710661c342229035002e03fe3ac843b1f3e43cc81c40178122035c81d845700ca038c6f485470a96005c278843b089240e42858f9f0336071c0b2880b06b6437205fc009206e000406b903b01f203f407d804f017e40d407f803b082606fa07fc001001240dc07c80fb009e02fc81a870d01f63f2407e902d01ae03fc81d41598b42390a07fc45700ca0174209903306da271c1bd8954817f03ec7e480fd205a03e472480d7207640dc22b806500ba038c06680cb007a078403e85a70e1a1c5c8ca87d5017e1994333903f0cc640cc0cf9321087240a43009038817f035c81d80fb1f9203f4816845700ca01740718439093240e42a381e91f3e024c0ca404f9f9207f472440098002033420383e9248500060668001001240dc2038013074a08dc2db40098192032c06680d7207640f42a48fc909ae3b3c0808e49006e041c816805d001240e4248844501fe40d481f8391055a013c7ee8ee11c85013e81d8445206a40b4134827b04de3fd4814805b1c35002606b903b0a923f2406480cb019a135c0fb400181ae40ec81e80bf206e0004767804f1f92042c00480ff820e40b4048806501ae40ec22c80e3019a032422281d7206a40a41c882a7086217a407f918523a647344a781a71eaa3bac7cf40ff87223be47708ff4809f0024048806501ae40ec22c80e3019a06840ac87b5239a02148c28e49087611140819039206a40b4027841701fd056600480d7207605647248103205a0a9c814810b01ae40ec0ebc4451c120e4481a41598342035c81d8459019a02143fc843b088a40e40eb9034810b01bc0de805d01920762004c0d72076042c81f8085205a040c72481071f92019402e80d720760324004815910c61f440ecd19503b10566042902d020e3f240d081031c92035c81d8459019a18ec222903502b21fe40ebc53709e226420acc05d019245fc8ca8865106605647aa40099f92) (ReplayFast.packedGroup 6 0x9a4040400d8b42103c1dd400580523c4400281131f3e04440064005a076042c0648e49006a40ec07580291e2200fc050800701ba40dc8d18004819326e401ac0352075031600083a7013e0e441058080816300ac2dc8fc8814f40d4222903b012311a420c85b880f70004907912b0e0d00ae81b8469000200ac03d8e49083639a425484a7207a02447678049016627ac710407b81da01ec389875508d200040538419094d029e00385470ab207240d0903c80f703b40148f11007201bc2348007000201ec03e83ef0ad212a41c88ee10d06390a015d037037a00a478880071f3e044c0cd80a71c9200e4076802b0ea61d448ca916100fa058c0628568805706f481b80a71c9203b40148f1100723e7c0cd846908fe108400380010392151c25383ef081a01f423c90350e1a46548a587b10e6a00ac3a5924d1eaa06e40a340a79f3e11a40148001083639a4253903d0abe029c76780490322022a015c00108d200a478887490e8e00ac816868b068100ae0148f110226066c3a4816309e200043c080b1207e00ac87190368057066c049806508ca00aa058c007057e40b40589032818b13c486f40b181e64812048c547012215947e440918122118c03280291e22001c00081a101ce456c0e482a50ea61e048b881b51eaa136c8d940a780523c4401f809108c601942a380070226069c2b28fc901ce1d640ad915b0ea209a4152916102c61d1c278833704860d7444090288087010c1c783ff0b0e2dca051c43b077a01547674051800e06e40d98f5508fa3f22021d035207610e481c803b880e09c2014c02900a200ec8f19034807700ec767804303e5014e009855911ca4afa021c02900a209c201dc001007647da014c051005240ec0219035007600041d3927f01923b3a014c051005240d401d9114805300a42b28fc90ab240f400090311c9203b481b800707e600f403e870d00221e6c7aa40518052012e271800e808702c401dc0290a8e001c0218ecf00a2061c0c18fc91f3e066c01d9035009640ec07a81c90ea6465497480a31c91012e01d903500863b3c0c38fc903063e7c0cd80290a4e151c00380010096392401e80ed03921d4c8ca80c500f900ee0218ecf030e3f240c18f9f033601440148001007603dc0298083a2763922029c547000e03b40e487530eaa46540298ff5267a40b44cf89e880a7428c84e828f02ee40b48148147107900ee0218ecf030e3f240c18f9f0336024c0148547000e40ec07a81c90ea61d5c8ca87d500a640dc032845722b600ec72481d301064af424c82cd1fea497c81640538002014c2008e4880a7010c76781871f92060c7cf819b0052151c003903b01ea07243a991950a4e000402992bd21de3fd2029c06f00863b3c0c380e30051010e0148547008640d40298e4901ae3f240748f9f013603e481d80a707de074c1c7872f0809029e07280071066029c389903d0eaa1d0a07cc043206a00a420689e90b3a0eea07bc52707fa11ac39d8933095103a606b80a10052149c7da40e3919e3b9c0e940d780a6010c81a802902fe3e7c06b8f1d1ea9035e2b28e4901ca017c048903b01ae01b422b8455206e40e406ec3ff04e1035e81d8e49000e1c3421d883320720fbc13881d280db068c90c880b02c20d848194053808600ec81a404fa07e0ab4816404380860394073806d1c91010e01480d71eaa010c025804e8087010c1d18547000e00047248445207615947e4819d08fa056c3a9919510660fbc2b4846b23563c24029902c81af0e8c01485270a8e001c000811923a240f44168e49088a40ec2b28fc9034207243a99195106603162b4846b240246aa014c0290832139a053c00710661c4c3aa80fe805340ec00080c50052043481a80a70163000422291f71d9d029e003810d206a4ba438987550e1a486439a806f1f9203d427383ef025600042228ecf030606347cf8093033607242a4903d1cf63d54053874b257202c454084391f1d031681d84e7018a03362099034818b031482c8e48818b001c000805f01e24ba438687352432400490f81dd207a06640d881af08b23d547cf8e6320661d2c08a895f06c229242968166816303d400380011c92017c01e92e911461c3438983670eaa0724245880b054a0b3c180902c814f0a6c37340618bca178c3418158805340c47244025a0ae13b2003c025207610640038fc9004a40ec2b28061000e3f24012903b0aca02c425280b100523b3c02e8e49006e039402f8091004a40ec0038fc90cca2164341903f205a0ab402980a70e321c843c582e706ce464413b819925fa40f2029c26904de09ec81480531fe901b682c8fc8805301b40038fc90052062c012903b016202fe90084a48163009420c903a80db001c7e480250aca40ea014c0252076001c7e48001005215940ee402987aa39240038fc903623d540a6806c804b00941ea8025000e3f24014806d81623c42030c2f703bd00a672480071f92053406240259ffa40d401280dd09023ff481a80cd00c23d540038fc9004a06cc81e847f206e074c26d8413005101867fe903500b3000409c40259ffa40d405f80cd1eaa018476780eb000e3f2400089b91c9205347888059206601b40ed85ab004a06242ad8f9f0dce40f408a8459087602bc81c9029072217ec15d828d069e098a036c0071f923ff481a80bf019a)) (q (ReplayFast.packedGroup 6 0x4463a86d306a6002c6af80470f1a4b02005c00b001d0046883800d8d9a003a005cccb0d561af430e862b0082002c06a8c748017383c185800b13d900264f6826d0c0900161998001806a000481d8009000a1d747e44001803640e4460800100121f0c1c7910908ee0092000c00100860022000c05d00120004235800d095100260028fc9001200a48c68e28801300a47888f550222006c81c903708ba00147e480070002002481d8011206a10fc767801d0ad2020481e84190041007600290ed1f9100467aa8009207640dc00e80111d9d00862ae912a802300147e4801101ca00a47888111003640e422e80051f92025c0038001081a1594252912b00f640f40d580491e1500767aa8009207600147e487d3031610342b280be8013006c81c80051f9210ec21c8ecf206a01540c08f9f001203c4008c0c31c91002623f80291e22006c81c903708ba01940028fc9012e001c0618e4903a600e403e806d0e190016003802b0342002481d80f50a9207243a98005001240ec0089035003a006c81c838f0145001600e8009000a3b3c01082d903a500868ca8009207603d40148f11000e01748468e48803b0334008c01b20720084004c02b0342006c81c80291e22001c01f9035008a002400883ef0836100c724903701da01f48ca818e802300fc81a801b207200bc01f8011206e007471b856880230004008401d801200a4788803f206a011401581a1003640e4003803b031e465403e808c8023485400f846b0022483c4d0808a8023079c8ba4009811a1064037803f000200242b4846b009246aa004c03f206a00ac0008009206e11ac02984a68013001c0148f11008a02ec03e870d054a006c81c845f0002078400885a71eaa04248168009009e11bc33d801d00d1013e81f863b0092050a004c01b207206d47f1800880931a0c33b804e807f00ac0148f11000e01241f780511eaa00fc91b91710ea6016405d847d0a8e139a02cc02b00a23d5401f80291e22044402483ef003640e422f81a1012e001c785848901da40b497b8e48807f136c01f405180920fbc00d90390056117c0d0809700523c44003913b1c92017c01c80ed00a23e7c0da8e0d010640dc1c5805913aa070c0c785470a5a45fc1ef85a700c21294042c5d50775020e024913b1c9201447cf80ed00be0fbc00d90390056117c0d08097000e383481b808507a2020c0e1872b0a8e1ff425286650cee191481f4085a27601447cf8083003640e489d8e4901da017c015845f0342025c29d4083836a016604d8001054a0384237903f057240ca028ce4901da00a4788805f003640e4015845f0342025c00384f50e1e3b8c8b492190e521d3c15281c706ce0b2c1b1902c809301247cf809b00a206d4041801b207200ac22f81a100523c44003800100be00e4076807d0e1a1c4c3d887af07c61d5415281c901c211bc235903f206e0e2c77292a90a5a18fc2154051805600a478880071eaa44ec724803901da01f43868011007d0126015801b207200a478884f508f2020a01fce0d206d00be21f8ece805740f40158035005e041481e80350002379a017d03d006a00046f3800700523c4481e803f1c9200e4076807d0e1a48648ca802f003640e4015903708ba019404b80051d9e01540288f55033a202c02481b71f3e40cc1b0874680a340f401780051d9e01540159037000e00a4788803f1c9200e4076807d0e1a46540dc80a50093026400d903908ba019404b800110160a9408480e1205a11ec81f81a91f7a40a201fc059005d00ee07380ed04ce3b3a017c001005e11b401a803b094d00d62098034807740d400d90390ab2008201ac419005f40d400d8021207100ae20380010056010c23b9109003e490c000802b20763b9c81a84ed0b96022472483f700d100ae23b85590806129a00dc01b1d9e00ac002401b80363f24003802b207603d40178473007d00be042802b2076006c7e480291e2200ec017903721c609c443b84f108123e7c23c8e48805f021400d8029005e39247109241006a154c0c890990a16496201ac02f1c9249041348e21009200ac81d845700ca021400d8fc901ea00a478881e91f3e06440498113033614942199033015e40a43008fbd207e40b415c8667136900be015903b0076021400d8fc900523c44017854703d2213c7cf402f800e00ac81d8035206a4ba4389875508ae0194042801b1f9203d404f800100a2038415280911f3e142c0dd8433005e007c1cf801502fa113405940918126066c0e1408580363f24015903b01ea001c01fd03d034215240e48007006a40d43a9919525d2023201dc035206a0fbc1f88271206d00ae00d8fc908d200ac1cb92228037024481d801b007640da00dc007006a40d40428e4925d24654078805f01423b3c0538f551c5200fc0d8801b1f3e024c05881a5206502c622b809f00021ed415280e108ea40fc0d482ad20523ef481640a788ae029c0038035206a021472492e90e1a1cd48ca80f100be000441f903d0ab607a40fc8f9f054a024c0d187b4814f00a4788810f022202da042c085014300d40534081907e136c39e87bb249900d60628ecf006a001201fc1211c5100d606e8469081a02c2004c0291e2206c40da80091f910036724800d1fea001c00086650d0619dc8168e43207e03bc156933d0e2a1e2c38082e51d9e) (q (ReplayFast.packedGroup 6 0x291c44b8a430a321dc43ee920b148900e6007803709c6007201bc00f0072175452585db001200dc5268117148900e652280390012294424a8037149a0f4428f8379148500e601b8a4d1486003c39385d9149500de00785cb1496173c528866d148500d63568a42805717642e58a97001608740a591dd0001005e52c923b07ae295a004c00f001205cc0a14009801e0bdc0158a2d002e29cc01a8a4100d20844004403594aa002c16e801714e60d4c43f825d14e100ae332826905f62954938835700160b7400b8a7300d601a42e5862514e207bc373821d0a2a3794097401785ee01a401a81430016295416e860f001e172c2888a708017003c00b802114361b4400f800a802f28740078039002a005c01b8a1e8017005c50f8039002a185c01580430016285a01cc00f0072010e2908a16807327f401c852709c6005c50f8e81144615b43088043003600ac00b8a1f075e210201cca1d0086147c01c404393fa1b443678a1b0d22288a01cc017143e187401586ab0fee1f8450c8a170252445a01bc66d142d002e094800a8057285c007802b141e0d5c1aa8036805727f40158a1d0072284c1a98a111432005c50f84b309b219b4511801500fe027201cc017143e04a437086d9018e05c45088a1914420c1c34940379422031c509402b89c61b8436f8017143e006c17b8a1306ae0d4c4fe8a0f1422003c50b83b100561ef440180cf018200dc50e9299144643ac50c403787621b8424684ad0cda0fec29580150e3a3dec05684508057203c15e84270b2d005e01b801700560bdc509835713fa1f8c5074037801e138c0154017802e00ac0108a1b0da228640cb801509c6006c0a08a168057005c00cc5d909cd00565128019028600545e08b9d008200ac5be90d1075a200c3ed91171755006600a808f17a600ac5be8bc1144a071435e8505175604fc7a2808f17a617640158b7d144a00545e08bab08b62da4067929502a626a406084d7173a12cc020830b027e023c5e986bd0a0a0fbc5e2817b00320ecc05e8dd720463abc7128f650fb209f41b480370f1a0aa4194402b811e2f4c0158b9c8063176c0b9402f80b60f0200acac3001e28945ce8bab002a00845db85271e3614ac3f3401580422edc368802f121e07440ea804b0036003c5d58b9d0ab6159425d86ad20ae1984318801517962f3c35b83d10ae60f2c2d8830510361f6c6d1402f803e003a015cbab02e22f2c17b85d90e4e2f1200fc4e323b9006e03491dd156a003c01585d502860bdc5b6804300d6441c5ac801b168e1f8c31680410c321b8a00dc02b001e2ad418e910716b223bc47b801f006217542e58b8b02860bdc5b682690d32006c5c6402b801e2ad417b8b6d008601ac1088b4706ae00e42cf85d5028600ac4d0802f170d010e3568b808073003c10885d5168e186c0a14035832e01a2017c491015500ae0a1828316d900a606f92aa803b003c00e8c5702e232741998b61004b08ac002401d96c20d9c00e8c9b011e328c0148c830d76009464e8a49000602f409f84b30fb21f948fd84de804b320c2b58034803b007404785d91945007601580250baa0072012c04319422d840128c6505ba292403c823f0eda210c96e402595c6080400e8c65128e0bdc047808716c2315c65185d5194200bc16e8c9d043a00e42d28ef7074602a43ef876b004900e65b08c65194200bc62b80030d5a010400e862d00e2129401c404385ee315a01fc6cd1cb100e62478b61193a087416e8d3f029637aa00ecc6519362d8417b8a4900f2003c00183b10052187432180390ece1ef464f83fb005e188c23f8c9d043a007487c823c805300bc014403b843a001e1998006807315b464180358e46000a017c5cf0b96326c0078c5719420b7430b80031fca08b42b68425193d00a662b80290057023c65140299942186416e8003193a00a463285d919360ecc938801c8053328430c8c9d043a4b6c41d8769004b08f403c8a48804314f478d800e803b181c7619096803715f4352869f061e19ca005c6ab22021fdc42082010fc2249a002c21d0001000e00291b70006003c199822b0001001600781710007000c6af800f0b9e356c00e8d59000a303c00d800a803b000c0cb8d5e8007003c0018d590b9646dc0a580118d9a0002001c005181e01046658b9505ba185c35592e118ea163c332800f0006036c185801104020a2414a829306a21af4060801b0dce38f47c0825b1aba224c3188b0f0dd63bdc0b6818524b229e40a2801906f900460208ccb172a0b7430b86ab25c2004463a4003800a303c0208ccb172a0b7430b86ab25c231d42c7800f133200744de8d5d161e089c185800b0642356c1f386bf000600646a6811f085241e42e98fe6803b332c5ca82dd001e006c2e991dd14f22e5400785d31a16013403a401b9cee46dc0068000800f08ac00340058036332c00283550049001600e8d5f0c36006c6658041000a00843b886d3004b031c63a40218036332c17b86a90d5635842ec8d58800b006c6658857218a35840b88333236e08ac002401d801e006c66585db05ed006e007801b1abe2e5416882690baa173c6ac8d5b236e081446691028037006c5ca912d0d9e357431886550656356a00dc2d70cca0d5c1b3826900822e5417d801b24e204ba00dc6ab1ab2172c8db814b1bc9002e6658041172a) (ReplayFast.packedGroup 6 0x1e000c00f8005001a4624060800b0002002418c8057001e1af40018021005a080427188e105ee00ac28280310a4e268409980230c1a167c1cd877f129a17840348175088e128c02280430b8a004400382dd0a9d004603c8e65087e3812006c0010012003c35e8003004200b493d80050a4e2684099859f0f9a05d40c940058002002402b8003001e138c47086bd006221e445681370b364a7c2f08069000a16d4942849280170024007800309c60bdc01886bd02ae009a004c003001e138c00088e105ee00c435e800b001200a4377912d0aa6004c7fc811a8013000c007800b09c61af493d800111c200ac2828e43003601143f180088017003c00184e305ee0004470802b00620bec721800b0006003c271800111c21af4282927b0089002e007800309c6000447082f7005600c417d8e4300361af488385cb0292002c08e87cd0012268409a859d0a250026000800f0d7a002c00184e30b96052447085c70011002e007800309c61af42e58149000223842cc80098926156478d40018646003c00184e305ee1af493d8505006208048888e170016002400082fb02d200bc01c4001801e000c27186bd0a0a0bdc8e7927b2222385c0048021112e00d4005802d040200ac2a3803104220c7c0df86410bc219c4187825d0f9a0cf48d785b3000e0d4c000800d14f62a8416e8036801b018c70b83af21623f6c7b68e6120b6421478f8fad102a0674088807700e607b415780910f7e0bbc22a83f8800f005c52f40058b7a48f482b4003801e1b3400792d7000a000c00c800f006217840208007001a1af42828925083e389c20983ef029600047b68f6f1c46115c078823504663d8c7a680151ebe0254157801d1e8a00440128f770b5e277c0e08a7c804b00c400786bd057e24bc7b5882f05f6067c2f4826902610046007814b00021af401885051c4624947b78e2700210076018800f0d7a054c7008786802b3ebc93b8592802303c422b803d070e086c10e8219050a20d40f087b322fe1bdc3da812d0972070483084cc800b000c00c800f00621784003800d0d7a1414492841f1c4e104c1f7814b0002004400a813f000a086c09d813d04320a146c18d8d092e122c8e687b522fe0f741d59082802b003c0a5813f000a3512008c00f029600040018007001a012c00c800f0062052c0008003000e003410e8a9d0cda2a9a006c03109220052003c00f111e003c01880190bc2010420f84190d7a1414492814b0006001c8898015001607ac2a6812b1006201c3ed8705001a2e645cb8b91027e185c3348f5b0b5e3e12006cf01174e0dd45d24007800e49c40074007801e010400186bd0cde001c7008436800f00c400c85e1083241d40a98007039e3f82003c031001e00642f0841920ea036c06f800702ae0152003c0310032178420c8413124a0c7419186a3061a0c3c09a90750062003c06f80db01a201248968033057e02d2001c0250062003c0068333018e007402080030da61ab40038a9509822a640088a84800f003c00680030d5a031c00e86d300820ccc01f80250062001c00a8bbd17762e8c008c011060e15ac35c84b304021dbc19187e11b69001e006803f004a003c003803b1b5d001e00682f7001e104c00186bd0a0a00fc003401189663e4c05c8815060a1f844e840078666001c10e8d81027e0ecc7b6400d801e00fc0a5800d002100fe00786cd001a0094536802b001e05c45ba8031008e00042e9806900f200fc06988e11c86388c0a985ec807f0034007817116ea29b401285d300d201e402391111c4604fc66c402b82aa003a008cb7519de08740084025801e172c00786cd001a003c2ec82f716ea0094677400d8062003c1b3800d003a013c01582fb01be08447fc85cb0a2a44b415f8485071a088c75c83a32526090419180030256134c71f87d8805701640078053029605e4027804d00621af401589b9090644440658223105d00ae3668e43042200ac028803f1ec6053c7ea4059801e014c1b3804f00621af40ae81df03c626a4065882f0c4a015677b804880a7003c2e5804f801e1b3400792d7001e013401886bd0a0a0554027800500a9013e00780310bc2106420986bd06ce0bec06f80db00921bbc89684850cba42641c68501104d003602683670062013c0068047220e014c0ab802500ab2a5c6d988951b01014e0078031009e00341859189239e441c00c85e10832104c35e86e700aa1a840fa805300ae479c43c86591396019a029c18d00a6008a02ac00f0dce00c418591cf220e00642f0841908261af402b86a7023a22b477b818d098e014e4a6882680330064007405185ba0b4461c404d809a2ef4027d2d7001d01360078ba309ce176400187271775012e10e8a7c8063003c366803080931af42a2404782f2003a022c3bb00160f6c98040438b8a000411a8e608063003c018867720ae15642ed84e68063003c02185cf0bb600c402284e1092501162b8800e8087003c2ed808480730fbc8ee8c03056a0fbc2e2931d257e172c44140378a4234fa01ac037006a010a01bc039006e00740108a47148612d417b8a3f135e26cc94c87e3149e13645254043808629445218037003a003c35e84e30012065c5258021148e14642e78a4d01b22912021c6190072002401b801d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32873 : (runProg 6 (evenMask 217) (s32873,get4 s32873 0) p32873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h27 h28 h38 h52 h64 h76 h84 h90 h94 h95 h106 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7503 u95 95),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4738 u14 14) u76 76),Z864,Z864⟩,⟨Z1848,Z5250,Z1848,Z1848⟩,⟨Z2761,Z6719,Z2761,Z2761⟩⟩,⟨⟨Z165,Z3955,(R (R Z7735 u28 28) u95 95),Z165⟩,⟨Z1099,(R (R Z4865 u76 76) u106 106),Z1099,Z1099⟩,⟨(R u38 Z2031 38),(R Z5551 u107 107),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2920,Z6871,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z365 71),(R Z4168 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u84 84),(R Z4996 u14 14),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2323,Z5647,Z2323,Z2323⟩,⟨Z3328,Z7077,Z3328,Z3328⟩⟩,⟨⟨Z680,Z4494,Z680,Z680⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5128 u84 84) u106 106),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2542 121),(R Z5797 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,Z7269,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3792,Z7549,(R u65 Z25 65)⟩,⟨(R u27 Z935 27),(R (R Z4763 u76 76) u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1871,(R Z5281 u107 107),Z1871,Z1871⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6743,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z247,(R Z4020 u76 76),(R Z7786 u95 95),Z247⟩,⟨(R Z1127 u94 94),(R Z4891 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2075,Z5569,Z2075,Z2075⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4220 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5027 u14 14) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5681,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3378,(R Z7131 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R Z4574 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,(R (R Z5157 u84 84) u107 107),Z1706,Z1706⟩,⟨(R u116 Z2602 116),Z5824,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R Z7597 u95 95),(R u1 Z41 1)⟩,⟨Z1023,(R Z4814 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1935 38),Z5301,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2848,Z6795,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R Z4056 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z4917 u14 14) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2105,Z5592,Z2105,Z2105⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6938,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z515,(R Z4388 u107 107),Z515,Z515⟩,⟨Z1461,(R Z5052 u14 14),Z1461,Z1461⟩,⟨(R u127 Z2435 127),(R (R Z5754 u106 106) u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3437,Z7176,Z3437,Z3437⟩⟩,⟨⟨Z765,(R Z4608 u107 107),Z765,Z765⟩,⟨(R Z1762 u106 106),(R Z5175 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2647 116),Z5857,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3661,Z7399,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R Z7654 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z4833 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5523 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2869 127),(R Z6840 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4116 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1202,(R Z4971 u14 14),Z1202,Z1202⟩,⟨(R Z2213 u44 44),(R Z5622 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3193 62),Z7010,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4446,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u27 Z1564 27),(R Z5108 u84 84),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2493 108),(R Z5772 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3503,Z7232,Z3503,Z3503⟩⟩,⟨⟨Z808,Z4675,Z808,Z808⟩,⟨Z1794,Z5230,Z1794,Z1794⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6305,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3713,(R Z7448 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7516,(R u1 Z12 1)⟩,⟨Z887,(R (R Z4747 u14 14) u76 76),Z887,Z887⟩,⟨(R u108 Z1853 108),Z5255,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2770 u125 125),Z6724,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3978 u76 76) u84 84),(R Z7745 u28 28),(R Z190 u84 84)⟩,⟨Z1103,(R (R Z4872 u76 76) u107 107),Z1103,Z1103⟩,⟨Z2036,(R Z5555 u107 107),Z2036,Z2036⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4174 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5000 u14 14),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2334,(R Z5664 u106 106),Z2334,Z2334⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨Z691,Z4502,Z691,Z691⟩,⟨(R u1 Z1668 1),(R Z5132 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2550 121),(R Z5805 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3548,Z7278,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R Z7568 u28 28),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4770 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1879 38),Z5286,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z2809 126),Z6758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z285,(R Z4028 u76 76),Z7818,Z285⟩,⟨(R u7 Z1135 7),(R Z4896 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),Z5574,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6905,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u27 Z1362 27) u28 28),(R Z5034 u14 14),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R (R Z2396 u102 102) u106 106),Z5685,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3386,(R Z7140 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4580 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1718 38),(R (R Z5161 u84 84) u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2625,Z5832,Z2625,Z2625⟩,⟨Z3617,Z7338,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7607,(R u65 Z62 65)⟩,⟨Z1041,(R Z4819 u76 76),Z1041,Z1041⟩,⟨(R u38 Z1940 38),Z5307,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2852,(R Z6808 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4084 u14 14) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,(R Z4924 u14 14),Z1183,Z1183⟩,⟨Z2141,(R Z5609 u106 106),Z2141,Z2141⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6950 u95 95),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4400,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1490,(R (R Z5063 u84 84) u106 106),Z1490,Z1490⟩,⟨Z2463,(R (R Z5758 u106 106) u107 107),Z2463,Z2463⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩,⟨⟨(R Z780 u14 14),(R Z4616 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1767,(R Z5183 u84 84),Z1767,Z1767⟩,⟨(R u116 Z2693 116),Z5866,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3675,(R Z7413 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7673,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z4839 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5527,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6845 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4140 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R Z4975 u14 14),Z1207,Z1207⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z5628,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨(R u127 Z3254 127),Z7022,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z628,Z4458,Z628,Z628⟩,⟨Z1608,(R Z5112 u84 84),Z1608,Z1608⟩,⟨Z2507,(R Z5777 u106 106),Z2507,Z2507⟩,⟨Z3510,Z7243,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z814 1),Z4684,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),Z5235,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,(R Z6409 u28 28),Z2719,Z2719⟩,⟨Z3719,Z7462,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z7526 u28 28),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),(R (R Z4754 u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,(R Z5271 u106 106),Z1857,Z1857⟩,⟨(R u62 Z2777 62),Z6734,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3994 u76 76),(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R Z4879 u76 76),Z1109,Z1109⟩,⟨(R u38 Z2044 38),Z5560,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u57 Z2943 57),Z6889,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5015 u14 14) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),(R Z5668 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4556 u106 106) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u52 52),(R Z5812 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3577,Z7295,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7582,(R u65 Z33 65)⟩,⟨Z971,(R (R Z4775 u76 76) u107 107),Z971,Z971⟩,⟨(R Z1920 u102 102),Z5290,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨(R Z295 u102 102),(R Z4034 u76 76),Z7834,(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z4904 u14 14) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4239,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u27 Z1366 27) u28 28),(R Z5042 u14 14),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨Z2405,Z5693,Z2405,Z2405⟩,⟨Z3413,Z7149,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z4592 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5166 u84 84),Z1726,Z1726⟩,⟨(R Z2634 u52 52),Z5841,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,(R Z7364 u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7615,(R u65 Z66 65)⟩,⟨Z1049,(R Z4823 u76 76),Z1049,Z1049⟩,⟨(R u38 Z1950 38),(R Z5511 u106 106),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z2859 127),Z6813,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4096 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R Z4931 u14 14),Z1193,Z1193⟩,⟨Z2161,(R Z5613 u106 106),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6965,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z557,Z4416,Z557,Z557⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5068 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5763 u106 106),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3470,Z7209,Z3470,Z3470⟩⟩,⟨⟨Z788,Z4644,Z788,Z788⟩,⟨Z1773,(R Z5188 u84 84),Z1773,Z1773⟩,⟨(R u116 Z2698 116),Z6029,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3691,Z7423,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z155,Z3879,(R Z7690 u28 28),Z155⟩,⟨Z1080,(R Z4844 u76 76),Z1080,Z1080⟩,⟨(R u71 Z2016 71),(R (R Z5542 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6856,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4150 u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R (R Z4981 u14 14) u106 106),Z1222,Z1222⟩,⟨Z2295,Z5634,Z2295,Z2295⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z7047,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z635,(R Z4476 u106 106),Z635,Z635⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5118 u84 84) u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z5784 u106 106),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,(R Z7251 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z843 65),Z4699,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5240,Z1819,Z1819⟩,⟨Z2741,Z6509,Z2741,Z2741⟩,⟨Z3737,Z7474,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z7539,(R u65 Z20 65)⟩,⟨(R u27 Z919 27),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5275 u106 106),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6739 u95 95),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4010 u76 76) u106 106),(R Z7770 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z4886 u76 76),Z1121,Z1121⟩,⟨Z2055,Z5564,Z2055,Z2055⟩,⟨(R u57 Z2948 57),Z6893,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1322 90),(R (R Z5019 u14 14) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u62 Z2354 62),(R Z5674 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4564 u106 106),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5152 u84 84) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),Z5819,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3596,(R Z7310 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7591 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4779 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1925 38),Z5295,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2831,Z6786,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z304 7),(R Z4044 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5588 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6920,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z493,Z4248,Z493,Z493⟩,⟨Z1449,(R Z5047 u14 14),Z1449,Z1449⟩,⟨(R Z2426 u63 63),Z5698,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4600 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5170 u84 84),Z1754,Z1754⟩,⟨(R u116 Z2643 116),Z5848,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3649,Z7383,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7637,(R u65 Z70 65)⟩,⟨Z1058,(R (R Z4829 u76 76) u107 107),Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5515,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,(R Z6829 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),(R Z4106 u14 14),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1198,(R Z4935 u14 14),Z1198,Z1198⟩,⟨Z2206,(R Z5618 u107 107),Z2206,Z2206⟩,⟨(R u62 Z3183 62),(R Z6995 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z599,(R Z4432 u106 106),Z599,Z599⟩,⟨(R u27 Z1554 27),(R Z5103 u84 84),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2485 108),(R Z5768 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3495,Z7221,Z3495,Z3495⟩⟩,⟨⟨Z804,Z4658,Z804,Z804⟩,⟨Z1787,(R Z5225 u106 106),Z1787,Z1787⟩,⟨(R u116 Z2706 116),Z6209,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3707,(R (R Z7444 u28 28) u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z161,(R Z3903 u84 84),Z7706,Z161⟩,⟨Z1086,(R (R Z4861 u76 76) u106 106),Z1086,Z1086⟩,⟨(R u71 Z2022 71),(R Z5546 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z6862,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4158 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R Z4989 u14 14),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2318,Z5639,Z2318,Z2318⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨Z649,Z4484,Z649,Z649⟩,⟨Z1649,(R Z5122 u84 84),Z1649,Z1649⟩,⟨(R u57 Z2525 57),(R Z5792 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3525,(R Z7259 u95 95),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),Z4716,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5244,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2749,(R Z6579 u95 95),Z2749,Z2749⟩,⟨Z3753,Z7494,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7506,(R u1 Z5 1)⟩,⟨Z868,(R (R (R Z4742 u14 14) u76 76) u107 107),Z868,Z868⟩,⟨(R u108 Z1849 108),Z5251,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2766 u125 125),Z6720,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z166,(R (R Z3974 u14 14) u76 76),(R Z7741 u28 28),Z166⟩,⟨Z1100,(R (R Z4866 u76 76) u106 106),Z1100,Z1100⟩,⟨(R u38 Z2032 38),(R Z5552 u107 107),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u116 Z2923 116),Z6873,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4170 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),(R Z4997 u14 14),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2325,Z5648,Z2325,Z2325⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩,⟨⟨Z683,Z4495,Z683,Z683⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5129 u84 84) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z5802 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7272,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,Z7552,(R u65 Z26 65)⟩,⟨Z940,(R (R Z4764 u76 76) u84 84),Z940,Z940⟩,⟨(R u38 Z1873 38),(R Z5282 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 Z2800 126),(R Z6754 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4022 u76 76),Z7798,(R u38 Z263 38)⟩,⟨(R Z1128 u94 94),(R Z4892 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5570,Z2076,Z2076⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5029 u14 14),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2377 126),Z5682,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7132 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4575 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5158 u84 84) u107 107),Z1712,Z1712⟩,⟨Z2605,Z5825,Z2605,Z2605⟩,⟨Z3614,Z7332,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7599 u95 95),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4816 u76 76) u106 106),Z1025,Z1025⟩,⟨(R u38 Z1936 38),Z5303,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2849 u63 63),(R Z6796 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4068 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z4918 u14 14) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6940,Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4392,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1464,(R Z5054 u14 14),Z1464,Z1464⟩,⟨(R u127 Z2437 127),(R (R Z5755 u106 106) u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3439,Z7182,Z3439,Z3439⟩⟩,⟨⟨Z775,(R Z4610 u107 107),Z775,Z775⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5179 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2648 116),Z5858,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3670,Z7400,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7661,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R Z4834 u76 76),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5524,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,(R Z6841 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z334,(R Z4122 u84 84),Z334,Z334⟩,⟨Z1203,(R Z4972 u14 14),Z1203,Z1203⟩,⟨(R u108 Z2285 108),(R Z5623 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7011,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4450,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u27 Z1565 27),(R Z5109 u84 84),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2495,(R Z5774 u106 106),Z2495,Z2495⟩,⟨Z3505,(R Z7238 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z809 u76 76),Z4677,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1797,Z5231,Z1797,Z1797⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6311 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3715,(R Z7450 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R (R Z7522 u28 28) u95 95),(R u1 Z13 1)⟩,⟨(R u90 Z895 90),(R (R Z4748 u14 14) u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u116 Z1854 116),(R (R Z5268 u106 106) u107 107),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2771 u125 125),Z6725,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3979 u76 76) u84 84),(R Z7747 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,(R (R Z4873 u76 76) u107 107),Z1105,Z1105⟩,⟨Z2038,(R Z5556 u107 107),Z2038,Z2038⟩,⟨(R u57 Z2940 57),Z6886,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4176 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5012 u14 14) u106 106) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2336,(R Z5665 u106 106),Z2336,Z2336⟩,⟨Z3341,Z7089,Z3341,Z3341⟩⟩,⟨⟨Z693,Z4506,Z693,Z693⟩,⟨(R u1 Z1672 1),(R Z5133 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z5807 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7280,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,Z7572,(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4771 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1897,Z5287,Z1897,Z1897⟩,⟨(R u126 Z2813 126),Z6759,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z287,(R Z4030 u76 76),Z7820,Z287⟩,⟨(R u7 Z1137 7),(R Z4898 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u102 102),Z5575,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6906,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5036 u14 14),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2401,Z5687,Z2401,Z2401⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z4582 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R Z5162 u84 84) u107 107),Z1720,Z1720⟩,⟨Z2626,Z5833,Z2626,Z2626⟩,⟨Z3618,Z7347,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,Z7611,(R u65 Z63 65)⟩,⟨Z1044,(R Z4820 u76 76),Z1044,Z1044⟩,⟨(R u38 Z1945 38),Z5308,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2853 127),Z6810,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4086 u14 14) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1187,(R Z4925 u14 14),Z1187,Z1187⟩,⟨(R Z2157 u44 44),(R Z5610 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6951,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5064 u84 84) u107 107),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2469,(R (R Z5759 u106 106) u107 107),Z2469,Z2469⟩,⟨Z3446,Z7204,Z3446,Z3446⟩⟩,⟨⟨(R Z782 u14 14),Z4631,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1768,(R Z5184 u84 84),Z1768,Z1768⟩,⟨(R u116 Z2694 116),Z5869,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3677,Z7415,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,Z7675,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4841 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5528,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6847 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4142 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z4976 u14 14),Z1210,Z1210⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z5629,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7026,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z4460,Z629,Z629⟩,⟨Z1609,(R Z5113 u84 84),Z1609,Z1609⟩,⟨(R u57 Z2509 57),(R Z5779 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R (R Z7248 u28 28) u95 95),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R Z5237 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z6431,Z2735,Z2735⟩,⟨Z3722,Z7463,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R Z7530 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R (R Z4755 u76 76) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5272 u106 106),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6735,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3996 u76 76),(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z4880 u76 76),Z1114,Z1114⟩,⟨(R u38 Z2046 38),Z5561,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z2944 57),Z6890,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z5016 u14 14) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),(R Z5669 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),(R Z4558 u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5149 u84 84) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u52 52),(R Z5814 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3579,Z7301,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7588 u28 28) u95 95),(R u65 Z34 65)⟩,⟨Z973,(R Z4776 u76 76),Z973,Z973⟩,⟨(R Z1921 u102 102),Z5292,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2826,Z6782,Z2826,Z2826⟩⟩,⟨⟨(R Z296 u102 102),(R Z4038 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z4907 u14 14) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5581,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6912,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4240,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),(R Z5043 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2408,Z5694,Z2408,Z2408⟩,⟨Z3415,Z7152,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4594 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1729 38),(R Z5167 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2635 u52 52),Z5844,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z7371,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,Z7618,(R u65 Z67 65)⟩,⟨Z1051,(R Z4824 u76 76),Z1051,Z1051⟩,⟨Z1977,(R Z5512 u107 107),Z1977,Z1977⟩,⟨(R u127 Z2860 127),Z6818,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4098 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1194,(R Z4932 u14 14),Z1194,Z1194⟩,⟨(R Z2162 u44 44),(R Z5614 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6976,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4422,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 Z1504 62),(R Z5069 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2481 108),(R Z5764 u106 106),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3471,Z7216,Z3471,Z3471⟩⟩,⟨⟨Z794,Z4650,Z794,Z794⟩,⟨Z1776,(R Z5190 u84 84),Z1776,Z1776⟩,⟨(R u116 Z2700 116),Z6031,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3694,Z7428,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z157,Z3881,(R Z7691 u28 28),Z157⟩,⟨Z1081,(R Z4845 u76 76),Z1081,Z1081⟩,⟨(R u71 Z2018 71),(R Z5543 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2905 116),Z6857,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4152 u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z4985 u14 14),Z1223,Z1223⟩,⟨Z2302,Z5635,Z2302,Z2302⟩,⟨Z3317,Z7048,Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4478 u107 107),Z644,Z644⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5119 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5786 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7252 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),Z4700,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5241,Z1822,Z1822⟩,⟨Z2743,Z6513,Z2743,Z2743⟩,⟨Z3738,Z7489,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z7540,(R u65 Z21 65)⟩,⟨(R u27 Z922 27),(R (R Z4760 u76 76) u84 84),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u108 Z1862 108),(R Z5277 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2787 62),Z6740,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4012 u76 76) u106 106),(R Z7776 u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4887 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2061,Z5566,Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4214 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),(R (R Z5021 u14 14) u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5675 u107 107),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3373,Z7121,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R Z4566 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R (R Z5153 u84 84) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2590 116),Z5820,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3608,Z7314,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7592 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4780 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1928 38),Z5296,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2832,Z6787,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4050 u14 14) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z4913 u14 14) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5589 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6921,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u27 Z496 27),(R Z4381 u106 106),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z1450,(R Z5048 u14 14),Z1450,Z1450⟩,⟨(R Z2427 u63 63),Z5699,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3428,Z7160,Z3428,Z3428⟩⟩,⟨⟨(R Z754 u95 95),(R Z4602 u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5172 u84 84),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 Z2644 116),Z5850,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3651,Z7385,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R Z7644 u28 28),(R u65 Z71 65)⟩,⟨Z1064,(R Z4830 u76 76),Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z5517,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2865 127),Z6831,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4108 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1199,(R Z4966 u14 14),Z1199,Z1199⟩,⟨Z2207,(R Z5619 u107 107),Z2207,Z2207⟩,⟨(R u62 Z3190 62),(R Z6996 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z611,(R Z4434 u107 107),Z611,Z611⟩,⟨Z1555,(R (R Z5105 u84 84) u106 106),Z1555,Z1555⟩,⟨(R u108 Z2487 108),(R Z5769 u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3498,Z7222,Z3498,Z3498⟩⟩,⟨⟨(R Z805 u76 76),Z4662,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,(R Z5226 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2709 116),Z6211,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3708,(R Z7445 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z162,Z3918,Z7713,Z162⟩,⟨Z1088,(R (R Z4862 u76 76) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5547 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,Z6863,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z362 71),(R Z4162 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u84 84),(R (R Z4992 u14 14) u106 106),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2319,Z5640,Z2319,Z2319⟩,⟨Z3322,(R Z7072 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z650,Z4486,Z650,Z650⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5123 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u121 Z2535 121),(R Z5793 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z7265,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z854 65),Z4724,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5245,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2755,Z6611,Z2755,Z2755⟩,⟨Z3754,Z7495,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7512 u28 28),(R u1 Z6 1)⟩,⟨Z877,(R (R Z4745 u14 14) u76 76),Z877,Z877⟩,⟨(R u116 Z1850 116),Z5252,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2767 u125 125),(R Z6721 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3976 u14 14) u76 76),(R Z7742 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1101,(R (R Z4869 u76 76) u107 107),Z1101,Z1101⟩,⟨(R u38 Z2033 38),(R Z5553 u107 107),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2928 u128 128),Z6875,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4171 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z4998 u14 14),Z1235,Z1235⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨Z3335,Z7082,Z3335,Z3335⟩⟩,⟨⟨Z685,Z4498,Z685,Z685⟩,⟨Z1659,(R Z5130 u84 84),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z5803 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,Z7273,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,Z7558,(R u65 Z27 65)⟩,⟨Z956,(R (R Z4765 u76 76) u84 84),Z956,Z956⟩,⟨(R u38 Z1874 38),(R Z5283 u107 107),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 Z2803 126),Z6756,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4024 u76 76),Z7800,(R u38 Z266 38)⟩,⟨Z1129,(R Z4894 u76 76),Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z5572,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2963 121),Z6901,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4226,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1353 27),(R Z5030 u14 14),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 Z2384 126),Z5683,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4576 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1713 38),(R (R Z5159 u84 84) u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2611 u122 122),Z5826,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,(R Z7334 u95 95),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z7605,(R u1 Z44 1)⟩,⟨Z1028,(R (R Z4817 u76 76) u107 107),Z1028,Z1028⟩,⟨(R u38 Z1937 38),Z5304,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2850 u63 63),Z6800,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4074 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z4919 u14 14) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5595,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6947,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4394,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1469,(R Z5059 u84 84),Z1469,Z1469⟩,⟨(R Z2449 u107 107),(R (R Z5756 u106 106) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3441,(R Z7192 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z777,(R Z4612 u107 107),Z777,Z777⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5180 u84 84),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2649 116),Z5860,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3671,Z7405,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,Z7662,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z4835 u76 76),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5525,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,(R Z6842 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),(R Z4136 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,(R Z4973 u14 14),Z1205,Z1205⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),Z5625,(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨(R u126 Z3207 126),Z7016,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4452,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1577 u63 63),(R Z5110 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2498 108),(R Z5775 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3506,Z7240,Z3506,Z3506⟩⟩,⟨⟨(R Z810 u76 76),Z4679,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1813 u107 107),Z5232,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6405,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3716,(R Z7455 u95 95),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R Z7523 u28 28),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R (R Z4749 u14 14) u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1855 108),(R Z5269 u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2772,Z6726,Z2772,Z2772⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z3980 u76 76) u84 84),(R Z7748 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1106,(R (R Z4874 u76 76) u107 107),Z1106,Z1106⟩,⟨(R u38 Z2041 38),(R Z5557 u107 107),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4178 u84 84),Z386,Z386⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5013 u14 14) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2342 u125 125),(R Z5666 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7090,Z3351,Z3351⟩⟩,⟨⟨Z696,Z4508,Z696,Z696⟩,⟨(R u1 Z1675 1),(R Z5134 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,(R Z5808 u107 107),Z2556,Z2556⟩,⟨Z3572,Z7282,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4772 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1914,Z5288,Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z6773,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4032 u76 76),Z7824,Z290⟩,⟨(R u7 Z1139 7),(R Z4899 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,Z5577,Z2081,Z2081⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z444,Z4237,Z444,Z444⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5039 u14 14),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2402,Z5689,Z2402,Z2402⟩,⟨Z3390,Z7146,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4584 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1723 38),(R (R Z5163 u84 84) u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2631,Z5835,Z2631,Z2631⟩,⟨Z3619,(R Z7354 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,Z7612,(R u65 Z64 65)⟩,⟨Z1046,(R Z4821 u76 76),Z1046,Z1046⟩,⟨(R u38 Z1948 38),Z5310,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2855,Z6811,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4088 u14 14) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R (R Z4927 u14 14) u106 106),Z1189,Z1189⟩,⟨(R Z2159 u44 44),(R Z5611 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6953,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5065 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5761 u106 106),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3447,(R Z7205 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z783,Z4634,Z783,Z783⟩,⟨Z1770,(R Z5185 u84 84),Z1770,Z1770⟩,⟨(R u116 Z2695 116),Z6005,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3679,Z7417,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R (R Z7688 u28 28) u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1078,(R Z4842 u76 76),Z1078,Z1078⟩,⟨(R u71 Z2012 71),Z5529,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2902 u64 64),(R Z6848 u95 95),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4143 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R Z4977 u14 14),Z1212,Z1212⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5630,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z7043 u28 28),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,Z4462,Z631,Z631⟩,⟨Z1614,(R Z5115 u84 84),Z1614,Z1614⟩,⟨(R u57 Z2512 57),(R Z5781 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,(R Z7249 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),Z4695,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5238 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z6493 u28 28),Z2738,Z2738⟩,⟨Z3733,Z7465,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R Z7531 u95 95),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z4756 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1859 108),(R Z5273 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2781 62),Z6737,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3998 u76 76),(R Z7754 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R Z4883 u76 76),Z1115,Z1115⟩,⟨Z2047,Z5562,Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R Z6891 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1316 90),(R (R Z5017 u14 14) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2348,(R Z5670 u106 106),Z2348,Z2348⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨(R Z703 u94 94),(R Z4560 u106 106),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5150 u84 84) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2585,Z5817,Z2585,Z2585⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7589 u28 28),Z35⟩,⟨Z976,(R Z4777 u76 76),Z976,Z976⟩,⟨(R Z1922 u102 102),Z5293,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2828,(R Z6783 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z298 u102 102),(R Z4040 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z4909 u14 14) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5582,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6918,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4244,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5044 u14 14),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2423,Z5695,Z2423,Z2423⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4596 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z5168 u84 84),Z1732,Z1732⟩,⟨(R u116 Z2640 116),Z5845,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3645,Z7372,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,Z7620,(R u65 Z68 65)⟩,⟨Z1054,(R Z4826 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5513,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2862 127),Z6821,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4100 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1195,(R Z4933 u14 14),Z1195,Z1195⟩,⟨Z2200,(R Z5615 u106 106),Z2200,Z2200⟩,⟨(R u62 Z3181 62),(R Z6983 u95 95),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4423,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u62 Z1509 62),(R Z5070 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2482,(R Z5765 u106 106),Z2482,Z2482⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z799,Z4654,Z799,Z799⟩,⟨Z1777,Z5222,Z1777,Z1777⟩,⟨(R u116 Z2703 116),(R Z6195 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3696,(R Z7434 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z158,(R Z3895 u76 76),(R Z7692 u28 28),Z158⟩,⟨Z1082,(R Z4846 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5544 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,Z6858,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4154 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,(R Z4987 u14 14),Z1224,Z1224⟩,⟨Z2310,Z5636,Z2310,Z2310⟩,⟨Z3318,Z7050,Z3318,Z3318⟩⟩,⟨⟨Z646,Z4481,Z646,Z646⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5120 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),(R Z5790 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3522,(R Z7254 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z5242,Z1825,Z1825⟩,⟨Z2744,(R Z6539 u28 28),Z2744,Z2744⟩,⟨Z3739,(R Z7491 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7541,(R u65 Z22 65)⟩,⟨(R u27 Z926 27),(R (R Z4761 u76 76) u84 84),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u116 Z1863 116),(R Z5278 u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6741,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7782 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R Z4889 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,Z5567,Z2073,Z2073⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4216 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5023 u14 14) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),(R Z5676 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z4570 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5154 u84 84) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2598 116),Z5821,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3610,Z7320,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4781 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1930 38),Z5299,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2837,Z6788,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4052 u14 14) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R (R Z4915 u14 14) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z5590,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6923 u95 95),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4384 u106 106),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1455,(R Z5049 u14 14),Z1455,Z1455⟩,⟨(R u127 Z2430 127),Z5703,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3430,Z7162,Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4603 u107 107),Z758,Z758⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5173 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 Z2645 116),Z5853,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3653,Z7387,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7646 u28 28),Z88⟩,⟨Z1067,(R Z4831 u76 76),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5519,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2866 127),Z6834,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4112 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1200,(R Z4967 u14 14),Z1200,Z1200⟩,⟨(R Z2210 u44 44),(R Z5620 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3191 62),(R Z6998 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z615,Z4438,Z615,Z615⟩,⟨Z1556,(R (R Z5106 u84 84) u107 107),Z1556,Z1556⟩,⟨Z2489,(R Z5770 u106 106),Z2489,Z2489⟩,⟨Z3500,Z7227,Z3500,Z3500⟩⟩,⟨⟨(R Z806 u76 76),Z4666,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,Z5228,Z1790,Z1790⟩,⟨(R u116 Z2713 116),Z6269,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3710,(R Z7446 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R Z3939 u107 107),Z7718,Z163⟩,⟨Z1090,(R (R Z4863 u76 76) u106 106),Z1090,Z1090⟩,⟨Z2024,(R Z5548 u106 106),Z2024,Z2024⟩,⟨(R u116 Z2916 116),Z6864,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4164 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),(R (R Z4993 u14 14) u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2320,Z5641,Z2320,Z2320⟩,⟨Z3326,Z7075,Z3326,Z3326⟩⟩,⟨⟨Z651,Z4490,Z651,Z651⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5124 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),(R Z5794 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z7266,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,(R Z5248 u106 106),Z1845,Z1845⟩,⟨Z2757,Z6713,Z2757,Z2757⟩,⟨Z3756,Z7501,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R Z7513 u95 95),(R u1 Z7 1)⟩,⟨Z880,(R (R Z4746 u14 14) u76 76),Z880,Z880⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5254,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2769 u125 125),Z6723,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3977 u76 76) u84 84),(R Z7743 u28 28),(R Z189 u76 76)⟩,⟨Z1102,(R (R Z4870 u76 76) u107 107),Z1102,Z1102⟩,⟨Z2035,(R Z5554 u107 107),Z2035,Z2035⟩,⟨(R u57 Z2938 57),Z6884,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4172 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4999 u14 14),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2332,(R (R Z5663 u106 106) u107 107),Z2332,Z2332⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩,⟨⟨Z689,Z4500,Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5131 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z5804 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,Z7275,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,Z7567,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4766 u76 76) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u38 Z1877 38),Z5285,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4026 u76 76),Z7809,(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R Z4895 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),Z5573,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6903,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4228,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1358 27),(R Z5033 u14 14),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2390 126),Z5684,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,(R Z7139 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z4578 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1717 38),(R (R Z5160 u84 84) u107 107),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2613,Z5830,Z2613,Z2613⟩,⟨Z3616,Z7337,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z7606,(R u1 Z45 1)⟩,⟨Z1032,(R Z4818 u76 76),Z1032,Z1032⟩,⟨(R u38 Z1939 38),Z5305,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2851 u63 63),Z6806,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4076 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z4923 u14 14),Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5608 u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6949 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4396,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1470,(R Z5061 u84 84),Z1470,Z1470⟩,⟨Z2454,(R (R Z5757 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3443,Z7196,Z3443,Z3443⟩⟩,⟨⟨(R Z779 u14 14),(R Z4614 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1766,(R Z5181 u84 84),Z1766,Z1766⟩,⟨Z2665,Z5864,Z2665,Z2665⟩,⟨Z3672,Z7412,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,Z7668,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R Z4836 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5526,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R Z6843 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R Z4138 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,(R Z4974 u14 14),Z1206,Z1206⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),Z5626,(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7017,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z625,Z4454,Z625,Z625⟩,⟨Z1606,(R Z5111 u84 84),Z1606,Z1606⟩,⟨(R Z2504 u128 128),(R Z5776 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3509,Z7242,Z3509,Z3509⟩⟩,⟨⟨Z811,Z4680,Z811,Z811⟩,⟨Z1814,Z5233,Z1814,Z1814⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6407,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3718,Z7461,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7525 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),(R (R Z4751 u76 76) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u116 Z1856 116),(R Z5270 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2774 62),Z6731,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z194,(R Z3984 u76 76),(R Z7749 u28 28),Z194⟩,⟨Z1108,(R Z4877 u76 76),Z1108,Z1108⟩,⟨(R u38 Z2042 38),Z5559,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2942 57),Z6888,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4180 u84 84),Z387,Z387⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5014 u14 14) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2344 u125 125),(R Z5667 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4554 u106 106) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5135 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z5809 u107 107),Z2560,Z2560⟩,⟨Z3574,Z7284,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7581,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z4774 u76 76) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1919 u102 102),Z5289,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2821 u102 102),Z6779,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z294,(R Z4033 u76 76),Z7826,Z294⟩,⟨(R u7 Z1141 7),(R Z4901 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u102 102),Z5578,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4238,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5040 u14 14),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2403,Z5690,Z2403,Z2403⟩,⟨Z3412,Z7147,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R Z4590 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1724 38),(R Z5165 u84 84),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2632,Z5838,Z2632,Z2632⟩,⟨Z3620,(R Z7356 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,Z7613,(R u65 Z65 65)⟩,⟨Z1047,(R Z4822 u76 76),Z1047,Z1047⟩,⟨(R u38 Z1949 38),Z5509,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z2856 127),Z6812,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4092 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,(R Z4929 u14 14),Z1191,Z1191⟩,⟨(R Z2160 u44 44),(R Z5612 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z551,Z4412,Z551,Z551⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5066 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5762 u106 106),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3469,Z7207,Z3469,Z3469⟩⟩,⟨⟨Z787,Z4642,Z787,Z787⟩,⟨Z1771,(R Z5187 u84 84),Z1771,Z1771⟩,⟨(R u116 Z2697 116),Z6007,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3689,Z7418,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7689 u28 28),Z141⟩,⟨Z1079,(R Z4843 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5530,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6850 u95 95),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4144 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R Z4979 u14 14),Z1217,Z1217⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5633,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7046,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4474 u106 106),Z632,Z632⟩,⟨Z1620,(R (R Z5117 u84 84) u106 106),Z1620,Z1620⟩,⟨(R u57 Z2515 57),(R Z5783 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R Z7250 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z840 65),Z4698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5239,Z1818,Z1818⟩,⟨Z2740,(R Z6495 u28 28),Z2740,Z2740⟩,⟨Z3735,Z7469,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R Z7533 u95 95),(R u65 Z19 65)⟩,⟨Z917,(R (R (R Z4758 u76 76) u84 84) u106 106),Z917,Z917⟩,⟨(R u116 Z1860 116),(R Z5274 u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u62 Z2783 62),(R Z6738 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u76 76),(R Z7760 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z4884 u76 76),Z1118,Z1118⟩,⟨Z2050,Z5563,Z2050,Z2050⟩,⟨(R u57 Z2946 57),(R Z6892 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4202,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1317 90),(R (R Z5018 u14 14) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u62 Z2351 62),(R Z5672 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,Z7102,Z3359,Z3359⟩⟩,⟨⟨(R Z704 u94 94),(R Z4562 u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5151 u84 84) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2586 u52 52),Z5818,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨Z982,(R Z4778 u76 76),Z982,Z982⟩,⟨Z1923,Z5294,Z1923,Z1923⟩,⟨Z2829,Z6785,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z302 7),(R Z4042 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4911 u14 14) u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5584,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4246,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1447,(R Z5045 u14 14),Z1447,Z1447⟩,⟨(R Z2425 u63 63),Z5696,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3425,Z7155,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4598 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5169 u84 84),Z1741,Z1741⟩,⟨(R u116 Z2642 116),Z5847,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7624,(R u65 Z69 65)⟩,⟨Z1056,(R (R Z4828 u76 76) u106 106),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5514,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z6823,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),(R Z4103 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z4934 u14 14),Z1197,Z1197⟩,⟨Z2204,(R Z5617 u107 107),Z2204,Z2204⟩,⟨(R u62 Z3182 62),(R Z6993 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4430 u106 106),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u62 Z1515 62),(R Z5071 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2484,(R Z5766 u106 106),Z2484,Z2484⟩,⟨Z3475,Z7219,Z3475,Z3475⟩⟩,⟨⟨Z800,Z4655,Z800,Z800⟩,⟨Z1782,Z5223,Z1782,Z1782⟩,⟨(R u116 Z2704 116),Z6203,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3706,Z7438,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z160,(R Z3898 u14 14),(R Z7699 u95 95),Z160⟩,⟨Z1084,(R (R Z4860 u76 76) u106 106),Z1084,Z1084⟩,⟨(R u71 Z2021 71),(R Z5545 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2910 116),Z6860,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4156 u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R Z4988 u14 14),Z1228,Z1228⟩,⟨Z2316,Z5638,Z2316,Z2316⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨Z647,Z4483,Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5121 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2524 57),(R Z5791 u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3524,(R Z7256 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z849 65),Z4712,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5243,Z1831,Z1831⟩,⟨Z2748,(R Z6577 u95 95),Z2748,Z2748⟩,⟨Z3750,Z7493,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7547,(R u65 Z23 65)⟩,⟨(R u27 Z932 27),(R (R Z4762 u76 76) u84 84),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5280 u107 107),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 Z2790 62),Z6742,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4018 u76 76),(R Z7784 u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R Z4890 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,Z5568,Z2074,Z2074⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4218 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5026 u14 14) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z5677 u107 107),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3376,(R Z7129 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R Z4571 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R (R Z5155 u84 84) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2599 116),Z5823,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3612,(R Z7322 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4813 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1931 38),Z5300,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2838,Z6794,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z314 7),(R Z4054 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R (R Z4916 u14 14) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z5591,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6926,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u27 Z503 27),(R Z4386 u107 107),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1458,(R Z5051 u14 14),Z1458,Z1458⟩,⟨Z2431,(R (R Z5753 u106 106) u107 107),Z2431,Z2431⟩,⟨Z3433,Z7164,Z3433,Z3433⟩⟩,⟨⟨Z764,(R Z4604 u107 107),Z764,Z764⟩,⟨(R Z1761 u102 102),(R Z5174 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2646 116),Z5855,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,Z7398,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R Z7647 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z4832 u76 76),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5522 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2868 127),(R (R Z6839 u28 28) u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4114 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1201,(R (R Z4969 u14 14) u106 106),Z1201,Z1201⟩,⟨(R Z2212 u44 44),(R Z5621 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3192 62),(R Z7003 u95 95),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z618,Z4442,Z618,Z618⟩,⟨(R u27 Z1559 27),(R Z5107 u84 84),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2491 108),(R Z5771 u106 106),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3501,(R Z7228 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z807 u76 76),Z4668,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1791,Z5229,Z1791,Z1791⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6271,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3712,(R Z7447 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,Z3947,(R (R Z7734 u28 28) u95 95),Z164⟩,⟨Z1098,(R (R Z4864 u76 76) u106 106),Z1098,Z1098⟩,⟨Z2030,(R Z5549 u106 106),Z2030,Z2030⟩,⟨(R u116 Z2917 116),Z6869,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4166 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,(R Z4994 u14 14),Z1232,Z1232⟩,⟨Z2321,Z5645,Z2321,Z2321⟩,⟨Z3327,Z7076,Z3327,Z3327⟩⟩,⟨⟨Z679,Z4492,Z679,Z679⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5125 u84 84),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5796 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3531,Z7267,Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4737 u14 14) u76 76),Z859,Z859⟩,⟨(R u116 Z1847 116),(R Z5249 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,Z6717,Z2758,Z2758⟩,⟨Z3757,(R Z7502 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32873 ok32873)
