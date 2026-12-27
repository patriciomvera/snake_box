import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s33902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929035) (lf 8781415882289246978086) (lf 90117)) (node (lf 2080595991) (lf 8412616103305648078876) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 123152416636986) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500755045) (lf 138002266128458) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187977) (lf 900818890580885556) (lf 1187977) (lf 1187977)) (node (lf 30239724199971) (lf 900825483422728236) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477220814650114056) (lf 9150539935839179931724) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 974903) (lf 7010510420318724866056) (lf 974903) (lf 974903))) (node (node (lf 11879587985) (lf 981890281211904064) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 1026919677798334516) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 3293455) (lf 7305631306099873546252) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 123152416636939) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 1130512368456482842) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 891794097059708948) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 963856091224653852) (lf 8781559997477323096102) (lf 1597573)) (node (lf 53328528777233) (lf 963856089278496796) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 827437) (lf 8781280757807751200776) (lf 827437) (lf 827437))) (node (node (lf 81000833945388945089052676) (lf 1116991671687872523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11208532105) (lf 109958276907052) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 8265105231896812109908) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153058410315284664) (lf 882806691161735176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 1035937872303685639) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 8043699249423435006004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734814781461) (lf 134699302060040) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326235) (lf 7010555458514021908492) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 136348770959466) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 981884781439172662) (lf 12953526453) (lf 12953526453)) (node (lf 23623114784) (lf 1130496975964553252) (lf 23623114784) (lf 23623114784)) (node (lf 3375445) (lf 882787997316579350) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 3892674571) (lf 101166881767472) (lf 4630585349)) (node (lf 106113677893777) (lf 900818886352863276) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 981890278997311552) (lf 117111747289221) (lf 117111747289221)) (node (lf 17181819056) (lf 828744803935240200) (lf 17181819056) (lf 17181819056))) (node (node (lf 385055) (lf 1035927979182309430) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 981902372551442476) (lf 58827026571307) (lf 58827026571307)) (node (lf 5167947789) (lf 8412697199984778100822) (lf 5167947789) (lf 5167947789)) (node (lf 2105537) (lf 909801898499457032) (lf 2105537) (lf 2105537))) (node (node (lf 14295474325) (lf 116557561544788) (lf 14295474325) (lf 14295474325)) (node (lf 12148170899) (lf 8265123228703135580212) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 1130534357749841932) (lf 14430036119) (lf 14430036119)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1116998268757737530) (lf 12953559221) (lf 12953559221)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3309929) (lf 7453340374375221149722) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 125353386082348) (lf 130854232637544) (lf 1105927)) (node (lf 12013887651) (lf 981884780365135916) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 6125039683181291503624) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 125353654517818) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 125351439925292) (lf 3288703019) (lf 3288703019)) (node (lf 1695947) (lf 9150593986731289870426) (lf 1695947) (lf 1695947)) (node (lf 3383707) (lf 5682272791614206427148) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 1008926172358901850) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 981884780365168694) (lf 1499191) (lf 1499191)) (node (lf 16711950537) (lf 1130500273559961622) (lf 16711950537) (lf 16711950537)) (node (lf 3359031) (lf 828753600833699860) (lf 3359031) (lf 3359031))) (node (node (lf 121506840682645) (lf 900805692213379100) (lf 121506840682645) (lf 121506840682645)) (node (lf 864796144030826654) (lf 1035944469373550650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 138001998348358) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408249) (lf 7305793446681575456800) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 136348770959367) (lf 891813892429758502) (lf 286727)) (node (lf 253975) (lf 7896125283639350624284) (lf 253975) (lf 253975)) (node (lf 4765294659) (lf 7527172407557188288576) (lf 4765294659) (lf 4765294659)) (node (lf 1621353597059760200) (lf 5534653800828964536328) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 221195) (lf 963869282075574283) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 981890277923356716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512069) (lf 9150548943038434689100) (lf 13490512069) (lf 13490512069)) (node (lf 16712130791) (lf 747672311913824264) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 7822284277342989189172) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103473177297993736) (lf 6107619411) (lf 6107619411)) (node (lf 3227925) (lf 7010501415318493364236) (lf 3227925) (lf 3227925))) (node (node (lf 12416458901) (lf 1117015862219309152) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 9150485880549023481910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1130493677161185312) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 5903651740395191353366) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 1026906486007955484) (lf 855785095679164458) (lf 1597575)) (node (lf 10625756950164884652048) (lf 8486484144393913319452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 8265096213702441074752) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 6124985639985762959368) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 864791188308672523) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 981896874993221676) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 8265123246295321624660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 7231979435594699227144) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 1117002667811340360) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450159) (lf 9150503893848021368884) (lf 1450159) (lf 1450159)) (node (lf 186922681532436) (lf 1130485979237498892) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 864776894657429532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1026920777712959542) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 1130511269615927332) (lf 1843361) (lf 1843361)) (node (lf 3490133) (lf 828750302701420570) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 109960491499564) (lf 882809992917844030) (lf 2483200005)) (node (lf 8265006124671624773776) (lf 981883680853491756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7822338331541218279556) (lf 1008911876761583680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811091) (lf 7453160220494521352200) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 105557411708939) (lf 1187979) (lf 1187979)) (node (lf 58827831861283) (lf 117654858416172) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 8412724221582542372950) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 981902372551442443) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 1130493676355878932) (lf 16711868629) (lf 16711868629)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 810733701947621404) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1008916274136809530) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1130511270018580522) (lf 7047258149) (lf 7047258149)) (node (lf 3244399) (lf 828753601639006240) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 126453166161964) (lf 8781541996272953114686) (lf 581639)) (node (lf 55528894275619) (lf 100062672109612) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 8412697192288196706376) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224480056518695862450) (lf 7231844327605877866504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 9329000506) (lf 1140957193) (lf 1140957193)) (node (lf 3288703013) (lf 136347495776300) (lf 3288703013) (lf 3288703013)) (node (lf 16040714443) (lf 1035947768177016922) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 1035947770123173978) (lf 14429905047) (lf 14429905047)) (node (lf 11437512784544503578646) (lf 100062672142390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867253227720) (lf 1130512368188047382) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3359035) (lf 765693307493105684) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 1035913683047759900) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028272) (lf 1008923970718318650) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 1130511271360757822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 7010510435711887654948) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 7231979452087373643814) (lf 286739)) (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 8265042170506912530496) (lf 13356277955) (lf 13356277955)) (node (lf 7181459499) (lf 6272523563778688778248) (lf 7181459499) (lf 7181459499))) (node (node (lf 1269899) (lf 981883684142137396) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 1116998268757737516) (lf 12282355879) (lf 12282355879)) (node (lf 1646789) (lf 8486511192379956658252) (lf 1646789) (lf 1646789)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1116998269764829248) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 7305658327697637818380) (lf 3277079) (lf 3277079))) (node (node (lf 12416458889) (lf 125353654567012) (lf 12416458889) (lf 12416458889)) (node (lf 12416639157) (lf 8265096208204882935862) (lf 12416639157) (lf 12416639157)) (node (lf 794715) (lf 138001058627616) (lf 794715) (lf 794715)) (node (lf 3457353) (lf 720658410730946582) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 85769020735499) (lf 7305766430581369323562) (lf 1335443)) (node (lf 106113677910173) (lf 8486511165991677591580) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 9150539929242110165056) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449927759) (lf 7453151213295266594824) (lf 7449927759) (lf 7449927759))) (node (node (lf 918820095555379338) (lf 954863185621057590) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 828759099600830600) (lf 112157300195372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927853687049044106) (lf 1008922871877861460) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007229) (lf 8781505937789120135176) (lf 2007229) (lf 2007229))) (node (node (lf 10182981046450943836164) (lf 1026932871938015243) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 954862084163272756) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130494775330652172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178789) (lf 7453340366678639755276) (lf 3178789) (lf 3178789))) (node (node (lf 120407194837147) (lf 963856087935975452) (lf 120407194837147) (lf 120407194837147)) (node (lf 2039993) (lf 900825483422728250) (lf 2039993) (lf 2039993)) (node (lf 7181475939) (lf 1130496976098770982) (lf 7181475939) (lf 7181475939)) (node (lf 3539291) (lf 7453205266386399789082) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 116557561364524) (lf 1071961177267748926) (lf 11074084997)) (node (lf 2886000675) (lf 98963160465452) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1116998268758081600) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056437) (lf 6125012661583527231496) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 116557292929082) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 1035947767908483116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 8486529212276024311894) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260675) (lf 6493920523659648335884) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1008923973604081750) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 8486529193584326639668) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843415) (lf 1130507970007253012) (lf 1843415) (lf 1843415)) (node (lf 3244337) (lf 7305604288900155785236) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397517) (lf 7527091322972686172188) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 1117002666804314170) (lf 4362592311) (lf 4362592311)) (node (lf 134155788370116) (lf 1130534359763107882) (lf 134155788370116) (lf 134155788370116)) (node (lf 3482023) (lf 765699904562872352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 9329000492) (lf 8781541999571487998020) (lf 1630343)) (node (lf 15369281699) (lf 112155286781996) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 8486511190180933402696) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007221) (lf 8781370829800298774536) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 900825487650652224) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8412535051706494795828) (lf 3288719399) (lf 3288719399)) (node (lf 1843407) (lf 1117015860944126048) (lf 1843407) (lf 1843407)) (node (lf 3195149) (lf 7231817308207136849932) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551422750854) (lf 1117012563415990362) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 7822284278442500816950) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 1130491477735243802) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 855785094202769428) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939724) (lf 7822284264148849655836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 1117010363385823290) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 1130534361105285182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3416479) (lf 765702103586127908) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 900805696441352220) (lf 7453376409769309945894) (lf 1106053)) (node (lf 855771900802187414) (lf 8043744272225569259548) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 9150485886046581620800) (lf 13624729795) (lf 13624729795)) (node (lf 876645) (lf 7231754255613330292744) (lf 876645) (lf 876645))) (node (node (lf 24740957921293) (lf 98963160465415) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 981894675969933356) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 9150611993433217990732) (lf 58829174317131) (lf 58829174317131)) (node (lf 206716307161192) (lf 7231916385199915925512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 963880280480464968) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 8265042163909842763828) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1103489669972656136) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 7305676342096147333132) (lf 3195163) (lf 3195163))) (node (node (lf 828750302433935496) (lf 126450951569419) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 8412679167994082541622) (lf 136902151184567) (lf 136902151184567)) (node (lf 6107619407) (lf 1130514567882424352) (lf 6107619407) (lf 6107619407)) (node (lf 3244363) (lf 855785094336987158) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 98959536521227) (lf 8781541985277836836906) (lf 1089541)) (node (lf 123708011454623) (lf 1116978477548781596) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 8486466149786613104704) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407076245678) (lf 6051207670890045292552) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 1008906378532012043) (lf 647185) (lf 647185)) (node (lf 101166882275464) (lf 1026937269984591916) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 1035944469642133588) (lf 1679437) (lf 1679437)) (node (lf 210014640652350) (lf 8781532959386884407304) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670547) (lf 963886874261880843) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 8412679166894570913844) (lf 3959840803) (lf 3959840803)) (node (lf 7986667591) (lf 1130507969470382092) (lf 7986667591) (lf 7986667591)) (node (lf 3227943) (lf 7453376395475658784780) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 85769020866588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 1008911876090232890) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3440993) (lf 891813891624452122) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 119856096297004) (lf 909835988728627270) (lf 13221601413)) (node (lf 11476967587) (lf 900819985864507436) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 8486457146985404858440) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023635) (lf 7010456377123196321800) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 119855827861562) (lf 1302663) (lf 1302663)) (node (lf 11476942986) (lf 1035951066443415596) (lf 11476942986) (lf 11476942986)) (node (lf 7449731147) (lf 1117010363385987158) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7305577262904345001996) (lf 3350935) (lf 3350935))) (node (node (lf 10256777031044682629126) (lf 117654858416139) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759956) (lf 900819985864540214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843413) (lf 1130491477466808342) (lf 1843413) (lf 1843413)) (node (lf 3391797) (lf 7010483405318030360596) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186381) (lf 8486322014807327686684) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144030826654) (lf 112157300195386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 891813892027105312) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9740205138888510980100) (lf 819754097556504628) (lf 1071967769371410506) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 123151745237036) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 1035937872572366920) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 738665112659066888) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 918833285130829876) (lf 4228243499) (lf 4228243499)) (node (lf 1843401) (lf 1130480481410842632) (lf 1843401) (lf 1843401)) (node (lf 3162383) (lf 6493974566855176880140) (lf 3162383) (lf 3162383))) (node (node (lf 1237141) (lf 1026943867054456843) (lf 1237141) (lf 1237141)) (node (lf 135802102669479) (lf 8412580088802280210486) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 1130500273828397082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408193) (lf 7305766418486741418004) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 119853881704506) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 1130534361507938372) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441023) (lf 101166076461092) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 117656804573195) (lf 828759099599880230) (lf 155653)) (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 1117015860944044090) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498697) (lf 1130534361910591562) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646729) (lf 918833289358835764) (lf 1646729) (lf 1646729)) (node (lf 10846928735012479320070) (lf 918839882200645676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532526851584983048) (lf 8265105227498765598796) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798679) (lf 7231871349203642138632) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319057) (lf 1008911878707740736) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 98963160514612) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1103469878763061256) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 7453205258689818394636) (lf 3326223) (lf 3326223))) (node (node (lf 1237129) (lf 123154631311456) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651925158) (lf 8265042165009354391606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1130514567479771162) (lf 14832853149) (lf 14832853149)) (node (lf 3195205) (lf 8781541973183208931348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138823) (lf 981870486713761799) (lf 828759099868315690) (lf 1138823)) (node (lf 53330676293661) (lf 9150548916650155622428) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181763) (lf 918839884214009920) (lf 42336097181763) (lf 42336097181763)) (node (lf 630829) (lf 5534689829625983565832) (lf 630829) (lf 630829))) (node (node (lf 81000834017446539126980612) (lf 1116991672963498036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 1117002666804314156) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 8412679184486756958292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056411) (lf 891813890416492552) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8265060178308352278580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 1130534357481406472) (lf 186922681647172) (lf 186922681647172)) (node (lf 3375389) (lf 792710507210866700) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 810733698323677212) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 8412724203990356328502) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 1130500274499485732) (lf 1843421) (lf 1843421)) (node (lf 3391829) (lf 891795196571336726) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 9328607276) (lf 1071957878195994672) (lf 1409392645)) (node (lf 123705863938193) (lf 918833285130780716) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 9150566950839874437184) (lf 125907840311429) (lf 125907840311429)) (node (lf 974947) (lf 7010438362724686807048) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 100064887128118) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 1008923970718318636) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 8486484176279750525014) (lf 13758980293) (lf 13758980293)) (node (lf 17248821441) (lf 1071931485487693832) (lf 17248821441) (lf 17248821441))) (node (node (lf 12147925125) (lf 1117009264881107028) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 8412697181293080428596) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 1130485979774369812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 7305586274501646270484) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8043591149838238384156) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 918844280247222330) (lf 12953559197) (lf 12953559197)) (node (lf 1035953273856082082) (lf 1130500274902138922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 8781505947684724785178) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 125353654517804) (lf 7305793463174249873470) (lf 73735)) (node (lf 15235113123) (lf 1008906378532012076) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 8486466154184659615816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859795) (lf 6493974564656153624584) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 126453166161978) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1117018059967332396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 8486529214475047567450) (lf 1695943) (lf 1695943)) (node (lf 3178761) (lf 828744804203675660) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 1008926169741606923) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 1008906378532044854) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843401) (lf 138001058545686) (lf 1843401) (lf 1843401)) (node (lf 3408183) (lf 7305658332095684329492) (lf 3408183) (lf 3408183))) (node (node (lf 103914654638221) (lf 918820090991296540) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015575691422) (lf 116555346772026) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798918) (lf 138002266783818) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424633) (lf 882793494874718240) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 85764859985931) (lf 909828290939273254) (lf 155659)) (node (lf 516127) (lf 8043699236229295472668) (lf 516127) (lf 516127)) (node (lf 5033730115) (lf 7822320312737077985344) (lf 5033730115) (lf 5033730115)) (node (lf 7449960523) (lf 5682227753418909384712) (lf 7449960523) (lf 7449960523))) (node (node (lf 352267) (lf 963869285632622644) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 1026926274868150316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646791) (lf 8265123241897275113548) (lf 1646791) (lf 1646791)) (node (lf 16712130775) (lf 8781397851398063046664) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1035933476740448320) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 1130494775062216712) (lf 5839151171) (lf 5839151171)) (node (lf 3162391) (lf 738667311682322444) (lf 3162391) (lf 3162391))) (node (node (lf 1319061) (lf 1035953267681312868) (lf 1319061) (lf 1319061)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130494776672829472) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 7010456384819777716246) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 1026906486276390940) (lf 909828291207708714) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 981870487788011548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 8412670166292385923136) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076833839) (lf 828743704423596040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 702640716170477700) (lf 864791193341919286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879620745) (lf 1008918473160097836) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 8412697198885266473044) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105589) (lf 7305766411889671651336) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581233) (lf 7896161325630509187124) (lf 1581233) (lf 1581233)) (node (lf 14295916741) (lf 1130488178260787212) (lf 14295916741) (lf 14295916741)) (node (lf 3211553) (lf 101164465848332) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 900805692213264412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581241) (lf 1035927976967716918) (lf 1581241) (lf 1581241)) (node (lf 17248821409) (lf 1130512369127571492) (lf 17248821409) (lf 17248821409)) (node (lf 3539285) (lf 7010483408616565243930) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 112159246352428) (lf 891817192172601406) (lf 4630683653)) (node (lf 1335331) (lf 1008905279020367916) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 9150593972437638709312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811059) (lf 675614717875765256) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 105562444922938) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 1117010363385823276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738501) (lf 8486511197877514797142) (lf 14832738501) (lf 14832738501)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 117110136348821) (lf 981902375839809622) (lf 117110136348821) (lf 117110136348821)) (node (lf 169328347856932) (lf 8486511179185817124916) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761493) (lf 1130494775867523092) (lf 1761493) (lf 1761493)) (node (lf 3326251) (lf 828747003763834900) (lf 3326251) (lf 3326251))) (node (node (lf 1279039888305635340) (lf 819740897981153308) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 1026930672914726970) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1130512369530224682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3285391) (lf 7305658338692754096160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 7113900039) (lf 909831585313407038) (lf 1122439)) (node (lf 55528894341157) (lf 1116992771199516716) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 981894677043822664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2040053) (lf 7305631303900850290696) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 136348502523962) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 819754092120686644) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 1117012562409242714) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 1035947770391609434) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 1116992771199549494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 828759098391920660) (lf 3391803) (lf 3391803))) (node (node (lf 6936696433977169445004) (lf 85769020981276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926223028256) (lf 1026938369496236090) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 1130512370872401982) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 7305658340891777351716) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 85771235573788) (lf 7305766428382346068006) (lf 548883)) (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8412616123096857378880) (lf 13624713411) (lf 13624713411)) (node (lf 7181262891) (lf 6493884492663606050824) (lf 7181262891) (lf 7181262891))) (node (node (lf 1400971) (lf 1008905281637974068) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 918844280247222316) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 1008918473831350348) (lf 13490495625) (lf 13490495625)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 1116998270033264704) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 8486367063997741006900) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 134702523547656) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 7453232280287582666764) (lf 3293463) (lf 3293463))) (node (node (lf 1319049) (lf 1117018060974129252) (lf 1319049) (lf 1319049)) (node (lf 136901614297269) (lf 8486457137089800208438) (lf 136901614297269) (lf 136901614297269)) (node (lf 794711) (lf 1130507970812559392) (lf 794711) (lf 794711)) (node (lf 3490121) (lf 828753600967917590) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 85771235967004) (lf 7453340383171314171946) (lf 1597587)) (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 8043744292016778559552) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503516619794991923246) (lf 666607518621007880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918820095354028164) (lf 963870384875814966) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101166882275492) (lf 1117004865827602476) (lf 101166882275492) (lf 101166882275492)) (node (lf 981897982156300426) (lf 9150593983432754987092) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1810621) (lf 7305793433487435923464) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 112159515033676) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 855760901994168332) (lf 3227941) (lf 3227941))) (node (node (lf 120407060603027) (lf 981870486713892892) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 954868679756480570) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806307) (lf 1130500274633703462) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 117653515894795) (lf 891820490707484740) (lf 13221568645)) (node (lf 3422871587) (lf 1116991671687872556) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 6272586614173472079880) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 116557561364538) (lf 1302667) (lf 1302667)) (node (lf 95668988559498) (lf 119853881704492) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 1026938369899003990) (lf 1695823) (lf 1695823)) (node (lf 3285391) (lf 828743704692031500) (lf 3285391) (lf 3285391))) (node (node (lf 47832446984211) (lf 1026938372113596502) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995733) (lf 1026919678201331764) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761481) (lf 1130514567077117972) (lf 1761481) (lf 1761481)) (node (lf 3260721) (lf 7453178241490100633620) (lf 3260721) (lf 3260721))) (node (node (lf 103914654638235) (lf 7822239228152575868956) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341815) (lf 981896874993221690) (lf 4228341815) (lf 4228341815)) (node (lf 134155788370084) (lf 138001058758704) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359091) (lf 7305703374689027883040) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 136348502523948) (lf 909835983359918150) (lf 1122313)) (node (lf 125906229436579) (lf 116553870164012) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8486529204579442917448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023543) (lf 7010501413119470108680) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 900825487919087680) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 819754095341912116) (lf 4228259887) (lf 4228259887)) (node (lf 1679561) (lf 1035953265735155812) (lf 1679561) (lf 1679561)) (node (lf 3244301) (lf 7305604284502109274124) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 1117012562409111563) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241098) (lf 1130493676758532122) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522875) (lf 891813891221798932) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 7896071240443822080028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 1008926169741606970) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 1130512371275055172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359103) (lf 828759099465662500) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 918820094950866972) (lf 891803992664358950) (lf 1138821)) (node (lf 1318945) (lf 8265105201110486532124) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 7822338327135587500096) (lf 14161600707) (lf 14161600707)) (node (lf 876621) (lf 7305541231908302716936) (lf 876621) (lf 876621))) (node (node (lf 42333143932933) (lf 98965107064884) (lf 42333143932933) (lf 42333143932933)) (node (lf 8486322024707295297670) (lf 1008916274136809516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1035940071595622476) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161192) (lf 7453277314084833198088) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 8412616116499787612212) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 126453166194790) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 9150548930943806783542) (lf 1515703) (lf 1515703)) (node (lf 745559) (lf 137999447556128) (lf 745559) (lf 745559)) (node (lf 3260747) (lf 101165136936982) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 98965375057964) (lf 909820590197129258) (lf 872488965)) (node (lf 10805813393) (lf 819754091852234796) (lf 10805813393) (lf 10805813393)) (node (lf 125908377215173) (lf 963875880487796800) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105583) (lf 6124994647185017716744) (lf 2105583) (lf 2105583))) (node (node (lf 253963) (lf 1026920777309929483) (lf 253963) (lf 253963)) (node (lf 101166882259080) (lf 1035944469373550636) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167996997) (lf 9150621005030519259220) (lf 5167996997) (lf 5167996997)) (node (lf 2105593) (lf 7453376393276635529224) (lf 2105593) (lf 2105593))) (node (node (lf 117110136283283) (lf 981901276059746388) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 8486466143189543338036) (lf 3959840787) (lf 3959840787)) (node (lf 5839052823) (lf 1130512367516958732) (lf 5839052823) (lf 5839052823)) (node (lf 3260711) (lf 891789699013197836) (lf 3260711) (lf 3260711))) (node (node (lf 981871590655615114) (lf 1116978477548273692) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629402) (lf 1026926274868150330) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 909828290133966874) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 123154362794028) (lf 108864000032838) (lf 11074183301)) (node (lf 12013838499) (lf 918834384642424876) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 954873079279550536) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023603) (lf 7231817306008113594376) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 119856096297018) (lf 1433735) (lf 1433735)) (node (lf 95668988559498) (lf 123152416636972) (lf 95668988559498) (lf 95668988559498)) (node (lf 647239) (lf 8412724223781565628506) (lf 647239) (lf 647239)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002839869819446395028) (lf 918834384642457654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 1130493676490096662) (lf 16711852233) (lf 16711852233)) (node (lf 3424565) (lf 7231844334202947633172) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230797) (lf 819740901202378780) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935550638) (lf 981901273039798330) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616135) (lf 138000521297968) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539315) (lf 101165808025632) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1188989884648439812) (lf 98959939239947) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125906229436549) (lf 125351036928044) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 9150620998433449492552) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 963875879145439243) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 963869282075623476) (lf 7449468971) (lf 7449468971)) (node (lf 1646737) (lf 1130484879457419272) (lf 1646737) (lf 1646737)) (node (lf 3211535) (lf 828750301761896460) (lf 3211535) (lf 3211535))) (node (node (lf 10805764233) (lf 1026943869671735392) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 8486367065097252634678) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 138001058578458) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440961) (lf 7305793440084505690132) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 864776897476165660) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 1117012562409111610) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108012517094375590) (lf 1130514570432561222) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506559) (lf 7305766427282834440228) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 855785095410728998) (lf 286725)) (node (lf 253979) (lf 900805694495195164) (lf 253979) (lf 253979)) (node (lf 9445602263833815416992) (lf 125351439925306) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755017) (lf 138004682096744) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 954862086109429812) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 954868679756480556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477237857281671176) (lf 8412679180088710447180) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 1008911876090232843) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 7379562419573154644020) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130491476527284232) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 720652913172807692) (lf 3178773) (lf 3178773))) (node (node (lf 1515671) (lf 1117015861950873696) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925142) (lf 8412616117599299239990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 137999044902938) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 909808495569223700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 981870490002604060) (lf 7010555475006696325162) (lf 1204359)) (node (lf 53330676293649) (lf 8265123215508996046876) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1639368545190641708) (lf 5682263782215928414216) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 81000834017453136398098442) (lf 100059450884107) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637129) (lf 954875276826345516) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 963886875604074580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105595) (lf 909828288926007304) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 109960223342664) (lf 1220629) (lf 1220629)) (node (lf 1369129474381430800) (lf 8412634130898297126964) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 1103463281961631756) (lf 186922681647124) (lf 186922681647124)) (node (lf 3440925) (lf 855785093665898508) (lf 3440925) (lf 3440925))) (node (node (lf 50031738707987) (lf 819740897712635932) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 8486511180285328752694) (lf 1515701) (lf 1515701)) (node (lf 15101304993) (lf 138001058660388) (lf 15101304993) (lf 15101304993)) (node (lf 3424597) (lf 6125039693076896153626) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 105562444922924) (lf 855780693203468336) (lf 2483134469)) (node (lf 123708011454621) (lf 954862082686615596) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 7231799291609604079624) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 1116992772206690358) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 1026938369496236076) (lf 32438747488291) (lf 32438747488291)) (node (lf 14832738507) (lf 981902373625217110) (lf 14832738507) (lf 14832738507)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 14295408773) (lf 1117009263874179083) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 981883681927544884) (lf 12282388627) (lf 12282388627)) (node (lf 15101255893) (lf 1130488178797658132) (lf 15101255893) (lf 15101255893)) (node (lf 3244331) (lf 675621314945531924) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236557) (lf 8264952078723155656732) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 954873077803057210) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 7305649331493499338784) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 126452897726508) (lf 882809987549134910) (lf 188423)) (node (lf 8338730055520019054755) (lf 1026920777309929516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 963880278534307912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859763) (lf 828750301493461000) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 7114014727) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 126450951569452) (lf 3020251173) (lf 3020251173)) (node (lf 1958095) (lf 1026940568922259546) (lf 1958095) (lf 1958095)) (node (lf 3211529) (lf 675616916899020812) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 1008926172627337306) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1026920777309962294) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040033) (lf 1130507970141470742) (lf 2040033) (lf 2040033)) (node (lf 3424567) (lf 747678908983590932) (lf 3424567) (lf 3424567))) (node (node (lf 121506840682637) (lf 981870486714007580) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 1117009263874179130) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 16845832296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3449251) (lf 891800694129475616) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 85771235459100) (lf 101166210678822) (lf 286731)) (node (lf 10805829787) (lf 8265060165114212745244) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7896107289032050409536) (lf 5033746499) (lf 5033746499)) (node (lf 7449960491) (lf 5903588682303826657288) (lf 7449960491) (lf 7449960491))) (node (node (lf 614411) (lf 981883683873701940) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 1035933474257109036) (lf 12282290339) (lf 12282290339)) (node (lf 13490512009) (lf 8412697194487219961932) (lf 13490512009) (lf 13490512009)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 105560230330375) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 8043645206227906461748) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 1130496974085505032) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 828753600296828940) (lf 3211543) (lf 3211543))) (node (node (lf 1220745) (lf 1035953267949748324) (lf 1220745) (lf 1220745)) (node (lf 106115288719541) (lf 8412634131997808754742) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 1130496975696117792) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 828750302432985110) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 1035913685262712860) (lf 101166479114282) (lf 1335435)) (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 8486457142587358347328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960527) (lf 7231790284410349322248) (lf 7449960527) (lf 7449960527))) (node (node (lf 7526974222789667537028) (lf 900819990092513334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 1026932871938015276) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 981901274113589332) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105565) (lf 7453340364479616499720) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122309) (lf 954875280248963148) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450129) (lf 8043735278220454035508) (lf 1450129) (lf 1450129)) (node (lf 14832804037) (lf 1130491476795719692) (lf 14832804037) (lf 14832804037)) (node (lf 3244321) (lf 1071957875780075532) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 918820090991181852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 9150620988537844842550) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 7231844337501482516506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 112159514787884) (lf 909831590682116158) (lf 9463472261)) (node (lf 2617548835) (lf 1026919677798285356) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1026926275271098432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 679987) (lf 8781325793804024987656) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 109960223064122) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 1008926169741606956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 1008923971389489238) (lf 13758931085) (lf 13758931085)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 1008923973335646294) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 1008905279691817012) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101255881) (lf 1130496974890811412) (lf 15101255881) (lf 15101255881)) (node (lf 3178801) (lf 7010456383720266088468) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 7084369465202851627036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592315) (lf 1035937872303685690) (lf 4362592315) (lf 4362592315)) (node (lf 6778560549) (lf 1130514568553513002) (lf 6778560549) (lf 6778560549)) (node (lf 3309935) (lf 747685506053357600) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 9060565036) (lf 1071961172301643838) (lf 1237127)) (node (lf 10773348923200854310916) (lf 105557411708972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 7453205256490795139080) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 136347495383051) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 7084369478396991160372) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 8486529217773582450784) (lf 1695949) (lf 1695949)) (node (lf 3326217) (lf 828747003226963980) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145171) (lf 119855827992666) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 7379562420672666271798) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107521051) (lf 137998776467478) (lf 6107521051) (lf 6107521051)) (node (lf 3440955) (lf 7305703368091958116372) (lf 3440955) (lf 3440955))) (node (node (lf 8117288054694580748428) (lf 7379562406379015110684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 1035945568885194810) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 1130514569895690302) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 828755800930730020) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 855775195645329446) (lf 548899)) (node (lf 12819095707) (lf 954848890023739420) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8486403099391829803072) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 828739306377019400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1026919677798285319) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 954873077803057196) (lf 15503646887) (lf 15503646887)) (node (lf 1646729) (lf 8486529206778466173004) (lf 1646729) (lf 1646729)) (node (lf 1117028512710705334) (lf 828759097586614280) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 918844284206678088) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 864790091615698996) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 138001058430984) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 828755799320117260) (lf 3326231) (lf 3326231))) (node (node (lf 1515681) (lf 1117018059967332363) (lf 1515681) (lf 1515681)) (node (lf 12953526455) (lf 954863183674900534) (lf 12953526455) (lf 12953526455)) (node (lf 794703) (lf 1130511269347491872) (lf 794703) (lf 794703)) (node (lf 3162443) (lf 7305658333195195957270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 855777394668585002) (lf 1597603)) (node (lf 12953329823) (lf 8486529180390187106332) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311491) (lf 8265105220901695832128) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911055) (lf 5682272789415183171592) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 981884783653765174) (lf 253969) (lf 253969)) (node (lf 96768164659336) (lf 981901273039798316) (lf 96768164659336) (lf 96768164659336)) (node (lf 981896882577490058) (lf 8486529211176512684116) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153058959936684220) (lf 7453367386077380771848) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12147925139) (lf 1117004867103031372) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 5839151175) (lf 1130500272888872972) (lf 5839151175) (lf 5839151175)) (node (lf 3162407) (lf 8781505939988143390732) (lf 3162407) (lf 3162407))) (node (node (lf 120407194820755) (lf 1026906483658686492) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 963875879145439290) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323)) (node (lf 3342687) (lf 7010510430214329516058) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 117657073008684) (lf 107764488405060) (lf 10000375941)) (node (lf 6644097059) (lf 100059450884140) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 918844282260521032) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056439) (lf 6493947543058389352456) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 117656804573242) (lf 1433739) (lf 1433739)) (node (lf 95668988559498) (lf 1117012562409111596) (lf 95668988559498) (lf 95668988559498)) (node (lf 5302214727) (lf 1035945569153761366) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 7010429357724455305228) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 1035945568885194763) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 1116991671688314932) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040023) (lf 1130534358286712852) (lf 2040023) (lf 2040023)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 8043600157037493141532) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 1008918473160097850) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099004218327990436) (lf 1130507971886301232) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391859) (lf 792721502327144480) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1188959098322862084) (lf 136347495268363) (lf 8781560015069509140550) (lf 1188959098322862084)) (node (lf 12148056197) (lf 117653516009516) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 991351) (lf 7231862342004387381256) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 918839882200645643) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 864790088797077556) (lf 7449485359) (lf 7449485359)) (node (lf 1843405) (lf 1117018059967381604) (lf 1843405) (lf 1843405)) (node (lf 3260685) (lf 7453178237092054122508) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 1117012563684425818) (lf 10134659209) (lf 10134659209)) (node (lf 135802505339063) (lf 8043645207327418089526) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020867820241050) (lf 1130494776270176282) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 101165002719252) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 8043645193033766928412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 1026940568519524410) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846534) (lf 1130514570298343492) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 8781541983078813581350) (lf 1204357)) (node (lf 53330676293663) (lf 8412679153700431380508) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 7896125303430559924288) (lf 15235342531) (lf 15235342531)) (node (lf 876589) (lf 7453115184498247565320) (lf 876589) (lf 876589))) (node (node (lf 42334217805837) (lf 98965375500340) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637157) (lf 1026930672914726956) (lf 11879637157) (lf 11879637157)) (node (lf 58829174300739) (lf 1117004865827848268) (lf 58829174300739) (lf 58829174300739)) (node (lf 25233924214) (lf 792708308187611144) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 900818888634728500) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 765688909446594572) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 1117019160754192486) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 8265123229802647207990) (lf 16711622839) (lf 16711622839)) (node (lf 12913153246644708950046) (lf 1130534359092019232) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3293515) (lf 1071957876451164182) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 100059182366731) (lf 891813893100847152) (lf 1409359877)) (node (lf 12953329821) (lf 98959939239980) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 8265123235300205346880) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958065) (lf 6272568599774962565128) (lf 1958065) (lf 1958065))) (node (node (lf 647179) (lf 1026920779927552054) (lf 647179) (lf 647179)) (node (lf 1400875) (lf 116555346772012) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1117009263874359380) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018049) (lf 891787499989942280) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312389) (lf 1008922873824018516) (lf 10537312389) (lf 10537312389)) (node (lf 12282405043) (lf 963869283418030132) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 1130514566540247052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309863) (lf 8781541968785162420236) (lf 3309863) (lf 3309863))) (node (node (lf 981870491076804746) (lf 6715425576528734748700) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814563866) (lf 1035933474257109050) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 1071957876719599642) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 123151745122315) (lf 1071965575314260038) (lf 13221666949)) (node (lf 15235063971) (lf 954863182198259756) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 9150539933640156676168) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 7305604282303086018568) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 123154362794042) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 1117015860944044076) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8486511200076538052698) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 666609717644263436) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 1117010363385823243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857884217955877012) (lf 954863182198292534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 1130494776001740822) (lf 1745097) (lf 1745097)) (node (lf 3506485) (lf 7305631310497920057364) (lf 3506485) (lf 3506485))) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935550622) (lf 1008922871206674490) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616103) (lf 1130534360165761072) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885118226438) (lf 98965375107124) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1026919682161262724) (lf 7114014764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1117002666804592712) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 6494001586253917896712) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 963875882702389312) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 981883680853540916) (lf 4228243495) (lf 4228243495)) (node (lf 1843345) (lf 1103464381204840456) (lf 1843345) (lf 1843345)) (node (lf 3244303) (lf 7010483400919983849484) (lf 3244303) (lf 3244303))) (node (node (lf 12416458903) (lf 1035951068658057312) (lf 12416458903) (lf 12416458903)) (node (lf 105015642742935) (lf 864791191127326774) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 1130507970409906202) (lf 15101305051) (lf 15101305051)) (node (lf 3506497) (lf 882786897804951572) (lf 3506497) (lf 3506497))) (node (node (lf 4228128799) (lf 7527172387765978988572) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 1026943867054456890) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720617126) (lf 138001997692998) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539327) (lf 828755801064947750) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 126452897726475) (lf 882806693175001126) (lf 548869)) (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 136347495776314) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 963869285364187188) (lf 106507) (lf 106507)) (node (lf 10847144912192639614982) (lf 963875879145439276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 963882477557563468) (lf 13490512069) (lf 13490512069)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1026926277485690944) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7527136372163099492404) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 1130493675550572552) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 828752500785184780) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 1117015860944044043) (lf 10805747849) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 900819988146356278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 1130534358689366042) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 1071938082557460500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 1008892084880637963) (lf 792726999885283370) (lf 1335431)) (node (lf 10625612834976808796176) (lf 8412697168098940895260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 8043735284817523802176) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 5903624711100845686792) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 100064886734902) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 963882476215304236) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 9150548947436481200212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056413) (lf 101164197412872) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465171) (lf 109960491778120) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 918833287144243252) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 1130484879725854732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 891813890684928012) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 85765799641116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1008906379203444790) (lf 16711622837) (lf 16711622837)) (node (lf 2105569) (lf 1130507971080994852) (lf 2105569) (lf 2105569)) (node (lf 3473749) (lf 6272613645666841002010) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 109960223064108) (lf 7305793455477668479024) (lf 4630618117)) (node (lf 15101075617) (lf 963869282075574316) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167502018) (lf 8486511185782886891584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974899) (lf 7305586267904576503816) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 1035945568885194796) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980237) (lf 9150566962934502342742) (lf 13758980237) (lf 13758980237)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 14295670933) (lf 981902375571374166) (lf 14295670933) (lf 14295670933)) (node (lf 819754100241744018) (lf 9150566944242804670516) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430150857) (lf 1130491477332590612) (lf 14430150857) (lf 14430150857)) (node (lf 3260715) (lf 6125012668180596998164) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565801316508) (lf 963880277192015930) (lf 105565801316508) (lf 105565801316508)) (node (lf 7047258181) (lf 1130507971483648042) (lf 7047258181) (lf 7047258181)) (node (lf 3342701) (lf 738678306798600224) (lf 3342701) (lf 3342701)))) (node (node (node (lf 319495) (lf 126450682658827) (lf 891817186803892286) (lf 319495)) (node (lf 1351717) (lf 1035927976698888236) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8265123239698251857992) (lf 127008023044291) (lf 127008023044291)) (node (lf 1728691) (lf 7010483398720960593928) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 7114014731) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 1117019159478976556) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 9150612001129799385178) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 8781325796003048243212) (lf 3227913) (lf 3227913))) (node (node (lf 14429708439) (lf 1026940570868416602) (lf 14429708439) (lf 14429708439)) (node (lf 11437512784544503578662) (lf 1035927976698921014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040009) (lf 1130511268676403222) (lf 2040009) (lf 2040009)) (node (lf 3522871) (lf 828755799856988180) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 1026906483658801180) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 981902372551442490) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 138004682702958) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473785) (lf 828753601907441700) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 810733704162213916) (lf 1071957877524906022) (lf 548875)) (node (lf 10805829783) (lf 918820093004709916) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 8043681241621995257920) (lf 6644359235) (lf 6644359235)) (node (lf 7181459531) (lf 6124949611188743929864) (lf 7181459531) (lf 7181459531))) (node (node (lf 1155211) (lf 981883680853491723) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 105560230330412) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 981896876067078220) (lf 13490512009) (lf 13490512009)) (node (lf 16577781975) (lf 7010528434717234380808) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 105562445267008) (lf 3422740499) (lf 3422740499)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 1103478674856214536) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7010510422517748121612) (lf 3227927) (lf 3227927))) (node (node (lf 1515669) (lf 125353386131556) (lf 1515669) (lf 1515669)) (node (lf 12416639157) (lf 918834386655871030) (lf 12416639157) (lf 12416639157)) (node (lf 6510305367) (lf 1130500274231050272) (lf 6510305367) (lf 6510305367)) (node (lf 3342663) (lf 7305631311597431685142) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 1035913685531148316) (lf 1071957877793341482) (lf 1597579)) (node (lf 10805829789) (lf 8412724189696705167388) (lf 10805829789) (lf 10805829789)) (node (lf 97926681079912863791333380) (lf 954868681233039424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960495) (lf 7305577260705321746440) (lf 7449960495) (lf 7449960495))) (node (node (lf 918813498284261508) (lf 900819990360948790) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416589961) (lf 1035940071326973996) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105533) (lf 855758702970912776) (lf 2105533) (lf 2105533))) (node (node (lf 10182836931262867980292) (lf 1026932874287022156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8265096207105371308084) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 1130493675819008012) (lf 14295802005) (lf 14295802005)) (node (lf 3277089) (lf 7305766414088694906892) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 954848888547016732) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 1116992771199942710) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1130534359360454692) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 7305631313796454940698) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 116553870049291) (lf 104465953521726) (lf 10000343173)) (node (lf 2885984291) (lf 1035926877187244076) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1035933474525855808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1666396739890462770) (lf 5903651732698609958920) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 109960491499578) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 1026940568519524396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832738445) (lf 9150593984532266614870) (lf 14832738445) (lf 14832738445)) (node (lf 3252619) (lf 6272559594774731063308) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 1008923970718318603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387137825643986964) (lf 9150593965840568942644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950551) (lf 1130500273425743892) (lf 16711950551) (lf 16711950551)) (node (lf 3211569) (lf 7231817312605183361044) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397525) (lf 7379517370382741323804) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 109958276907066) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 138000118644778) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342703) (lf 828755800662294560) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 7113900043) (lf 7453376426261984362564) (lf 1368199)) (node (lf 12148056227) (lf 109955995090988) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 8412724213885960978504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007253) (lf 720650714149552136) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 136348770959418) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 8264961099116549947444) (lf 3288719403) (lf 3288719403)) (node (lf 1695945) (lf 1026943867457142880) (lf 1695945) (lf 1695945)) (node (lf 3178765) (lf 7010456379322219577356) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 119856096428122) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 1130534358420930582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473723) (lf 792714905257377812) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615939732) (lf 7527136358968959959068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421881) (lf 117654858416186) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941351) (lf 138001460822078) (lf 135805726941351) (lf 135805726941351)) (node (lf 3219847) (lf 7010528450110397169700) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776899690758172) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 900825485704495168) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164155175485482) (lf 7010393326728413020168) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 1035926879670681652) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 963880277192015916) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 7010555456314998652936) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 7896107282434980642868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1130507969201946632) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 7010528436916257636364) (lf 3162395) (lf 3162395))) (node (node (lf 1515657) (lf 1117018061242564708) (lf 1515657) (lf 1515657)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 794655) (lf 1130512368859136032) (lf 794655) (lf 794655)) (node (lf 3195211) (lf 747680008495218710) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 891806191687614506) (lf 7158066364012550996100)) (node (lf 15100813471) (lf 1026906484061798428) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 8412679173491640680512) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 5903633718300100444168) (lf 16040911023) (lf 16040911023))) (node (node (lf 385041) (lf 1008906381149601846) (lf 385041) (lf 385041)) (node (lf 101166211170440) (lf 1008922871206674476) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982089117834) (lf 1026937270387376212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 909375) (lf 882780300735184904) (lf 909375) (lf 909375))) (node (node (lf 14295408787) (lf 963886877550231636) (lf 14295408787) (lf 14295408787)) (node (lf 3691405347) (lf 8265105214304626065460) (lf 3691405347) (lf 3691405347)) (node (lf 5839151127) (lf 138001058463756) (lf 5839151127) (lf 5839151127)) (node (lf 3211559) (lf 7305793435686459179020) (lf 3211559) (lf 3211559))) (node (node (lf 711654513434574986) (lf 1035913683047645212) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 32439015923739) (lf 981890277923356730) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 138001058676774) (lf 6913024067) (lf 6913024067)) (node (lf 3408225) (lf 855785094605422618) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 119852807585799) (lf 1071964475802632260) (lf 11074117765)) (node (lf 11208532131) (lf 864791188308672556) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 8412670170690432434248) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023651) (lf 828747002958528520) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 117653516009483) (lf 1695883) (lf 1695883)) (node (lf 11678343306) (lf 1026943867054456876) (lf 11678343306) (lf 11678343306)) (node (lf 647243) (lf 9150621006130030886998) (lf 647243) (lf 647243)) (node (lf 3318163) (lf 7231790286609372577804) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 1035945571368353878) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759972) (lf 864791188308705334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1130488178931875862) (lf 16711950549) (lf 16711950549)) (node (lf 3375413) (lf 828750302298767380) (lf 3375413) (lf 3375413))) (node (node (lf 103914386186389) (lf 8264961085922410414108) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691372703) (lf 1035940071326974010) (lf 106115691372703) (lf 106115691372703)) (node (lf 134155788124324) (lf 1130512369932877872) (lf 134155788124324) (lf 134155788124324)) (node (lf 3473779) (lf 855785095008075808) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959404) (lf 1071965570348154950) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 119852807700524) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 9150611991234194735176) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147495) (lf 7453223270889304653832) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 954868679756480523) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 900818886352912436) (lf 3154468903) (lf 3154468903)) (node (lf 1679505) (lf 1117019159479009382) (lf 1679505) (lf 1679505)) (node (lf 3293453) (lf 6272613637970259607564) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 1026943869403299936) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820175514) (lf 1130496975293464602) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375425) (lf 1071957876316946452) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1035947767908483130) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 138001863475268) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408255) (lf 792723701350400036) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 909818391173873702) (lf 1335429)) (node (lf 35736342732817) (lf 8486466129995403804700) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235375299) (lf 8043699256020504772672) (lf 15235375299) (lf 15235375299)) (node (lf 827469) (lf 630578721601978376) (lf 827469) (lf 827469))) (node (node (lf 80999653353768227677749252) (lf 1116991672695062580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508069) (lf 1035937872303685676) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 8043744303011894837332) (lf 58829979639883) (lf 58829979639883)) (node (lf 25233924200) (lf 855785093397463048) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013756563) (lf 1026930675263766600) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 9150485879449511854132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 136347495776267) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 8412697182392592056374) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 7305766419586253045782) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 100064886702124) (lf 909828291610361904) (lf 2483101701)) (node (lf 15100813469) (lf 864790088797028396) (lf 15100813469) (lf 15100813469)) (node (lf 125908377247941) (lf 8412697187890150195264) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105521) (lf 6493929528659879837704) (lf 2105521) (lf 2105521))) (node (node (lf 385031) (lf 1035927978913873974) (lf 385031) (lf 385031)) (node (lf 32438747504683) (lf 1117009263874179116) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996941) (lf 8265123247394833252438) (lf 5167996941) (lf 5167996941)) (node (lf 2105569) (lf 8781541966586139164680) (lf 2105569) (lf 2105569))) (node (node (lf 12147990677) (lf 1026937272333533268) (lf 12147990677) (lf 12147990677)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 137998105378828) (lf 14430134423) (lf 14430134423)) (node (lf 3326247) (lf 909804097522712588) (lf 3326247) (lf 3326247))) (node (node (lf 981871590588432522) (lf 7527082315773431414812) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 105560230330426) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 7305766421785276301338) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 123154631229484) (lf 111063023288394) (lf 13221798021)) (node (lf 11476983971) (lf 963870381587218476) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8043744296414825070664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056403) (lf 7453178234893030866952) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 125351036928011) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 1035953265466703916) (lf 26941055131661) (lf 26941055131661)) (node (lf 909391) (lf 1008926170412744794) (lf 909391) (lf 909391)) (node (lf 3547567) (lf 8781316788803793485836) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 1117010364661170262) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424645268) (lf 963870381587251254) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2040021) (lf 1130496975025029142) (lf 2040021) (lf 2040021)) (node (lf 3522869) (lf 7453205263087864905748) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638229) (lf 864776894657544220) (lf 103914654638229) (lf 103914654638229)) (node (lf 105565935485086) (lf 1026937269984591930) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273252903) (lf 138001461477438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375481) (lf 855771897110446112) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122437) (lf 864790088797028363) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 136347495383084) (lf 1368103) (lf 1368103)) (node (lf 1477237857281687620) (lf 954875278302806092) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 974935) (lf 828753600028393480) (lf 974935) (lf 974935))) (node (node (lf 1187977) (lf 981890277923356683) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 1008905279020417076) (lf 7449468967) (lf 7449468967)) (node (lf 1008919579920498832) (lf 1130485978969063432) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3260687) (lf 7231844329804901122060) (lf 3260687) (lf 3260687))) (node (node (lf 1319063) (lf 123154362876000) (lf 1319063) (lf 1319063)) (node (lf 135802505322647) (lf 9150449851752004452406) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 1130511268944838682) (lf 14832853205) (lf 14832853205)) (node (lf 3522881) (lf 7453376399873705295892) (lf 3522881) (lf 3522881))) (node (node (lf 270367) (lf 7822320292945868685340) (lf 270367) (lf 270367)) (node (lf 9445602264933595545760) (lf 1035951066443415610) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870067985174806694) (lf 1130534361642156102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 112159246352395) (lf 7305676356389798494246) (lf 112159246352395) (lf 112159246352395)))))))
set_option maxRecDepth 524288 in
private def p33902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c6a041dd8cc21954036806f070e43fa05dd0f51ba207741f98d9d017637741f883db06c20dcc1b88d6f1b82019412882f705520abc1418daf1a461cd401f80ef0da71b1c371807487e708441f983de817743d46e880bb05ba36bc16f8d4100ae023c17781dd0d46367488a82ad1a461b4c0e080ab019a43f40dd836106e60dc46c38d6f1b82043412891248da7018c079911505de022c3698217042a35bc6c39103224f0434063910d8df21bec37e86c70d961b3c39487190e1e08a40d4858f02b11b4e17783df07ca1b4a3a9c21521ed077605d90f51ba2033c06a82ed060e377416e82df1b5e350402b80ab038207741ed83e507e63674369c0f3222a089c39786d30ea60c920eec0cf01aa43d46e880bb060e377416e8daf05be350402b80ab0622370412882ed06c20dcc6b782ad1a46449c6ce81d103ba4432893c06705061cd436386e301e24454892800300e94496033815722430a0c88bc7110f961cea886cd87021a08040338d55055a348c01e80f12213055c03a90f98e1643ce3f686e28fe71cac33fc7ef0e0d02ee3f99109221a0f6c87986a30fe6442488683df06220f6c05d90f51ba2198432a83c91ade0e1c87c839d0cfe2b5435c908d2111442635188590176197c32a80cd042e08541088d6f1b0e04348848e032162445a886c3e521ea374435187f314ee2b4c16388570176022c89283071bba44346ce9103222203c40c98d22a23b0cac20251179bfe150c29d8ac08fe743d43f98dd0a1eb024c87a47f38116445c1f287f300da447405d910322420f8c1b0837306fa3704033825105ee0a0c39c86cf0dfa031c073912707ee36740758d41011e444c0728d8709c215b470151278d521a946ee840501e205ec6915121a2061a8c06a80e305da0c4418391131b8237746c38067222215b407691211c05448e26384b2a22f445c3f951218966131c6a050f9a242041c08690f88fe735bc032911d01761a8c881859b0fe602342b68d87012206fc87a81071ba244841f29123224b0f8c1ca8de6a247024435181bb01760bb41838ddd221a44446ce80ed03a23502890c06507b60f7c1b082ed062205746e0911f8e2609441418a998dae1cf23f9c59b15321fcc351865f0caa380c85885430c322b2288ec6a90d4e1a8c32f8655019a034c0708217042a08446c38d9d0b3615b48838e03216212cc2a189b1098e07c288dd0b10a85446639e80c70dae1c0288bd0f307b5444e3519112a1eb0c3416b40bba22a367405d8d87040235bc6f3837307e60f6a05dd1151b3a07dc05d80b50d4602440dd81cf038207446aa8d410086027c37886cb0e9e44546ce81f7018202d487a83df07ca0fdc18f8ddca22b07dc35181f903f6361c6b780912225442e1288282a1eb07dc06a911495332a641ed90fd2216035406f82ed06220c1c1868dc11bba3744033808b21ea44563518209040a35bc6c39113823a06fa87ac3e5221a3674881911101da03c46a08d2321ea08f40555111863e031c3a6910f8fda1be2886c0f3063e1d3436386f92206031a885ca9921fa1a8c32e865107c6034c07081f7042e08541088d6f1b0e04348848e03096e104c2e851099b0e3674883910301121aa435386a30ada26cc0d481f103de1c7402a80af0da612e43cd84a3081613346fc51078382070c0e28d551a82441602a80aaa2071a8c26d84d7220337fc8588e02a1ff036406d83e2a1fb033406783e2a1eb1974328805100a6175254cc6a30cba19442e985d121ea12442578a991542380c24d8a9309ea164454d50f58d4a43d469182ab0c8143d6702865d0caa11ec6ff909f21ea17da87dc65d0caa0a542fb50f99b0e43de35190f1812206fa847c675211d1fce1e490f115c61b8633a86b90fe61b843ef90d2a1eb0dc46f350f386e6379a878c5650d460f76567859115ad0f6e1ee80df07b543be18a863901c20f7a876c6a507aa0cac3b3c64109ca18e236fc6df0ecd432e8658768814f0f0c2c680a6a1d71494874c7a90d3a1b7636e87e8a1cf05a41c350e58f520ccc36e875d0699430e8618768a1c70d34870c7e10eb31fc43ac50df8fc21a7286cc67121b11b6e3f186db0ef60fa286ec1030491436e2818524a1b30cf41ac50d78cd61aec35050d58c9a0d32869c6750d39434637087768ec31fd43b050cf847605040f7475b8eb60fac36d877aa19b1fcc865c7f50ead4326198834ca18f160435a47a58fca1e92862c11f0cd1430e3fa87de8f5b1fd43d650c18fca1d6a85fc0310066170a053c241014e07c284bc65d0ca6425a85ec3c30d690b4e18682d2a1770c2c16a50b98cda174285bc68107a20d9a85ac5030a4542ce00e8033089142c604a84e7083212da857c67107420f041ab50ad86421cd43f6874ca15701c4236868f08d542a63c590a78f961c4212ec0d701ba00da12dc25b04ba19a2852c07109ce11aa2d5c0cb01b209222d2c5ab0b4a1ad2851c56d1a3d428633882770bad12be04a8413095d427e2718071090e1044236509d80d6138c246846c895f130c27084aea137138c246846aa13309ec1398036a12f0f0c2c686b4a12b0c3c16b509384be0b4a848c5f120f9423e34d86b9211b1f7c845c7f50fe5422633c869ca10f04840dc50858cf61a72841c5110a2600da840c69d0c8e0d2a83fc33507960ee283ec25f06160a6a83dc45d08fd) (ReplayFast.packedGroup 6 0xece15f83b307a60f349148d7b23d20a7c1548d011aea35e403180f1245b442c363c6c70e6948ae23e804100f148a66b98d7b244f194432e85d3244a2df45d4826b241d48961ca838f162a09ac62643b387a60eca911c32b0801488615e83f9227246f469a82e31b45487e1a592098ebe1e043f590848767444c1d983c90cc219541e6920904ce487c14f838b16fa483c1d68baf069619d490a521fa2261aa433086550d4a487a904d1130d52198432a86a52412487e1c28b7d243b0cac1fe52098cc248241c790af16f94826328865d24122bcc5be83ad175e19d490b921b84d6174c5d45219841a44e290bc34b242b1d7c3c087eb0d394826328865d072a174c3108c4c8e0f0eec1de833b066a0ccc15f81d18e0e07449048d011af647a615782ad1af20b746b941d19afa345c8f48d392226359407a919b03a2364c0fd81d51aa201940ab870b0e221fb43e587050e76484c88580491b720a846d351e985c60b7c6d382ab1ba91c1e8f48d7d242a364c10691391a7203a4383521581de1c1a889c21322251c1e908806300ea1b8c37287ed0fde1cd4383910b1b72484c69c82e305be369c14e8dd4a427024435181d51aa204bc0e081bb037a033400e80aa83ab024435181d4a4230244351803b007a34e46a881d5822e07540de51e980c6022c906920924220f7c07081f7042e08446ab8d7101de055c38587110fda1f2c37186ff018e136c26b91e91b0548466bd920f872a0e845795209a41a1aa435386a3012208548f681bb240e47241ef9209012e07d41fb8dd2a41b0c54905c3072289482619582150d521a948a28d35062a44e48e48404a40f085488986610caa0c648a2831523920f8c8b8c3df22e20e1a902c33507a60eea901c7070fde1b92900cd770c2a360a8ffd0a31a0147d68dc83190d521a948a2831523ea0f6c1f18211080947d68dc91f50632451418a86a90cc219543528387042e0f7c202817b057147f632e865523f717ec31c51f989ca03928fbc2ef05e236c28fac319228a0c5435486a521de101410883e322e30a54876514980ca372c8b88209229143be1ed829521dd47ce03291f505de47cc8ba51f580ca34346e78dcb08f601f28f9c4db09ae34748f48dfaa3ab136c26b91d4a3e3085c1b983e2a3df03d48cd51ed822e1d4a882c0cd01a644128e6c333239935160ab810d02123512318c0670dfe1cec0638631051547ae16680c7225e1d0a8eec7ed0e8146f68ee91bd1a6547a68e3803b00e9479e3518dcd2162372a8f2c6a30966471c25c803b0141478e3ee8738a3c3055c6af51df81e203b467c51dd85ce0b7c6d051db8e5a47663ee86e6a3af019c8dd51d59b7e42c46de51d380ca031c8b0815ca3a3031c8e7c6f90d8f1b1c3a68324a39b0d2c86583baa3971fd43b451c987be0e541f146cf8d9e1b9c03a47c98e721b3c3e48632a38f1a8c04a90b10966131c69d51c581e603c468251b9875646e28e1d0e10d3545ae8b586f0a3830b348dfc74322d745ac19051bd85ba34ba8ddc03d00e946e61cd83daa1c7438c34d51b781e645d28dac6610caa08441f9838707c546ce6df85e11bf546c63f786f0a35f0d8488551ad8d4635d46c185e1216236028d5c0fb2353015c05546cb811a46a403382050d96031c88886fd07ca1b3c1ed873906c20a228d4c0f301e236340bd8d0c8d97085c2b68205011a019c88986cb018e039c07880ed1a1a34cc8d3d19923351b2e04680670df61bf436586cf0e321e5c39c8289050a0d84008801521fa0f8c0d484a301aa070425c809d016234ca39bc08b00ce09448c582cd0e6e46963f78742a2bf457c39c51a380ce462a8d0c1f9038a467e06380a1233b1be43f686eea337023c02680aaa3331aa4353817b02ea07ba891c4e12245465e26c84dd1bf51b663c780c70db21c0a36bc7350e7a1b1c36b86e30f1a45528c1d1830511465636791938dfa031a8c8c0c70df21bf436386cf0dc61e248aad15500f1463e3ee8788a31b092c16d518b84a20a12891c08f0d46448a8c4c10d22b7456c39d51878d521a943308655070e10141ed5185881a14ec23251838e721b3c37e8205018d460601882daa2ff44e46c7517d841235828bdc6a309b213748bccdd92162375a8bbc615081a15b425451138122444a8bac0c70df21b1c3a683208013022c16f80ed001145ce3878156a2e3041c08687531aed45be6c090b11b0545b603a800302ad45ae3f7874ea2d302548b3c4e101c945968b080c6a2bb457406351638fba1c3a8b0c70f22bf1f7437e515d8dfe456e8538156a2b31b5c3aa5157840a08246ab5155800e1182004c2f50d460c7c888874d0012019403486c71abe35a43a090b1059a18546b551538112022c6bb51519b4a0b746e2514f8fda1c2a6a4c08f0382070c05580551a91449e0329126a29b019401f80ef229701d4063910fa21e1b8a8a4c53b02b9451e3e5871ca28b1a943204da99b52341c23c8daaa2871764232514187e244fe1b883daa27b0f941b083daa1e743cc39a513b8402055a89cc1d12229355603a803d1aa944de3f68734a26b1fbc38c513384b20b6a898c7ed0f0944be3f786fa87ef084418383f707bd02ee05d8de6a25b1c743e5879aa2571ca4114510d821a0194886512987be03941f284d3224b089c063910f0e5144563519107812206ea87fd107038a)) (q (ReplayFast.packedGroup 6 0x34c26a2c6a31a8a055c04881070379495e6e183b51ba9495604990baa4a748841f64d37838207149138d36a4a3024c16c524fa3b6089a926c06301d2027c03b924ba3b21bca924c10d02ad491e1da82caa48b0854921c30707bd490604582caa47f43dc08b81f4a47b024435486a70d46007402d8057037a06fc10681f4a4770f341f4523986060b6a91ad1130cc219540cc91ed070948ce3fb876b8fe21daa917c06301de07ec113815722c61cb23a3c7cb0e8d489e04780f9235148961fb8d78a4431e8c3bd50bb84be42ea90fc7b30da9443e063910f00ed486e00e804d03ea06f28e0c50521d51b7636e87a8a1a30fc41ed47e38cea1a6a3d7c7f10f5d1e8e3f287e28ed31c04063474f9afa444c6b247379ac617268898d7a864f1fc43d141d186660d320ddc6a303a21724193887121a2444c3b48dd51aca01943a78d9301e607ec0dd80df01c21cdc6e382db212600d46dc84b705e237b404684d722e91cde079808b05de47046f886390bb245d439b84db1b7217c46f551c189be487a0ddd1130ed235943a78d9303f601946ea88710d521a9c35181bf03760094019811703ea0ecc6e391c1243637c490f84d309b212dc6f6521f85de022c8db521b89ca03ec07251c19baa371c177808b01e621c435180e3096e37b490d83131b7209448e0521b9baa371c177808b01e637c426c91748e9f21c43b48dd50d4608340df81bb227200c408b81c11a72354404380ed0086027c37886ef0fde1fb43a7874124360b6c1768320a43734e40438dd51b8e0bbc1668251049e36e46d39213853e377a8f4c2db1b8d1da688991e90ed1480e1878640a3d3198432a8385072a43ba8b8c291215d43be53e83cd151d434619385c903a235f435486a521a229f41e68a8f072a0ff2868cd7d0ed31da453e50af87360e0a367c06722160a0c8c68d76864f0c9c2e4c1d10b92483485781d10b921b3c1ed88e587e235ea367c32b03a2172490686610caa0f7c10b86cf23720e1a367d20d07be085c6ab81f701a60fdc6b8829d054a43bc8498d731a0202ec6bb915309be0bec8a645c98b9235f453e83cd11c9172653e86610caa444c36782a3071617243b4c3d314d1172632e86510d9e0aa42e991130cc21954151838b1b4e37bc47287690b922ea23b4ca7d06320cd43b483ba91cb0cac547476987d243443b446cfa22629f43308655070a29a41e98dde83a31b3c0e8920d11ca42be10a870691cb486c0e8c6cf03a21944330865d11ca35f46bd82a91ae6174c602826b160642bc1c78bbf07a22da2472c6610caa444c472838516d20cac8f48bbe91cb444c18c86610caa0a8c1c58b6911ca0cac5df48e58766444c1e883e91aca371c6dc877905ee0d8c3ac92028d9f074432886610cba195419391712226484c3678dd511ca2efc1e88b6907160e3c14f8b031b46174c1358c0491cb0ecc6e191131ac2375490986a90d4a0e542008b69041a48841b2829f1b651b3e90983b30d521a943678bbf072a0eb41d0840116d2301c581820d066244e48de8267243d1d9e870834a8d9f484c88986610caa1a9436783d116d20e2c14a82910ecd1b3e18e831b0766239c4728dc724660b746dc8da704a20ab41688d170e8a48443675213a2261aa433086550d4a0ff41c28bbf16d247a61e88ddea2e335ec6bc83271afa47a48b88d7305ba35dc18792078d6e361a8b8c1d1064e35e4474829f055a340407892131aea35f46bc82f311ce23948b88d76a3d30bcc0e888e711d2239416b8d7705ba47a46b98d01053e03c46ba917184a20b443a287430fba1fbc39c874f0eef442c1e88324864f486c9068215240e47246e941d18cc219540e8920d064e4894889922f042a45c2383c32b07bd0c9e8dc81d1a46a0c9c38387690fea1ddc0e88dd524720aa46d383e9244d48e61938dde83a348d41938d7d222635941d98dc7057e1c1c3b487f50eae0b7416f8d3903aa354408481d1246f0ccc1a55235864e1c1c3b487f50eae0d8419a9225245e0ecc6e382bf240636e46ef9233853e0a8c6d382dd1ba9480e1b0922f0766371c04591131aca377c90182dd05c6375469c82af1a2e48cc07081f7041a364c8a684d709b6471c6f6523381f2444c6b280910d4606fc89c80250066364c0fd914d09a6039425b8309246337b426c8df0876702441d952039bbe02446d3834b055a0aa468b8dd5240634e416f8dc72427096416c520381e248448898d6503aa354408491d72406484a917d20d245308541f15225864e35f490dd1b91af50c9e1e98326a41f0eac1fe43b385b20b5c01880df21ed0c9e1d983c90e0e1da43fa87570d52198432a86a5245e0f34907921b0122444c1c28b7d07fa0c9c16b8dc4a43735dc914809304960b62907c6510cba483c1ca838f162a0d2c13385d32449483e328865d16fa483c1a58267243548be1d983c90cc2195419c922e8e0f198432a870707920ecc1df8339066a48be199922922260f349179231053e483c1c58b7ca463444c04886a90ca21a8c33086550d4a0e145be8af307fe0d641068117037d48be3308655245e483c857838515e548be35486510cc22c545be838f06ad48a63518d7701260b6416b801f006a096412f80cf01c60bb4181830f096e35cc6ba8d791b0e360c17380670506023426c8d2b0e7a02bc3d984b90f3a129420584cd1afd) (ReplayFast.packedGroup 6 0x49ec03a82f705fe0014143925b0bb218e46e84dab81de02f40fb80df24f60bdc92d8d769a531aa4353821b017a07c40e081f700c635d4044810d24921c3c3ee871b035215b48918dbe817b34a46d5820d042a038406f80d30d521a8c3529255221202f426b84df09b6440c8f386390be237f46cb8deb1bf618f425991c7098610046eb84f31be60f9c16f847d150144260458087011a34cc160d1231b9902f692a80bd22b6083410a81f700c60b046e38d8d01de47cc06386fd22121f740019172a3e7495418082f31ba2459631e8dc2a213083492a8d8d01de49b2160d1f3017a456c10a81f700c60b04001921102ae0be48b242c1a3e602f48ad81f701a6018c35182c1037a041c88451f3841a01cc07791c501d247cc6c742c1841a01cc1609289042a0b0493a81f72507018c8a5527585f20bbc6ea42c1842a07dc03182c123e649b406382f905f618f46f8526d80c61b4a90ccd2d03aa351a8f9c19b037608340778d2d224647cc6cc42c18382066c0dd81f700c603a490c82c12295486607480bd22b608540fb80e101b2018c04f924d0de61bc423a87dd0fde1c3c37d815b018e14cc29d82f905f637ac6f885f108e147562f88638817b34a405e8dab9b560ecc6d84dab9a52352c3c282151b7248640fb806301160be48a54d4b807600f469881d51a9536a6031922a8f0b1a8c8ea40bd81c2037c06986a324aa1e1405e84d709be136c88191e70c7217c46fd8dfd096612dc8e384c30c7a00cc01d8df31bae06f423e82df038249323c2c20d042a018c6d487850fda1b8c6d5803f24da49d46c9526d9b5600fc6d487850fda1b8c92a820d00c649b46c6927581de01d2938c3011ba149b66d487890fba1bf410681f700c601cc04582f924ea031c07791c50546363a8f9c615250536ae6d487890fba1bf4106821503ee018c6d5829f251a369c6c4808b05f249c26d5cda90f121f7437e9255041a08540fb8dc51b56022c93a8da69b5708548ad92551b8a36a43c587cb0e221e243ee86fd0f0a1fb437186ef06c2066c0dd820d03ee038406f80d900e6095c14d829d1b56378c0468615251617c493a8d9324da375407782c123e549d603182f91b2249c607780c6a47b0f9c1924dab8ca248f410680e101a61aa435386a30cba12cc25b9123098600cc2e881bd04fa04fc0fa4da986c2456c07080df01b2034c03186a324e249d46d48257053e0a6c6f185d9216212dc6f28de1080e11ec2304da981c2034c03180730d4636b485884b71b56101c209853b1b52117a946d2551b8a0a7c6d05275a2b6018c10a836124e2450c92a80e101a61a8c9468dcd23ce12dc29d8dcf080e49d28a1c0e101be036406986a31bda42c425b8deb006a101c29d914305354a36045927122b608340fb80e101a6018c35182f9229a366485884b71b36365c203853b24eb11ec22f5271a4aa456c0cd81bb041a08540fb808d24e218546e38d8d0602371414f914d1b4149c61b0915b00c649c493a85d9230a4a2c2f88dab053e3782945cdaf053e379a93ac0e101be036414d863904ae36ba938c08d24aa456c106821503ee038406f92750c72023492a80630bb246142f88deb1b2e49c46e552759be236746e8927185f245328c6c47908c1456e8899273042a35946948d5d24aa357c17c820d1ab203bc0fb80630116031c37e87dd0f121be43f686e322aa1adc6b7515581c2037c03186390be217646b48d6d08f64552694c20d042a444c0fb80df00c634a48ad8d591aca03bc17e927324ea031c37e87dd0e72037c069910b050646346af515b841a01cc8ad9271251303bc8e28d8ea4e334a40fb927105fa49ea943c0df01a6442c1419285a31a363293dc06322da1ecc39e828300220014884515ba2b649ea8b6c0630dd61c4c8b6515ba4e20bf4694820d03ee037c03180ef01d234b40ea925b1a8e3634084915b221549ee93882fd1a5207dc07080df00c649ec3e586ff0e760a0c144800d0bb2031c31c928189be440a93dd2711a524a0493d9284a2bf457c1445285841a1adc941c63d1b394a069388d2922260854330865504fe0e2c351927f06562dd2938cd29042a08340fb80d300c61a8c9088d9301de01d437186e70fda1f74385872d02ae056c083859324e149fe35183cd16c149f66cc90b11b2d49ee397871103ee034c03186a302ae056c083858f24e306f40e082289a5349c4694527987a6232293bd113041a356410a8d6507ce49cc0fb91d09a53444c93b8d29007649cc10a8d6505fa08346ac80ef03ee018c06f927522951b4e36986f8a4ef444c93982151aca0bf41068d5901de07dc03180df24ea031c37c87ed0dc607548dd8d42a4eb022c0438d5f24b634a2939c6a309ae136c6b590b11ad149c6106821500c60d949088d9301de01d437186e50fda1fbc37c870b0de249b417b83b31b8d49b610a820d1b2603bc0fb80630d4649b46a8810902b214ec6f590b11bda0234937c4d7018d49b610a820d1b2603bc0fb80e101a6018c35181d5022e34e40de80870382031c26b84db23ca37b2935cdd506ca3582934c3072451499e086820101160ed41b281a7249249968b1871aa25f005c063912f0d911d263d98748a4c7024c899526184b2494292fc4b71bb1497638184630f1f1dd43c7525b811e0b5a8ced19d018d496637d80c6a43303bc0748d8b2432))) (q (q (ReplayFast.packedGroup 6 0x37c6ca86390bb206241078217001207dc031874f1b2647a404480ef046249ce35184d709b637b4911d0b11bd5443606f8189042e034c88682fd2519443606f8189042e034c6dc82f9221936560c482171b2a446688c82ff060236e288ccdc105fa37c26cad1190312083c10b80bd03ee038406f80d300c61aa435186a51b2a37046c38d9d1be2440c04480c70dfa1f7439c92731ba20b6c01a824b096e380c2b6828306c2446c9118d36a4e702f46c3808903ee018c88180c70df61fbc38c80e1019a034c35183b521fe069c0d580030ada380c25984b9234247968918d40a31b15b46ec4d9589be446405e81f701c2034c03186a31b2a06ec6ba91e522a635dc90080c70c2a42c425b86fd235a360420384130fba35fc3c4918ca3cb02f40fb80e101be0364069806305b6496c01a824b1a56021c01d80c704621be42ec85e10fda36048c4c6e3253136566ca8189042e1adc06f80d32511456e2fb84709b7715b4206860b0951365626f911903ee018c04480c70dfa1f7439c87890df61fbc3cb87430df21fb43778189041e085c07080d30d46456c85884b3096e12e42038413224636546dd91891a7607148f24dbb811236ec6988041038a02828c4c0630bc2462a6cac0631b16365c6ca91878bc246328adc08909be1adc6dc91e91bda15b4367c6150d9d34a63518d291b2544660c4820f042e02f406f86a301de03a46b88d931b3a34b492d91231b1a34a66cc83b50c2a15b45fc41898012034c06f818905ae357a118d1190509062600492731aba08c405e8d57011207dc07080df00c60bdc0c48d6f0c721764142873d0f661c0406387f181e218f46b041898012357417b9273046202f46ab808903ee037c03181891ad615b430a86b71aca46d46ac80ef018e1bec3f787430f2e1b3e1668623094d062611880bd1aae02240fb80e101a6018c35190b1096e35a420384130bc2359c020847908c21e1c3c487ef0fba1b2437e8017018e042c0778d431ab206246b142398c522da2118c0df01a6092c12882db1abd0026330865502a234a48c3800907920d941c586cf0792054405e8219021a0d9417e80e101be034c0318231076a08e414482830bb2092c31c82db0e171adc6e8423983ee1a8c39e87b30e2605742c9859b1a6e08e45ce46c78d8e0a22367c2fd017a037c06986cf0e6a1fb43a686b71b0e18f46bc80f1064908c6351915b16c1002605e91891afa1c2c6c98d2902a2198432a838b230e4a446ef8009046237c407080df0c72034c351865d0caa17ec8588ded0ada2edc62082d715120b0c6e34231817a35f404491e903ee037c03186a305fe137c11882850e7a1ecc380878d018e1fc40748ded1a7215b492d8c41235318546e342318bba37ba004c0bd1afa02248f481f7019a037c069806304620fe493580f105e249fc6f884df22220b5c6e3800905ba34e48d48da6a4ff0bc407080df0c7217643638284a313037c0a8870b230e34a405e91b51ae2462493f80e101be034c0318d9107e2363c07892951b3a18e42ec83250ea21f7439c828523164a1294dc2db1b194a563139144a30f1c2c0a880bd01be461c94a8d7d236a35c294ac70b230e0f948c49294a53311b494bc47500f14a566c99293832a377a3f8c0e101a61a8c85884b71bd6101c29d84db08c91f563f887d50c9d4a468f4810d03ee018c351929105061cf43d9871302ba14ec6f590b11bda15b42c985a917394a4606f80d3251b0bdc944c2d71b8d4626694870b02a2037c8da83db06c2462493fc2f721ea36328c4c06303ee462494351879a520544330865507920e2c1b283c902a202f410c927f079a456e2c8823716c534a63858151017a038406f80d30d46198432a865f1aea362c8da838b1b7234a488d856d1b7e42c425b8dbd0a8600d429d82db1b620ed45afc3d116bd446e1e8927e9a53037c0698d29221b0b5c6d84d378d462dd41e98bb69a531c2c6c580df02a246d46dc80bd1aea1a8c32a865f076a34a45db856d0b3636fc88d8bb49a53037c0a8870b1b1646d46dc82f90f0a08c46948db307f236da694c0bd1aea02240fb80cd01a6018c078911105be0b7469891a91b3d1c2e944928d0e1634dc694836121a236da69bd28d043605448dc91868e171a948ad836107b61aa410d870b23721012385d15b06c203bc05e81f701c2036403190d11af602240868d371b4a00fc12691730dc61fb4362870b002e056420385330a763784245846a9a6f02f46bd808901de07dc07080d300c6498469b8dc5044e443417b872f018e1f2c26b84db0dea47946f1517380c645ca947d1d90ea14a261f292891a5147a606f80d3049609448f4528d8436054405e8218a51713340565289817a0d841ed821b02a2086203ec06300f945b60c781ee9a5302f40fb80631a52456c6ba92490e161fb4371916ca2e700fc03a516d81de0334069806300ea00e401d80ab1a61456e07780bd03ee45cc8b68d7324c2456c6bb516d81de02f40fb80e101be018c126927b22da0bfc3d98d870e7a4a228b9c06303ee492438887cb0e761c2c3f686e301de038406f917324f601d417f8005007e47cc944c2870bb218e28f9cdd124c236ba8b9c1f701de456e17b927a9b5718e46ee4d299a521aa4353821b017a07c403181f71b56492438587ed0dc61c443e5873b01de07dc07080df00c6) (ReplayFast.packedGroup 6 0x49548a981f700c64a7c16780c708a61a8c32a865f0a86086494e80ba859f45dc6978189017a002492a915303ee1bec3f78719035204341678d64a53f36ec8bb84db1b3602f4004925522a607dc03181a51ace44f4063525d9b8e0bec6f8513d8012495405e81f701c2034c03186a3043202ec17d8d5f0a7615b46a48dcd0e2212dc3e5840708261e2c22f84791b91359e37e87dd0e1e1be43f6872922ee062400480bd03ee018c10c91411b22359c113913d2491359e8bb80e101a61a8c2b68d6b096e49742098d66a2ef34bc26d8d9b017a002492a915303ee018c10b8dc71be20bec06386fb0fde1e5c8a191771bd9450e05e800924aa454c26d81f700c634bc6cd8df11b8e0bec06380e101a61a8c25b925d082637a26ddcd2f1b36114c05e800924aa454c03186a30caa197c0d0819d1b76083c1088d650a86371c6f8853b05f6331430a91429b77366c6dd80bb042e114c00492550d46195432f854324be4a7617d8d5f0a7618bc662525f9b76085c0c480092282136c05e925522a607dc03180c70dfa1f743878d631bcb14ec6a44dbb838234bc6c981c3038a35448828d389b5f366c05e80e101a61a8c94d84b724ba104c6bf4d4980c60562697c0bd001249548a984db03ee018c6cd9271018e1bec3f7879724be4a6c6978dd11b763732697cdaf1b36497c94d83b500120624697847b05463792697c0bd001249548a984db03ee018c6cd9271018e1bec3f787190df21fb43718189019a0a7403c8003007600fc0d38d891a9234ba6d7cd9b24be02f4004925522a6136c0fb806324e2031c37e87dd0f12083c6d780630d6e37e47018d6f08f2102c945c53b08bd36be1078d9b24be4a6c05e800924aa454c26d81f700c649c406386fb0fde1b24945803900be1adc7018d6f1b5e1034086824f002d4a2e6cd925f253602f4004925522a6136c0fb806324e2031c37d87ef0f2e1c64945840d25194a2e1da84530d46195432f928b041e150c35b8d6f1c0614ec2b68be6a537002492a80bd252b06ec9008d86a5170f240fb929503824a2c94d81c51a5334a46ce529b9a7a35042b692998c2a12a2945c0cd01a64a2a94ac3b503564a462b6928d8d6e380a938c2f924e1497e26d8d9b017a002492a915303ee038406980630d4612cc261925f1ba23724180925d018d497e26d8d9b017a002492a915303ee018c17c80c724ba1adc6fc525d8df21fb437180631b5545ee6bf8dab808211e403b4d9b8c7a062236cc4b71b990b3e8a08d628313002405e81f701c2037c03181891af20b3c6ea8217228a358431c91d5021a17646ed8dd708f6136c29d81592152118a167c0090312038406f82cf22f637748ea84db1bad0b3e00492550312370c17c80bd1af20ed48a981f701c2037c03186a3018e1bec3f787190e861e5c36c8dd7216237646b691d51bba18541678623094935b617c83b5002600540d684a105a11b6605e800924aa454c0c48dc305f207dc03180c70dfa1f743c480e101a61a8c6ed847b0db21184203840d24bd1b6607080df0bb2176c6d54189817a002492a915303ee038406f80d300c61a8c8a286390bb217c436c82f30312083c6cd80c70dfa1f743c4925d251235b48c2853b1c02119420384b6a51311ec8c8525d817a002492a915305e607dc03180c70df61fbc38c80e11b02372c6b483b5021a06b48ba856d05be471c6fd4d9b8012495405e80e101a61a8c26d8d811b9637f426b83b51bf612cc8e384af09e60b7c6f9847d14dd062636c82f301c2037c8a280090c7217c42ec8189017a49548a981f701a61a8c6b88d8d1b36365c1da847b232213546cc84b3224613cc69682df14dd464603191908db3451400480e101be18e42f885d9031202f492a915303ee018c36c8d8d1b26366c6cb82ef042e11ec26d8d59018e14ec92e46d9a28a002407080df0c7217c42ec80bd24aa454c0fb8063041e08446b2910d1bde37ac23d853b09b61b6423152858ada479a8a1c1f724e6031c37e87dd0f121a8c6f6914321620d846f5853b23a5465e8cb8dff09aa380a909c6f9018d45568918deca2070f9c1da8a6c8313086c0049255017a038406f80d30d521a9c351818909be135c26d916f2206479c31c85f11bf637f42599123095e471c27981f11be6071416f847d135506263528641017a002492a915303ee018c0c4910d018e365437c87ed0e9a48f4909510da4ea0bcc6e34d95818e45d437c87ed0e9a48f46e382dd1b4d06268dc8009042e086c92a86a90d4a10141ed836103120bbc6e24189817a002492a915303ee018c06386f90dfa1fb43ee86e30f121c3c8aa92491af5002605e81f700c6062410b820f221a00246ba8d8b1b721e1404480ef018e1be43f6874d1b2a48f46d94d958c7a3652004d10d01c2037c6ca86390bb2062410780bd03ee034c03186a3001235c4077916f250a0b6c01a824b096e08c40468d82a50b454c6bb927d84a208c28b7c6a309ae136c8b74009a21a038406f8d950c7217640c4820f03ee018c3518089001247a493f823109ae136c93e527f81e218f46c751e981be034c1258251253500260448009221a038406f8d950c7217640fb80d300c61a8c32e865501de17ec22990b123d2092c002825105b6479c26b914aa3d308c414284d70e6a1fb431e874d247a37628e7c0c707ce473a004d10d01c2)) (q (ReplayFast.packedGroup 6 0xc4c18482ed00c637346ec8dbf01e2094431b8e011bae37ec84f8df5008211f403c86e30fda1d0417082ca9baf03c426d85df2511366e23c910e98d711e48c847558ada0814044800700c631ac27286390c7a17640d287f11bda37346ec83df01e20bbc1f283250ea21d543ee87b30e721c048c580c71b7e136c8ea8dfa8fe31a8c3f84d978b222f226b2c3f71bb131ae2b680bd000e1a8c27286390bb2069463586d90fe30254363c4b700521b1a36cc00709ca18f40d286d90fe20394037807123f91fc63f88dd898d715b4102808923ce0b048b28dcf09b603a417992888fe3023c69e82df10851b666ec8dcd07921aa4352810301f636642008d3d05be440a363c6a3012a1fc425941a581260b5a0d1c00300ed02f60d081a30112018c05e81a505da0c2418a830f1a52371c9398dd501d200ec16f919d013d069627280070d46069404a84b3096e13dc162c02901c9069627286390bb218f405e856d058a06940d081a30112001c89e8ded1bb238041f183df01e20d841f2922f1b3246d492a91d51b9a37ec17784db251102f62b686a3076a02f401380230052036c06e82db0db10b16036800700c61a8c2b680bd058a34bc18a83e307be0d841be83e509ca359431c90b10c7a17646df8dd901e20bc436342c580da02f42b681a50342068c044800700c61a8c22984db18d613946b28d291bda03a401d8095096612dc25c840701421bcc37887dd0fde1b3437d8017058a031a6b2c4e50cba195418a83e30c720df42fd4c6b80da001c35184e5001237346e3809509660c543f8c4f701c902f61da80bd250a0b3e0499094833f024c18782db006a1a8c27484b68313176411840bd876a15b40d081a30112001c03186a308a6136c05e810309ca00246e682c1012a12cc074803b01ca12e405082ed233902f626d84530ada022403186a309ca00246e68d8d0582025425980ef007612e48d082f322c90026272865d0caa024c85d830f23f5001e05e800701e203a40048d791a56448c31e929a801335940cf800701d203843f891c7031208443518c6b17f2002435b82ce8013067c3518c6b031200245f385930b522fca004c1f7017a002492a9153033e062410782111aca037c070800701e21fc46968d9b0e361f743878d6f021a018c299815898d7062410880df01c2002400380f10fe234b46b283b51be203a48e38ded0c2a34e46f5819f019a1a8c24585a918d613fc2668de908fa37ba6b2c0df01c2002400380f10fe234b40c4821124aa36ea696d1d50c7a375a0cfc7f10312001c07880e9033e359c10886b71a5d1fc60c48211041e001c074800924aa1a8c32a865f08a6150c3f88d2d1b7635941da8be70d6e35b629d8d6e9acb197c32a84530a861a8c6b28df11a7214ec89182cf198934b63f881890422001c0748d2925221adc8f24d299a7215b48aa42c19a6615b416047f18cbe062432a820f08a6150c108800701e2002492a86a30fe234a431e92570a762f9a694c00701e203a40cfc63d1a6a448c8c64189800e03c407780091b1e06248a08d908313001c07780e91a5a448c00492551b1a34a400380ef24fd001e00480bd01c2037c351819f000e360485891d52535001e0cf8189017a002492a915303ee038406f80631b2e001c1078211220a36bc06386fb0fde1c643a187971bc247543518de1216236ec6cd8d6d021a06b41da8ded0c2a4a6425380150c460b326cdcd6f1b3637c26f0cd691b9637ac6cdc10d076a06b26b6cd651ad635b494c4007801249540038d9b01be03840cf910501760bec0c491411b89001e6cd80090312067c6d78d97017a49548a981f700c6031c87f9141042e02ec05e800924aa454c0fb8063018e1bec3f787971b2e1a8c8a18de12162001c009810d253235aa003cde122861a8c85880bd001249548a981f700c6031c37e87dd0e1e1bec3f787970df21fb43718d971ac6352429980072532378a003c0e101b2018c2038007252e11aa6f0c19f1bc1450e00492551b8943fe37d87ef0f2e1c648a981f70d4643fc0d581a9002636ec1da8deb1be242c494c8deca1ff033406986a3038236ec87f86b71bd6364c85881c3038a37b46a88d390c2a015425384b9015943fe87f8d9c9b771c2c6e347038e06031a6cbc19f1b2e08446dd513d8ada35aa6b3c56d1acd441688282f905f637ac8ea8df0a20b49546e38dcb23aa49c2880d27124b9365e882800924aa067c94280bd2202086489e80bb05f606246d7915303ee1a8c2b68d97216236648938d6a9b2f067c05e800924aa454c0fb8d97224e35a2882c1c1033e1a8c2b69143216236640e181c51aa6441469e51438ada03846cb8dfb038a471a89ec189001202f410c9141033e038406f91d51bc144060cf82171b7734bc6cd819f0ada1adc6b34daf8c7a4a026b3c6a3220134be3518deb216215b46f6419f817a002492a915303ee018c6cd84db033e361c6bb8daf05f6031a167c6151bd9067e3518d2f059e067c5fc91771b36114c05e865d0caa086405d86290bea2fda0cfcd2f22ee136c6cd80bd001249548a981f700c6086405d819f018e0bec89e810d1abd067e0cf8d2f1acd067e697917709b6366c0cf913d24bd34be8bb8d2f1b36114c00492550d46195432f82111b8e37c48a18d650a8614ec6f686150ada3312167cdbb22ee136c6cd80bd0012) (q (ReplayFast.packedGroup 6 0x452423d8dce834718bc8a281a30c5e0224003806309ca0c540d283e30c72370c1b085d90d9e34b46d982f723051b3e003831509ca18e41f1865d0caa114c2fd83711ba5068e31791450c5e375410184e50d9e49541898d2d1b86068c23d8dda8d9f18bc6ea8203017a022403186a30da6031c37d87ef0e321b3c15e82cf1b86495c8c346cf8c5e375410180bd0112114c0049257035a042c08686cea2f30ed41b28b60857b1a8c8bc41a38112018c3179275018e1bec3f787190df21fb437182bd017a495c0d151498112018c06386fd0fba1ce437d87ef0e321be43f6874d0dc602f46d88dc700f2000c00281ad05060f2c1924e0188a637346af840d229214ec38a878f08bd37766ea86b71bb937d688c8e01017520968fb82f71b651b3e6b081791a9d18be00383190d9e0c1431784d3104a34b49404825860a114c162863d232d18be10286cf060a49540378319017a066c00386a90d4e1a8c3178df507ee0f7c1f183e506c20df48c88d2d0176465408282c501ca023c4b781f10c2a20946cc81c51a7946560038d8d1abe041408680e5245e023c0e28d32a32302240318797198a0bec06386fd0fba1c3c27191909beb18bc367830524aa01bc18c80bd000e4634696896b1bea36ea4b5cdab020a0b144b580e49beb1a8c6fa518d998a1adc880c4e31bd5331627284e31bfd1e5e2718dca8c5f1b3c18280bd000e1e5c1f1836106fa18f405d8cc508a6195432f85430c5d33163cb86cf000e0c141f1837d24aa02f404480631abe0b1417d8d6b018e46348bb86fa8c5f0224351810d0a76331431791d28f2f1b3c1829255017a022400380630c7a1e5a6fac3b511b634a608280e48f2f440406386fb0fde1e5c6948dc71b560b148c68dec9a53022403180c70df61fbc3a18719017a1a8c69483b517f206b40088df49a531adc694496b92d637b28c8d2491ad146362069298a31314ec0ac46cf8d9e0c1c0038706a2bf001c18383df07e20fdc6c84dafa2be031a568c2f722151b3e05e80070d4636bc08286cf09a618f4918896924451b3e6d781051b7202f4044800700c61a8c10291890c7a44646d580c70df61fbc3a1879712d237ac03890b11bda25ac07283031b8e0944367496b8d46024c8d4896e92d336ac6dc86a30cba195422985e10bfe25a44b58ce917ee03941818dc705862b428c4cdaf1b72022403184e109c613946f68deb223236ac20685e1018e1bf43ee878908c211ec6f74daf9b5e18f48c482030112018c31e9119018e446435b86fb0fde1d0c05e80890d4634a41da82511bea2fe28c4c6b71b81461e3098bf8a2ef1fbc3cb516781260c0c07244b3812a12ca0d1c1a30359459618181a4a2ab018c06386f90fda1b8c03c80050461450e0be8382a28334e41608dc6a27b031c8b08158a20b114c8fe51038cba195417691faa1ff0c1c16250bb8d46425604a84b683bb07740724e0185ea0bfc6d94dfd8c522f5a6fcc06f060a03926fbcdd1058235026b2c65d0caa35926fac61d059537ce18986c69be30c4c8ea418980c606226cdd1b324f9359618491fa862f018c18b4d298df21fb4371917323e51fc61b2927a8da70bcc17e8db2862f178411842c18606496a05ec0bd228a1b4c1608007060a0b12160c2c10da602f43f883171aca03a469483071bed359605e86d305821fc418b80950d46038c25b8413080e0bb494082050112018c06386fd0fba1e2490580bd1b56018c6978db9230e37a218bc2bd07920ca418b42c5812a1a8c16247f18da6001c27087f0858b138408282c5096d31ae2ef8e0485831a8c36990b1017a4a041028089000e195432f8d651b5631ac92a92851b8e0c441f183df228a0b041b0837d07ca0fdc6af85431b1a043429d922f23a606843178bee98d702f46b28dab0da60254940820501121a8c6cd8df101c60bb41868303096e34bc6dc8dd5082617840788c6b1bd137c66cd86d30d4602546f94dab817637c26cdcd650d461b4c85880bd2502081404480631ba236c46e382ff1b360b048ca8daa9b3702f46e88db105fe1b4c04a86a301c612dc2098d9a9b571c3c00383e306c245246af91f11b8935963698d6501c60bb46fa83031b5637de8918dc89b5702f435186d32162025425b8413250208140448063018e1be43f686e30d6e018c6ff8dab1bf137d605e870a8583025400380e701d20b0416d802722cd359605e86d30d6e35926f9c2db006a378627084b69b2f00ec0514d65812a0b5c6e846d38ada1b4c6f9856d017a4a323a0c0ef01e235946cc46d3817a15b470186d31b9a0bec94082050112018c3a080c701de03c46cc8dd907ee1adc6f64741817a15b470186d31b9a0bec102800700c61bf43ee870f0e724a346f683e306c2365c3a08dbe8da702f42b68e03250208140448df50da637826fac0e924b634f26f9d20d1bd93786031809321760b6c6df8027006a092c12c82ff1b5a031c01f86f904621fb42ec91892365365e031910a8da7035c05e856d1c064a04102808900c642ec16d8dbf04b20bfc6d680c7007e1b4a363c09509d21a8c363475581e21354944474186fa492489e40bd8eaa038c06a856d040a02f404486a30e8242c425984c309ea13cc6cb8de11be611f46fe4de188f611e46fb4dc981e203a469a4d9b8ada081404480630582479c6e480e90076136c6cd4741861e) (ReplayFast.packedGroup 6 0x1aa435386a30eee024488a81bf004a045c69f831301ca350e08180fb03e934fe27287772226082c05e8ce90da6441418787971a7736fc69bc7f11ad533a600380ef01e245fc6e44797881a135404686d30d46024400381bf020e444c03180c70df21bec37e87ed0fde1f7437186c90e1e1ce43cb8ce91a6746246ae4ce98d46024400381bf022e041c889806304a2005c01e8d4306ca442a3cbc6a30122001c0df81171a9a475c6d8477789ca02f40048d791b060bcc0468777062618e42ec8d8504161d523bbc0bd001235e40048d75011a0bcc1058dd71b09040693a910d1b8502f600481bb000e1a8c31e81011afa36ac04881bf006602f430a82c59bc237b205ec101017a0c0c6e341018c7a001c080877724aa0c1407c82c48eef040400480070d461ddc3cb8095216212dc6c08033037d1e5e31e91190202001c3cb8ce901f131ae0318d6f1ba237041038365223e31aa695c73b221533a618186b70d9d33163518091000e06fc0839113001206ec031808d09b218546d88d5f06ca055c38887cb0dfe031c07780e91b1a44e469946cf84161a8c0488007037e041c88980631ba231ac04592810e221f2c37f86cf018d1e5e8b282c08eef18f40808009000e1a8c3bb8095096e00cc87b92068eef18f422991190202001c8cb877701f20c0c385808b0d6e1a8c0488007037e041c889820b1ade35b46e0836523a61b3e07780e90d9d1dde004920681f31aa435386a301f10b060049294820300240dd800701c60b0492a81010eee3312080c0e301ba18f492a82c522261a8c06b8007037e00c4080865d0caa114c2fa43179abe48bc6c642c5801206ec0038d87058a4802160c00901c6035c0dd80070d460b046628317037e00c416d87778f2e185416284e31bf50c5e2718d808583038c00382c50012082c31e911901c6035c0dd80070d460b0488981bf0062041c16d877701de03a438586cf0c2a366489c8d3c8583134c07180d7001206ec6c38d751b06480404682c105b634ac12580e9062d25b61b2915c8eef134c00481bb00c625b404580c70dfa1f743878c6b0c2a36fc3bb8d6a98d7018c6b787771b8125b626980e301ae018c0d18db11abe02341b280c722c247824b5c2071ade35ac46cc6151abd1dde1b281568d9f367489c8d408d8f0cb46fc41018cc2195414d82a3070903e60489115037e009408b80e501f204040fa43f3a2621b8a05ec009000e1a8c6be8dc7012202f20d1c009000e1a8c6c18dcd017b46040df4009800e002407380ef01e202f40d18dc91b1e023c8a281dd862a13941f981dc834702f400480ef22bd02f600480f1034637743638007017a068c351865d0caa1b3c0378305058a1ddc6d5896b1bda138c88086151bde17d42ed8ce88eef1b1c1da86b7000e02f400481a301ce1b3c35188db1bf2138c328865d0caa1a9414e82a30ba638142fa86a117ea2fdc3008bfa8d9f1b1c00380bd001203a40d180e70d461b3c69c8dab011e448c6f6861512da1b64271862e8db336e46d586a30cba19542ff8deb0bc233a2367c6b70d461b3c85880bd0d8e0ed40d18bf90c26380a367c6a3017a1b1c1da81a317f2197432a85ff17ee18a46e08c6b1bfd1b2e6358dc08d8f002407881a31bba00240749141001203a40d186b71bed18be19480e4834718f400480f1017a375435486a5034634da165d1350f0d068e00384e50c7a002407881a31baa0ed405e86a301ce372404788d901ca0c4c0778d8f0cc2195436740098c5e4514165800909a618bc003831507be0f8c31c83e506c21b643638295018a1ddc36587848eef135c6ec46d9862a001c16786c709ae3732165c00905964a0224cc3e7176d0b2e165800909a6001c3bb806f1be20c4c36384991bd613546f6449989a6001c36380bd0d460ed436c8bf911b6126407284f717a51dde0049273017a18bc35486a50eee34de90787428eef198432a90ae8e87446c69b42cb80124a0400482cf09b6135c8f341a3859e370a004c62f228a002418a800703460b2c17783df07ca0224031820523a11c6618a83e306c20f7c1f286cb80c648b2165c00700120c541f1836100c6139436390f51b9e0b2c8ea837d1b9611ec70042cb8346001c004831509ca43d431c85d90d8e37341f183610112066c0318db123ee36bc365915680131ddc102808900c6068c317800924aa443406386fb0fde1d0c38c83131b3e0b2c27286391be217646f592891bdd0b2e189806f017a022400386a3076a236c0d6801105960b7c27286c70c72039436c85d901f634fc6f887551a75367e189925509ca18e46f885d91b964a246e74d31800634b60318074801300243bbc62f22890026102862f0112018c0048d3124ea031c37c87ed0dc61ddc6f58db904a2062484f8de9245637ba3bbc08900c6031c37d87ef0e861c640d180bd0d460ed446d81ad035600440e082cb05be0b746968063018e1bf43ee87390df21fb43a687769a6334c41678dc69a6308140d180bd0112018c330865505e6031c37c87ed0e9a0b3c192923d22363634367d14307150026004862f24ea068c05e808900c61a8c06386fb0fde1c643a186cf1b720ed446d81ad035600440e082cb05be0b74696cd312356367a367c6fd0fba1ce437c87ed0e9a018c885918b06c2177c192911b1bdd002622981a309ca00248818dc70406))))) (q (q (q (ReplayFast.packedGroup 6 0x350207ec0bb01fa06246f68deb0ada25a20c4c6550cba17fc07e806d076a02f46df8dfb1c061784471862e817b1adc32a865d0bfe37fc2b680bc81f301e431e84e301f24a346f640f98caa19742ff856d231a02f436c86151b5502f635183b50d6e1b2c5fb40bb800e1a8c68b8d1f1a460ed430a91ff17f101e60038d0d055e3712004c0fd234d001e05e91f5001202f403c800706220f8c1be917d017501e603c80bd07ee03e203cc0bd05b6002605e80070d46002404a8079222606fc01984b701c6068a03cc079001300240c49145017a444c18a81a3a36a03e688980bb041207fc6ac4009831202f40048d751af243d400480bb016a030405e800705821c646bb40bb800e068c12c81dd017637cc8a240bb817a068c12c81dd000e0c441f1837d06c20f7c1f29255012a1a8c1fb82bd222a06fc36780f90382041c274831705f602ea15ec007034602f412c82d903b9096605e8007058a43fc67441dd8346025400386a3031207740df8033096e038c26984e91bea0af20eec1a300f306240048d751af20bc403c9144834702f400481bb000e1a8c12c925506220f7c1f183e506c20df40d18741058a024488a81bf19d2070408383f70c7a0c5c30a80ba834702f412c800706220f8c1b883df24aa1aa435281a30b92024488a8737228a101412081dc8e6f172400380bd07c601cc1fb92348b9300241608d7705de18f46bc41a3817a0964003831107c60dc41ef806f00c61aa435186a50b92024488a81bf020e1b3c202824101ca134c39b80c7011602340d14737817a001c18883e306c2018c37e87dd0e1e055c05e800706220f8c1b880090e6d1b3e3518091000e06fc0839115038202f48f6831107c60df41b083df07ca4954037806307ee03e418b80d109a6022c89480c71a8e00f493645c9817a096416dc00705b30c441f18371001235ea12cc0bd0cc2195412c82c5222633a4922926907e20e1a162c0f101de02f400492251ae1096605e80070d46198432a825905da0f7c1f183e506c20b140489113222a06fc8da8387038200c408383f105b6209418b42c5817a001c17683df001235d417888e51af109660c49145058a134c35182590122001c0df8025222a02f48f683151b3d0b1605e8259241a0af63518091000e06fc0838031222a070488980bd00c60f7c1f191b505b60f941b083170116031c37c86fd0fda1f74394870f044e055c6ac42598012360c6ba84d70012360c04680bd000e018c06390f50dfa0b046bb87dd062a1ce48d783e2831302f400480070cc2195418383df07c60fc42e48386817b002400386a3031235f404881bf00660b1400481890e9e35f405e8ce9242206ec04682591b7249546e381010c2a36ac15e820925050af626984d51be237aa12cc00903121d3c10480bd031237540048d7d0d46024400381bf022e354467491d70dc61fb437c82f1011a018c9374189817a001c0c4825924aa04046f9820b0d4642c404a8009000e0af416c8d80857b1a8c04a8007057a0b6400480631af2355c8a98d8701e2137406386fd0fba1e2427090bb080e104c6bf847925150af60048063222635e48a98d8701e2137406386f90fda1b8c27090bb082645ea12cc20b017a1b4c35181892162125c0048259057a36046de80f12226363212cc0bd03121a8c04a800704b20b660df80331bc109663698079092e00240318d871af235d48d684dd01e2138485d84131afe11e48aa86d7001a0a1203cc6a321620024003806309d2067c85d8033082643dc6bf8d791b0235d46bb804108f203c403c86e30fda1cd48c585df1b09062600481bb0312096492a82c1222625ac0c4825924aa0b043518091000e06fc08b80bd19d249c403182d91aa6373401e808b24da4a0406342d98312096492a82c10d46024400381bf022e02f4674927100c6023493780090376495403186f90fda1b8c16c86152376353216cc6f90fda1b8c0318d5484b3082c05e81890d9e446412c8ce9222634ec0c49119017a1b3c12c83b30d46024400381bf020e444c6628c6a84b300246c382c11af2360c6c0808d09b2082c0788063018e1be43f686e301e2024c12c803105b1096603880930012018c8b980751ae600e40208259006e10446bf46cf831202f400481bb0d9e4954160911319d225ac93887768f2f0f9c113477785821a8c0488007037e041c8898453232e00240dd80630eee023406386fd0fba1c3c6f2878591b235ba3bbc0631b9a35ac045853b22791b3e1058189223202f43bb8091222633a43518007037e041c229919700c61e1406386fd0fba1c3c6998189017a44643bb83b30d9d1e1632f865508a6150c32e85ff011a380c6b591b30a762552367c77719d2114c8cb80630f2e1c2c367808b1b351dde22991970012361c6c18d750416178404680091af203c49448d848313002400386a309ca1ddc0c4806f062637c46c08091222a06fc07281171a85062610580bd09ca34fc0488007222a33a435181bf004a045c6e4830f0da6018c0c48db11a96022c3c2914a831302f427287771a7e02448898007222a33a435181bf004a045c6e4830f00661b4c6b68d8d1b96062469b4dcb891611b20c4c2510116135c0c44dc9800e367e6a180e49b1b1fc46b44d438d521a9c6a14d6d8fe2357a69fc0091b0600241678d770c2606ea3bbc4e5000e) (ReplayFast.packedGroup 6 0x4922080c3e7064503f6038847281f31d1c38e40c78d5a1acc1fe40bb88061abc1fd404f8012013c19583da8147164c56040798eea1e7a027c009060e1954330804f070e085c383404fa3720022022c7ed0e2d00260228de3001201146ef4009801202ec0278193062d013e0228ddf001202ec02281a3011a066c330865522260e140dd86a50d520ff43a1849f009e4954150810100f204046e98d91040e019407983e722a2444203cc08d222635646b083f707ce01e2027c0090336198432a9113008a0e140dd86a501761aa41fe8743093e068c046809103020b5c36980a3009e037c0fb80f91ba606346c8913301e60f9c88880c716ae1bf416187dd1a9a1c3c16c40f9a22635646b080f324ed013e889819b037603f402780910d521a9c32886a30cc2197488a81bf0062045c0fa835904fa13342e8404581760024889800701f2347c6f68dd91ad60a9c15686d300ca36fc6d68365049a0a0c39e87b30dee06441069139222a34f40e0808701da0b9c022809e8323002405d80f9000e347c1538dbf055a36b41268ded0da6444c6b5806506ca0a0c39a87ed0e9a198432a838b1bb2066c0dd86a90d4a10046cc80f307ce2d5c18f82c30766373207cc22d054e0ab40c89113030208b4046819b01461d3c6dc8d931baa37bc6d381fb05e203cc12680f921ee037c0709273046217642ee86391b5503e612682f1011a066c0dd8033020e045c6a8804901f208c4142849d096d03e62ec85df213a37aa051c6a50d52100488981810cc219541c5822d011a066c0dd86d30e86127c250849b07ee081c24c80df019a028c6c78d8b1b120d948f492870e7a1ecc38086d5018e03b490c810901f1028e10386d32226060405181d507f203cc1f380c70df21fb48cd87290382089a051c2c1034a028c1f391bd2221028e69a8da31b860b8c02280a28933444c0c086d307ee024435181bf020e045c24c8d8b1b12351c1b2824d00920a0c25bc017243e1cf224cc6a3012206fc08b91150382081c369911303020fe407983e722490fe60c08db31a9e368c935824d22420b621fbd1131ab235846ad81fd01e60f9c88882dd0766357a116c0070d521a9468b8d11062e0bcc20083b304590c5e046820d222a073c0e091392226001c6888cff23be33e467d82f300ca081c0218317013e1bc43f786fb24dd0c5e00382df0766343203cd25500d224346b480790f0908b60469113000e34448e28cff1a0a019410383e7062e33ec08484d7018e1be437e87ed0fba1ca4387822d02ae05641b0858f0e850c5e0038d0d1a22075467c82df0c2643ba16cc10902ad02ee00380bb05460a9468a40f98092005a05dc00901760244351820d037e00c491c819b037603e40c981a281f30abc07c42d785ae358a0d1c0071a2903e60038d1f1a1a185431e8d228177001c05d8009076603e207ec2d90e8503e632886a50012444c3308655071603f415786a10c7a1aa415583ff223206340418de3222606040cd81bb0d521a9c328865f0f0a068c10382d71b6e13d418b81f5099a14c42b4853302b61c443e5873b221603e218bc207222606046a287110f9634ac385404f809e024435486a70d46486a0d1c7430f0a126c0d183651b6218546e042d98936358c0d182d786ca36da0d1c1a316dd060603280671ab903f6003863d01f900260038009030234041538d7a8303002400382d700120b6418b8181054e0a846f183b50d46374c2b68a7705ba36920c0c317076a0b64004800707ee060414f8d148303001c68886a30302341a1fbc00721450c5e0049255000e34341538dc485b3002415282d885b7083c07242d9800e0a8c68a42d79a2e0a9c6ef42c582c2048a160c0f301d634d203cc4eb1be100260048079000e064c6804009801201e46be8d750da635e46b880f31b0602340fe806722de473a03cc079252601e40048ded228a377c6dc8d9303f2022426b82cf000e345c6ea80f300ce0bc41568d9483470f34162418185ba29da03cc00900f2451205ec067050901e6167800900f202f400381931a3d02f66e683b51bb21aa435284011b320f9c3518bb70b3616445da8551177101e600481810346064c004800700f247fc0be80bc8347001c0d18d0c83bb1bfc06341818d4a1aa4004840103ba198432a856d017a1d0c0c0838a83bb001c3518d0d1a2234148ff83b50931068e2b68191017b1aa433086550d4a0e0c1fe87428013002406980df017a18f416b9294817b0b0405e80071a3e0abc6f1416780ce499a05ec6610caa02f41c5863d0012077410c40bd8c7a02f400481a3091a038406c865d0caa059c8ad42c58d462da45b0849b16b502f605e82c1800e02ea05ec009017a03846b2928c817b00240708d6501be034c05e82d71b750af6082825989c60392004d1650011068e00380fd8d6e348a051d19d0145002600380090c7a4a5407e80bb251a0ed4330865507161a8c0d1856d17f21e1430a83651b8107762b687430d6e0fe46f341a3876a1a8c2b68b60817702ec68b418993960f444ef40fd8c7a36ea07ccda1049a0a0a05dc2af1bbd01e633086550716001c3518d0b19fe345c8ff9178801301e431e9295017605ec03c863d252a03e407e845301761a8c0c48ded1b2634bc6d586152332002451581c51a71062694a86b7076a114c3518d9d1ace466400489e5038a)) (q (ReplayFast.packedGroup 6 0x363e12190849b1b15b4251474b8d921d2a6c5c5f1053536268a386f501413616049830d01c935fe084810d1d8d35f62e886e49af7019489e41a78402069c93281589af3093c17192409ae716fc6b8c6910cd135be26e85db08c135b6109811d02e1114627384509ad70cf41e283589ad3085418683d88a9b15142a684489acf43043bd47fb8db21fea6b2c13f06b1358e0a383a306b1358628a84a09abf045c0db4d5d8cd63572228c41908d9111e223802108a1357635d86b49ab703ec05744c980b213246acc4130891355e19385229aab143c2384d53879a0ef26a8c3a306bd353e0b48d4d8d26150a6a5c69307093526360832b0c81351e19883d106d1351633185732172017c20a84489a870f0435a4d41867a0d6a69fc3c106b134f621f84728edb1db486081d09a771a4c0b483849a731afc35a4d378b7642e269ac5bd006d1ee6360911c8f6f1edc3dc83270f461494322869c9a6705242384d2f8b7a16ec01b4d2b8a1e1262691c66d0d69347e33c869d048748841f54233848608cc072499982960d720e6c12b0399219e433861d1331347619983be83970224043822303950ffe1e083fe9a2f1db43d1869c9a2b14142b74d11861a48a2686c0670f1a463c54c9193001a02f2685c08d09b21bea053c58d014e0f0c072808f03e1341e2c0849c8c27104424483f68bcb179436686129a0b01640564d01840a082c1048f8a99ff103423d8bf699f7019429d870f2152057267cd14f0ddd33a602080f108fa01da662c58703e931ae020847917ef11845dbc3f300ed2dbe28a849896b7084c08e81b68f9b027c3e6822884b719a412d80370b7609f2568c3e703fa01d2560c39b02e1277e103836502ad25ae28a857d093125a60db9107024212620f1c1e30d69255601d81c50141243620e841b0cd106061b28181222e0a0a472c74708912366271846c904b122c1fb47f58b1e08a23f7c65708dd1fb619e83568fcb492c05043f187e20f623eed14f22551f263e491a285b701b416d47db8c7e1ad23ecc0e9007634b23ebc0e309fd1bfe12782cd0dfe09b23e9c40908bd1f4602f84488407085c03682028f9f08a405087cda3621caa1bfc74708990dee1bf837b0cd11f2e17885dd0c6516de37e86f28af7445c14442d1a3b608a2097c1c7021600ec074825101120bdc0338d2d0dc61b9489b91dd0b9219fc2bd91a3059a0b4434285b705c60edc09747c786660ee23e2c4e307ed1f061a587590ef20fa23dfc159214e005a3dec4e309fd1eee20884488f6b0bc42ee90ad01791c160988159229e1c123d9c53b02b91ea637d912a8f3f056493281a88f2b0d841ec479384b609f23c8c4eb0a0f1044236412f825e04c491b85070f13175c3ab4785862a1e0e27580e48f030f0c0f7477f862a0f7a3bbc439212e42e23bac3e507b11dce04f87658de61d7e8ec8d2c8eab03ec26680ae8e9f1044226474da1f234b23a3c417082a19a23a1cd2d21f215e23a0c7610ead1cf617782dd049e46fc16646ff8dfe1d1239cc10309fd0e26076916b013d0e061c0865b07111cde10291268463019c118473580ce36ba318c2ff0c611cce07591a08e5f02343aa472785e2375a36bc0690dad1c760fd914c8e33022c923471785e648f2388c08d25311c3e26b91848e17021c92642d983f60b6215ec07105791c260fd8d488e0f021c6cb4007800e47fa03dc06300f501de0318076834f02240d3428380ce0a0a166c08b059906a604481a8835b02240d6446180d2118204fc087013d129604684a488bf01a422f446580d21192231c06908c506ae04481aa850f019c143428b80ce0a2a144c06705110576032815c82b301940ac415b80ca056a0abc06502ad128e04684a2894f023425340a1810e0282052c08701490b4604582d08953023425447018fca1d922e9c7dd0ba51bfe3ee87328dfb1f7438446fb8fda484a2e4c7ed0b911be63f687948def1e043bf46f18f021dca373c7810ebd1b663de87ba8dab1ef43d446d38f7a1e4a368c7bd0e4d1b3e3e887c48d9b1f443df46cb8fa21e422ebc7f50bad17563ba85d48d931dd43e746c58eea1ed2353c7b30f991a863d987c08cc31f2c39745d18fde1742328c7ef0f05193e3ed864e8c4b1f6432746138fae193a2ebc7d30c9d17563e38624802f1b4400b45d38d9a005a2e8c6c9002d1726362801680eb03bc03180748af7019c5684579821a019489d45778b16433a0f6c1f903d90b4e04982d28aeb01c484d40b3811e02ca057c08f015d15ce33685d286b719c41ad435d8ce20d72298c06f212112c604a84b0896b025425a429b80de0a6a16ac09305a913a6049909289431a8c2ba449f8d4615da24ec6a30af11266351857288db01c4236417180da05c2056c08f015902ae04780aa8163023c05844978cda175a239c66d0ba911c6337853086b319c41ac435f8ce20d7a1abc67106ad11be33586a088d7024484341b9812206e20dbc091036d06f604881bc88071a8c2bd43fb80e211ba1fcc07108e10fde038846a809f125c02743238832429218bc06f20f90b5e0038d1e8583001c68e4285800e3442116c00719fd080e18a91f880eb493c03a41ed8112042c0e181a683d71b9c3ee87510649075607891d6837f07b435981ea832306440e281c31db5064678181c71ebd040617980f302010606101806706ca) (q (ReplayFast.packedGroup 6 0xbf43f849098eb20d422fec08d00e23e040368f4300de3d8c030862705fe177426c85f91a9206544848f5d044607ec8cf45f98bfa195c2fc4fab8076452a7d3cfa708fa11e482d4fa7a0a611ec82a4fa5801e11927c5c7db0571357e06c8d5e9f131d7c3cc4f5f80761d9405045b7839216da7acc1b71de73bcc7d781c71e013bce0e481c31de53d5636e90b49c071a3c7014f4d849a37ea305c60b1bd93d2e20684a29b4308046d04f4981b200948784f47829e06627a0c1d9036d264e1f783e090e721cc44f826b1325389e7278e271c0e07147124e4f9e8238340e38e4e9e8307240e18e0a8b6f02842db81309e4335f403b4bf7802a00145fb46d5843606621ccc68d07321b523e0c3310f8131ae2048c6a9e130a2c88b815c9e0718f415c4efd8d12435a77bc0db01b201bc03683810d1a1b541ef47fd87d21bdc3fe4eefa1e206fa770c5830d693816037806d067a0e1a701c07100de38062dc85fa9bff0bc46864dfb85e208c236bc6d7017937de331866704c937d61268df385fe02f26f8c0d1019e18e26f7c10b038e06a26f6c4a50c661a9c3ce4deb8ada06b26f4c201021a05726f3c2f705152dbe103815c895716042558b6e9bcb080408681c30f3d3786121869e9abf075c6af47a58f4a1dea6efc19b077534fe0b486930aa6376a323c6450c8e34fa6eec3911ad5376e28a849908a2150a6ecc2111b09375e2dc90b89ab315cc85c805f1ab110c6218843d006d37461e883ea816701640594dbb9cfe401c23c900890ab3ff48058615201d210e8168f2b05be4102011c0231ba2210a011c8550aca21546dd8023075621dc41b84f5126a02746eb82c31341375e04780931e29215601188551bab21dc6e6c61d134125461738f1490ab0eac42a86250da921561d586bd10aa11bc345894b929616444a84dc5812a02442c1849e90ab21546d9c59b0b2625924c1c3ab0da9215635e83ab0c4a11ba36ac6bd08dd189604a80910cb2100a307c2470809008e307861d0046260c30784f51b990bae31286d50a45008e30782eb1b62008c10d8855014f1b642d0402381ae035406980230122029c6d7c6231b5d0bae175860f0c42025404786230c3a36bc4c889410b1210fc26842eb8c1e0eac6e282eb0c3a18844c842eb90aa1b5428f81c1011e00ac00d8db3069204ac0a785250c8a1a7476982eb0fc136ce3368623107636bc36083c12142132c35a48558fd242146d9460f875620fc42a860e90bf09dc2b9460f90a20cd433d809501261a743f08dc1109a217c3ea88710c1e1844815485f812a024428085051a0e216242ac3ff10b215642a5885f0b1e21526e9c84d1b83186c43841779b82205c1da81769b770f0c04780911b75374630e88e89b9f48241a64177811e02440bb88169b9b188c4994dcb85c60b747904dc98fc21d6491b4dc79e120b7c7fa4dc1812637046e381c5038e3d526e3cdc1011e024c76781c31ded371606a80d3012a0f8c0044dbb8b0e09140f84daf8c3a24ca1ffc095012215fc1ff475d8eba1b5486d4d3f8a4a21e61a687638dce1eaa1ffc50f093905de6dd83651e823e240e48ee082e70ffc06a80d30a7e1d8c43c83e30056034c0b881770aaa20dc04780911a7e3edc0b98dae82ef0ebc0bb883687ff21e43b1853f07fe00ac069817101aa0f646e28177076220da6e2c555106e02446e2897503423eda6e2c0950122370e28a840282ef05f40bb88169b77023c0488fa51e8e072477448798ec60ffc01580d302e215541e988c68ec71d8c43c83c91b760cac35986ad018e05f42004dc1811e024c0488eeb1f4e07247a44dbb87fe36e443c48458c3a21126dcc3d3079a22aa67fc4d519fd36c630e8832907720ec30e889c9b5b266c30e886890f30ffc43c81511b8934fe04780911b6121e66d9883e902f023c0488811902e36ea3b1cdad030a05fc0bc853f07fe1d8c6e188108ec70ffc069802b02e221e46d6818502fe05e42a5853f02a2370c3b14879830a05e429f83ff02a221e469f8db9102134fe1ff8179030a36b40bf8dc290f30cbc19a83331a7e21e26d6c02b01a605c46d683ff02a222d419a8db987a6207e33d8dc0902f36e47ac81c71df91d8e33d8335103e205c28283cb06d21d8c3b587d520fe18444194dbb9b763eaa6e2c67b066a37026e1c1a1011e02447d48eed03923d2a6e0c3691b7f1a7436f87ea9b7b0aac2024d438ce2350a6d9c61d118536b604a80910a2a12721ffc3ff102614fe047809102f205fc0df43ff914e00ac069817102a202540488db31b5a1554477867b0d8214fc2a5817902fe100c46988db0a0a1a743f087df064e1d842928dbd02560da443e83c907fd36f619783311a7e21f26d9c3ab1b6536ee7a681c91ddd36e60e181c51da936ce0c28dad9196229c06980d507b236b446588a701a603541ec808f012205cc1e88db19f6e3c940e38f709b5b023c6d683d11b5f3c940e28fd69b5b02441e88fb69b5743e40ab4da780b202ba175c75905d60d42130c26104c619a22e4c067049a17226d2c4d9081a17842324da38bc2118a6d0c10d1af5367e25890950b0235826cec08d09ae1bea6cdc2fd0416464a6ccc0ed01e638326cbc215036d365633e86b89b2708440724d9189d60fe2497cf2b00863dd248fc7790ef61d643d19080922b247c48a8429125d247e2158425123d) (ReplayFast.packedGroup 6 0x1d7c37980a109720aa47e29173049a1b942e8867f084604c47f0851f08911d7e0388f0101d21d7a716c071038238b47794e33840e1fc2716c02501b206da4b3c1cf00e21c7436280d9004a38b40e08f59039e1b1438e89671c5938c623e84cd1fc138b6038806d1f1e04240378fcb03aa1b9433f91b101e200f423a81310a3e38b47f0847d1fc938b603880290032112425c84cd01423c02715c0db01b20f62685c0d9004a3d0238ec1ff0e391d7e01e875e8e3b1c7423a80dd019638ac27f84b90d8a073c077803d00e2342c23e87651e75342e38e847501ba032c71584ff09721b140e780ef007a01c40378d0b1e221d963b28da49a171c7423a80dd019638ac27f84b90d8a073c077803d00e234b437291b11b4a38b479b84c31a1538b606d802705a9342e077803d00e2018469686e30dca46c46d28f391e320bdc6ce471d81ba032c23a8e2b09fe1b140e780ef007a01c406d806f00c2009c26684c71a5a1b8c372871d05aa3e9c1548d0b202e411c83782f11b39342e01e807100de01b4030847d20363e8c8399037021238c238ec0ef00e2036c03080271c5a18f416a871d1c6639ac685906f08fa41ca735d07108fa41da719c2ff05ee40e2716c06f00d60ad238ec07100de01b47ca90191ffe3fac80e808d05f6136438e4e2b8d8a073c077803d1c5a38aa717c5a31a7138b63af872c9c57167c36281cf01de03640388025045207044b38f589c37161469c49678196070471646c580e201ac0e780191d46065473586c512ce03ac70d8d1b89ea356a4b3c5a30b3e01ac0388d1b0582259c69c46c580d601c40368e47039e3a8c36281951cd607ec08481590e1a11d403580711cd6037406584ff1c5638bc021804b1c3613347594e2f897246c403580711b4a38bc70d4e31881638a2717c0cb1c5b00640554da583923692715c4b9236201ac038806d1c8e39ac084806f1d0a036c03080270382389470d84cd098e3acc75d804b081638a416a8e909c53022c12885d09c4b010c6d2c0eb0141357e09889938dfa1c6a4b8c0d9004a074c0db496780d601c40368e4703f604240378e8501b60364030897104521cb48b182d913be0d844b3497181b201c403580250382070c84e47cf83921f3a362c6c50b3e01ac038806d1c8e073c23a80dd005200642d48e6b03f6156427a844921363acc70d804b039203ac114872b096246c475d84bd014116de02180eb0b6d259e4c98eaa8d8b164c3624961a17224b633184708d8b073c03580711d46049436289771d7a181c85446c588ea037406584ff0a660ec42b48589087e11c4287859b12c1197e2ef82f101e63434232800f002a37ea0e7c6c5039e01c4035865f1d423a8a32fc6c500e201ac32f818f1c5d245623a89148cbf073c362892c800f037406c807100da01ac01480250cbe1954351822d217643dc2a1853b000e251a496c96700d611dc496496780d6063c719492d831e38b2362c92d08fa1b140e780711f4e01c40c78f8085a30b44696493b8dc634b2496c071039e1b14829818f1ef51b160e780711f4e073c23c847b031e3df22cec59d0d8a1c520e7c1cf08ea14b6014801908920374065855909fd073e0e7818f0a592236036806b03fe082471b452d80d614b4036888d0a76388c23d8f44911b14b4446847b111a136c037806d00c23d947a284c3099a08247c28edd011a24b46d28f870c7a34c47b7492d81d202340378f6501b60184013918f23260bdc16a8f68911b01ac25c84db00de01b40308e231c52130c718840d1c66177c387878722ee128c2b5856d1e923892369c2c320fd17f6038806d0cc6195c2a1452d88ea14b4014801909ea421a296c475039e01c403680dd019613fc0c78f430412130c7bf84d70a5a132c29584990abe10fc21085fd12ce25c4303869f0da611fa2fec0710ada3d247a8452d80e2037406584ff031e133476c84c31efe00a400c844d076201ac0388e2f01d200ec043806d1e8601bc7b180dd019613fc25c80610ad214cc7018d311eda18f47c08f830bba17f44be41cf88ea24b4210807100de01ac0148019034614b487f8449089a130c0e78f73111a357c7c5488d80d601c482c806f1f72127c2b6893b056e099c13b8529111a37fe3d586e706a1073e23a90ff0a5a01ac7618e2b00d600a400c844909863a9426684b9125a3a9c206806b00da3904104806f1cfe136c0d180d900c200942ef870f0f0e45dc251856b0ada395c6af81b90fb6073c74a8d991bfd3b0e26d84750052006487f8449099a130c037806d00c211ec82f8f9b201a3cac04682090a7603a47618d3120813b0e037900d00da3e6c01480190892130c82f80610c7a418417f8ec31b4943fe03580710a5e38ac7b9847b1ee914b623a8029003214b426584488dbb1b7429150ef844616827afc0ef1ebd433e26d8061041214ec4018d3181e20bc437d8d7b0dc634c2854c3b1130942961288230a1470bdc8d1509d836e397284dc0191ab524fe8f180bc925b00a400c866f0cda1132027c04f05ad245648a892d084e24fa849d21503a13a8675384771d4142463f087592191421e2ac84489ebf07147af508184aa094c2eb507d8d32175c3ef4ff592ee18644bf4ec38f16463c85391930016056275ccec308ee3ae27d7c5b90ae5262e302860713151b4e36987e8922320d411189108fe3)))) (q (q (ReplayFast.packedGroup 6 0x73c67e8e37111a38bc12a88070456382212ac4db00da01ac00c89671ab6342c72284b9098e38d42048e490216070c2b684a3225a06a2115c06d00d607542d4888d1c6e167c0e780eb0392392c03581d500da01bc71d84230bbe136c1158e39049a3d341188e3f05fe18f4726422b80d60754036806f1c76108c2ef84db0e3a01841548e3f0cbe0bc46fd85390a6a077439a833704aa193c33086df04560f9c1b4445981b601b403580270116115616a8e3c87eb162423843ef8a0a148a16bc5051aad0a0602187ce83ab073c38e842303aa0b5c1f783f508ea065403580610a5a12e422a863d08b20a047368e6f1ce2135420685df05fe182a22cc06f00e217e425c804300d639847438e891c2a3a2c6d2840d0bb61bbc37c88650c3a129222ac043021201bc03584551c5a398222ac09700d601841408e631cda366417884d5041201841408043012e021c084806b004a457422c83652362399c05081c11b2e393a140c043010e04240fd80eb050236921fac195021201bc03589671c3a3834707808d09aa0fd43a68e1287eb103426a84750a5a12e4035806f12ce383c06d80271c3e18f42ef8e2105fe37b430a887287df11d41f782d685031bcc8d8916308b20564062845505010fbe261852c85af075438e8195039e0424211847501ba032c037806b00c212dc16b83ef07ea07ec2d384ff0972131c3ca8e831d32386417880f3039238948d884588f2b11d406e80cb09fe131c25c804b0a7607ec084806f00d6056438691b11b4a383c70982f109b614822e8c5430ad1169e0ca82d707ea04242cf85d10812012c2d384b9098e136c037806b00c21e5473e82811c251e560fd810900de01ac07987cf0e9a383a2e8c1fb00de01ac7418e9905e203cc29d84db1af5169e06e802909610fd60358e6908ee1e521f7c42303aa0b5c25b871d032a073c084806f00d601841f783f509aa169c7418e691d323aa417881fb01e625b22d3c06b08ee39bc23b806b1d3a11dc084806f00d6169c74082f30a7614822d3c0f303f60424035806105e245741b28eae87eb01ac40043ef8846075416b84b70e3a06540e7810901b601bc0358061004e0fbc7368e871d6a3a6c0fd8409009603cc17884591c520b5474943ef8e3a0fbc1fa452183f603cc6bd43ef87de0e6c71543f58846103426a871d0ffe075416b84b7032a073c23a80dd019601ac1fa85a709fe12e4268898b0b1a16042c4804b08ee3d24727881d0a4210a441487950ba2155429d88208ba307ec0ea81cf021211d4037806b00c215a441a85331c061a7c0ac882d0fbe1c3433b91b10ba236948408e0e8b4f1ffc2d185a70ab2245435a498b80de01ac0308e831cd20a0470c491580d619b468c84d112290fd626a810900de01ac1fa8e2f1a063424687874d841214ec07982f11af50fd626a847501ba032c03584ff099e0fd43ca81fb13161d340798e9c931701bc0358e9d05e23a223cac06b1cdd1d3626a853b1af50fd606d80d900de01ac23b874d1d0639a474c86b50bbe07ec07982f107ea1e5439a47ff81b603648e4800885af03740358029011a1ffc85d82d68fff262c046806b0ffe131c400ceb508ee3b023ffc80708ea0374065806b09fe1ffc2ac8e2f1002109468c498b810e01ac70c84771c3d201e043808b01b601ac013880710e70b5470848078112023403580191a16356c2638e5e88b31c3492c845902b112de0ea871d0846073c035863d1d7201bc03885f9076201ac084806f00c20aa41d2849710e63a2475b8e790bc21024025824d100e12dc6fa487380d611dc4c588731ce91d3669084771a31075638e8195084611e423d874d03aa259c7f144578dc6453c36241d58e9a108c23d871d032a01bc7e6874d0846073c01e871d0212075423d819500c23c14074845705523f1a0eac74d0e3a065421181cf03aa03a40788ef883ab06540ea847b1fa9075623d81d505e21bac8ac83211e0a04240ea86e3229e277c23d802705be3f7c1698fd08e9b108c0e7803d02121b14077874c9c5b369437991630d89385626e84d5204135f6043808d1e25344e2b584a292e3147c2b44457810e093422b917308aa35f222bc24d010e03a48b986e3229e44dc2e4815908ae030405e46dd8d3e141436e475f873622da38ec42300d61c743af8ea08e3b073c035806d0ebe3904084806f1cfe344c0d1842300c2259c70a80430e3a12e426184cb1d4a135420682811cca38c43868e2d0402395c4b88f8a9c6301bc0358e7f01b601840138e2905aa3a32716c75f00d6073c0368e410846174e084867e8503010c043810903f6369407586f30dde458c2e986fb0502055a38ec47501ba032c27f85a90e39259e00c87548ebf108c23a80dd019601c423d875f01d203bc7d38f2b1fb613342d484fe8ebf073c01e8d2d084611ec0e7803d08ea037406d80cb00e201bc0368061004e1b947d3900d1f361c742d4810909fe130c82f840d1c520b54816471d80d6073c092806d03311b16104867f8a760562211c0710d8a19fc7d386c5039e01c433f8423007a11d406e80d9019600942d484ff0972133479380e91a5a1b948d880a10382071c0db8fb88cff0654211c6c5039e01c438e8fd912ce3f4c2118071019600640578e311fc9108e038806d1f1e04240378fcb007a11d4030802900323c0404380e91c5a) (ReplayFast.packedGroup 6 0x19ec7894ec18c423b0281bca4d0c3a2d4a80ec59101453dfe2c88f7e9acf359c1a6478380e21e0a80dc90d01f9405e07084fe8f2b0e943ca45178a2e19a27f5ca410c3a2c727f2c5831ab93f8e1d8846e9fc310c485c4fdf832a45b27eac58d1ab93f4e21290b49fa30e6c8734e6b8cf639aa7e6cfcd0c46186c5344fcd971e3f2e30e8a5a9cd743a41f74c7f98fe188c30d8abc98ff31fc30e8aa4992f325c73540f783de07cc07b80ae9f03007c01a844885af0b5c7be4d718cda16e46b84f7d9f02186c30e8aa899273df46494fc784f2125a788cf1119d53f163b0827f124b0cc433d8366908f2494013861d108d3ee61fb85f88aef162c0a085771b4e07ca7d3c14108e13e8e2c9859116693e86048808f03e5385670a84d09f2b138484a4f8f86060b523f9c1310fe608a27c3c41309613e1614f846e9cdb152c6634c9d9cda32727c1c691052a16e42fb4f8195a6188c6474f7f8b2630ca3fec7fd0d713df630e861b15553dee2fd85f709d60fda7bbc43b1bad3dce20984b49ee301540554c939926188c56d4f6f8c422a3a7b6c5bd21713da62c88e129ecb1a442e086689ec7166c2c88cce9eb305044b04f438b3633227a0c5bd04e215ca484c69d04ce242279dc68f0cd137461118dd08db71b6c34d4f399cc227da79bc503198d3c66569862119c93c4e19887d521bd3c4630e8ad49e0b186430e8ace9b07088c6c14e8d8c323a32780c0f7015521e643c85288bc7117430285e30d393be6133842112d9178e3f386cd0bc53a7630c8e9c9dcb0cc434285d69d8718845284d198b6a18a468c4d35985e18745424cb7892e15cc2218d3495732ae47618621196d3b0e30e8ab995723b0630c8abc940b26ac30e8a049347268c30e89c89d7b1a441c34d878a06361c8644eb9947e187458a4eb7936a28de30c8eb6936b26d451b4e299c52421275bc62113713a8619892169d3b18745454e998c3226d630e89b49d2b1aec73c4e8d8c3a2b8a744ce611cfb39d4528862116a518be196862e9cf31a341ce846e9ceb186430e8a4c948b291430e8b30942b285430e89ae9ce3186c4d64e6f86620d2a736c61b0c3a2aca64bc61d0c36290a558ce6d192e188430f8ab0992f2b843118c96941f188c5074c9d95d2188c64e4e6d8c36186430e8aac9cd72944734c623164d399e02b80ac9837186c60d4e6389be45d2730c12b1b17191c6c54e57804202b26c1c3d11b0526fe30d89be9c9f04ac3238e1e9c8336942584e3989c212c2592cb250c362d4a293d0d50a4d38c621590b49c5b106427384b09c57009c48e4e2986621d9a712c1d1069a0cc45b24e2187560aca70fc9090d39386609c80369c2b13b484a4e138b263302699c589088234ca708c2231c1f0f2c6c74929804e24a2478c02711e138361118e0387a2363a492c027124937fe018803305aa038c84a4da381be03846d14dfb861a37ce10a83de9bdb145c01b4deba4a61a726f3c68107a21ae26eec67b0d35373e2da867720f9372e86587c69b8f0f343f190c30f8d370687087e29b4b107c20990b89b470b5401a90948f130cc43c490c89b37433435c4d998872375a6cbc42121710476109811d0371362e34e88358fc21d6419388349b0f1d8c2924d838eb643226bbc5b91aed36066ff85249aef1a242fa4c9f8b22164c64f490992121f826bac5190cd135960b185429ac71eac37b83e89997166c6654d2199e216446754d0f8a06343a68ec6191889342e2818d0a9a3311742f14d178b6a18a430b4d0f8256342e33c90ea8f4b1e9486d4d09a1224212681c3310256373a67ecf710d6e3dda67dc20d01c92fde33a8d1693bf0f348e64881804e22024c5c12b12d9260e013881892db37fc2944917804e245a4b3c48b0bf124561068248911b2d2430c8b4c90e719f4314886587a6481491986b8906b4354292482d8c322c423e6c0eb0f990a060758280900f372c6e3480180ce366a3ffc20919f5060617e818088b319e422c47cf840a37aa38cc4dd1b45069e08681a68e2f0be438c471181e61c5a26cc4d90e211c3e034870e8e1700ec3854795878a35923b9c0431b491d961e08d628e0f0c4c6c542d980ca0b6236bc0e90e0d067e04486a3011a360c8588d81011635dc92a8d75033e361c32e86550dad0b0635181bd0066441c0709095042a0022003c06b00e2001c160474d8c463702399c13f1bb91c76044808b1a391b5e2f085ff10cd197e34489828c9f2fdc143460b8d220e1c2d3c6650bf514f633383868a7303ec058410185ba040229acbf70dad14b61288de6896f016c0a744598a0614f222acb1b18ae04ac500425580760952211d11702b50ea628784a0866f170401b42d188221f1212ac0e90ee508b61d4846e8457095c14d41d58bc237ca0e7c0dd019613fa013c1d5084601b4035802708f211dc72540278e3a08ac0ca806d00d6075421181cf08ea037406d80cb00de0184013822d1c7638dc22c8e4509fe259c25c84c31c12392402184d5081a369437786f9094615ac7a48e350e660bdc22a422d88f601b40ca822d1f2211d4036896701ba032c27f84b908f600f407787651dc908b60368fa08457075421181cf045611ec2d4822d03fe01b47c8422d88f616a40368f9108f611e4036822d1f4201b44b38ee4845b03bc01e859f03920b42115c5a900da01ac0ea822d0846)) (q (ReplayFast.packedGroup 6 0x96c11f8133037e066c64e90d30dc21f845ab83d11f990ad61e186c11a7237c20d8d1350dc9059e00c849705520a74194832b2172195c332911f00323f1c19680af092e0aa414e82ab06520cac85c85bb0cba099c7b692511bae35140e0866d07b6016469c823f036204cc0eb825d1c8218e40bc816720ae1adc7eb8f251d3e41347db84bd1ebd06c611f81bf033215446b64059a122461200cc0590d7e105432084f103621f5c31c8291005200620f8c5ef0cd106c633680590d7e10543aa858703e21aa432090b31a8a006402e8449006a16ec1a3866922b617bc014c18f031a0ae200cc0590eaa08fc27e8019216610840df802901be0ad2014c23f03623df200cc019005211220d8c1bf012206c40df441580b20cac1968da7230e45041948587216610841cd90512316112401785bb1b4a15cc1559189082a3df28c4c23f2311462e11f801b00a601748c4c199037e05940d890f0a30f161c33681f0a28301648598d450cda450413c85cf04e20aac14e84491ab20d1c02784110cd2456c8c0c63d0bf1456e2a88694a2830cb46d3832900b2108433685730cba199432b88e50036006402e823f037e3df40d8c1b109e203927becc9d21a60b5e3f082d718fd0ad68ad90f080b3016415a8d4523021f5c6f886a50cda15cc332865711ca014c1cd82ba856b0ad402c47d79f5e16e414a918304f21eea15acd4523020ca4195866d0ae61974332865711ca014c02e839b027b15a40b48d4b220a066202cc13d1efa0164133915b230901663368faf0ae6197433286570b7a23946f8805900a6017435782b503ea0a6c11d87d684830f0c3608c31019a090407d9140827b351409e82670b9e35648809185993a434c8a987e117b21d6491b8c96827b0cb46d383291a8a19b47d785730cba199432b85bd11ca0a6c02982b7027a440427084fe827b405c09e518184f246028c1c6910bf54606224917f8822353a7bec5831ef904f60ca813ca2fb220449480271c5222b28bdc50f0a2643c28bcc58b02823e827b1c6650cae447a650c66d0fb532267b18ca119c112ce06787d683e31afc11f8d39198a07c48a086a30266322407084b3001145be2de8572a2db058c09142559e4a095474f4d9ba1e2036401b45178d26145a6b9c33d1ae512761e68d9b246d105602e81d70892105424e4ff99ff23cac171902ca2d72a3c541c61b15050a168fa8284a2c30b741f4515f886e14442384bd98c4618745ec5153a1a61f843ac8fed246e408e525859114913fb653e861b14e137f63118dfc9aeb0b743e34c238c4618746114c038d1e35d24b6ca7f1522294c1e68333239a25b47f6875a969f300c5a78dcb19e13fb60cd812522a5254681189511fd9415e82486b720ad201e40390251e2e0b9c7f7513d812a44f28adcd452202455e2708e408bfb198c32b85bd1a9e150c0b985fca2ab1abc3204f959b4a3e528a9c21b037d45461e883cd14a945361e683baa29329b49028a5696af1dac3ac8af5240a48dc5764af595ea38a45ab50d58bf243541915143a4a6434a870c1b321c13ee686a8fb8a2831ad491f81f0a02f033480b4df1986237c43204eef9be230c2663c05f217104f600e813d1ddd322610a90f08ea7331c6448cd8800f001c0f881f501221d4c08b91ed00ba002489ec413006d3df664985911ef944ee08481588ea700d401886a321e21d4c07090bba1760022736cb470b222d3a5fdcf631cda164c6704ad5968e2b545fd8dcb19d51d6e3ad834aa2730c5431c4a758b2629d25f2cbe5157d351e3408d469acb14ec6d045fd8cae198c6b285fca2670f341f5512d96ea16445bb512b84ba13fa2fec5fd006d444628e90918b06440425084b10366097279bd0911e6e32ba3a0ce6f0e82351a7cec4e1096530c67ce864097cb30c45f28cbd1666372e1618dca8d731a743ef908b22321ae48884b7f8d2234c43344b6b96d62dfa5acc3cd16b144a633a869d0fbe422c7de9118a24f104487451258a1e4402891c6931ae944862b9866506ad43a619f8341006d34c61a18d30a0a301bc06d90e88eab01643aa4fbd8a2a44027cec4e509fd34c61a2803682cf3ef4817900f20a2059c7ce4bc180ce34c2322c6450a452dfe5e083d316fd32862c98cc6993f327c650511f87060e1c10b83de9bfb37f45ec511d835e0392117c1af026608bc0df511b81ca06bc0df50f78d2614641a286688d731ae41e990f6a233446435c4d398b0e34e288ccde7079a2d8c2c88b60a22b300c2c88bfaa1cf1a4c873511382d20e027bfc13f06bd353e6a7856896bf0f345af4ca9879a0ee2650cca10b3632a261acf7f1869312e826856d1f6d2dae1e883cd16d505be0b78d4c8ff3310c2c88c4a8e031c043fc511196e6166c5ba510d8232046c334510b8b1606540fa510584220f7a881c1f1031607ca880c5830931372e91b83cd1b9543fe199833116c543de7bf8bb8a1d723742c988d4987b37243f14c35987a166c61a50e980da03641ef8380a1c3147425050d58d1e17da866c2670561432e20883fa9913126c64450a987421ee284ec3d107d1426e2828503186542462828509194d0cde2df83369ecb3d9401b5087886611c283ec6c1243941de1378275006d41c61d587b89fa31a4c7e850618c3a313267acae30c3a33d2829c6f90ddd2ba6310861915d1411e30c8ba69e27) (q (ReplayFast.packedGroup 6 0x157449e46b987361a94305806f00da0e041e4806b05720c64299885b0d7218844bb46b9920638ac6b1853e8d4b01bc03686650cae0e1a305c06f00d60cac15c45fd8666175a207c40f0bfa17bc4c286790d3a1f7c3d68027123a157449e84590bbe25f430588b700de01c42fc86270dc20f4c46e460b80e201bc036839b0c15103e013891d0bfa17bc4c2867900da1a643ef87ad0aba24f42818459081e1d7c7cd440f8d4a009c48e855d127a17bc4c286990fbe201403680611f360e940ca818f2102224c7c88f451e2603bc01e8129081e3c82352c06d00d6392a2fec06f00da3e4c2f789850cf20e6c1d288b711260cc46df836a8bdf159c7154577866a0f2c1b3453f929a42e4210843b216a24f2295c26105a913261e28f7e888b0f0485444378b064382200c06522b90ede0448736871707ec89d435d8e761ba4696800501790ad60448da084cb13d4258425da1723d04218425582560742121c05d089108ee08191f88467090c34d422f9ace44ca0fac5b910bd001e0038019878a09dc89085730cca063c1ae4007803213d400341f3811e025426841af8d220a540b68386834f0e1414f838a827b34c4891400780321634003843f1eb1001e4238007003242e412085690b76375c46c85fc800f006400384350b72090484f85fd0ad104be0b08386800f00647a09251000e16342b981af0122025424f8267047604bc092883b0cea387a097c12f0736024404781bf01a603541ef85690a7e064c09e86932226199c14a909f0a8504be06980d507be0254047809102e606fc2b48195032607042998267046619d486986270d6e1f7c67e8fb71f323a7c8148f250ec209540d383b701d200ec3a182c3025e0d9a0d7c01904823d0421a80370ae6001c33681f3035e14740d984c31a0d06be2b484c30d5e099c21081af099a04cc11781bf09da13dc072819503260ca415c83130c8106be35486af03b206bc08f912309da13dc07283290c82189c1198be512da1fe45a7859115a907ce00c82411e8210d401b81330b1a07d428e81b31a0e13240f941f583ea15a212dc6590cb6048a0fac01904823d0421a8037026615cc003866d0a32058c7ca81f5073634c46a59123024648346f941f5806e146409982670b1a0f6c00484cd03e607d40cd811f043619a4339825d0d3a1f843f586f70466096c5ab425d8ff2111488a425b8d6e0faa122c43f217109062218fc6800f163433683c30d82425c35a90b9099a08f400341cf8d220a547bd40f581ea02ba0b3c5bb086e42e207bc3c3048a1ee206ec4970ae616ec22440199e82006406e825d02ce375c21b80f70d7e190431a863709fa346c72081ce8477228c43b88ef1226372c4d041cf8a5614bc2d49091037e37f40488f49223903de00c81671bae10dc12e8f410a5642440b3823b0c6a390431b86271bae0064297852b0cda03742c58241086e16e412e8f4101ee1abc3548c31039e356c39c80c9006e096c0df40f78b72162c336917901ee37cc0048d9b04b7047c3348d710ce61a3c35c8c9c8477059c6eb80190a5e14ac33680dd0b1609047a08faf04ce10dc2dc825d0c821a9435781cf1ab645e407b81f5006e066c10d9111023e152c15a8d710ce6322434e87eb0dee1f841328b5682cf037411d86bf003219b42c581670c82189c64e86e10bde3d7a11dc0dd1e8208ec3578df0847719b400c858b01ba45e44238df10d4a0974841823b092e42e423886650cae04e412d423b81ba006421b866d0b16059c6f886a504ba356c29781f50436064c2a5910b04760ae415d912b00de099c2e79111056a19cc2008c9c888b277c73644018d3a1fac37b8c3504cb454c8998bd884bb11147e3416787861b046a48241048a13c489c840081bb00642ac80dd1bae0064297852b02ce3ebc154829d055609c4133832d1b4e111421b85b904ba3dec32d869122fa09940e9817f024600dc1ff8db3129509960df8d6d033109762a5801884671b84894912d07a62bd20b3c0dd1f5e0aac15481a30032162c65040dda2ca059c06e85bd04e20a341a1826481bb0cac19481670aee0064297832b0652059c2bb80dd065a369c00c8445086e0974015802509e208cc88d4f5f984645aa12ec25d1c8237f62d481bf224a02446cd4577892e42e414e82a91ec503760b39165065a006427f8445086e0ca419580d701ba038469883df0aee10dc222825d0736058469cc381053a15cc5fdc6650cae0e122bbc5bd04e20a3413241678032156400c858b1eb20064295832d0cda0064195816704f209c415582a9034610dc2e7854b0d2a050405783190cd242441a3811f037e086c61a914317f50ad68bc8577006e420c86241678032156419583290ae616f414d8663065a125c6d38019088a10dc18c8141212201640df819b193a19d486987df0fd6422c37b816722320fa41e68dfd22a1059e86987e10ed6308c8a44059832a064c15b40198cda351400c8f6d1f8e375c24b90b90cca195c2dd816700b20ad435f864109e218e489c91708bdf0f3420acbd91fd90ad600c8dd702ce37c435786ad0cda35147b68fc7092e42e42dd80590cba0ad432b86650736414420a8133006e02440479102882b0e6c82886af0d5a03dc7d0825b02c206bc1c3838505220f7a02cc65d056a195c332826700b21afc320862709e2346c31c80d501b6) (ReplayFast.packedGroup 6 0x385c7568e591d1e13541d288a3066209ac133875b0f821d0407582ef1ac909ae1d2826b1ce5391e72386911bf9391e4638e2b0046244a715c3d11d3d37f614a85fb0cca0e0a165c0930122394c71e870f05961f3a213cdfd1c56109c4d04aad876a3aaa213c0951d76265c55684f509f224d471d892b084e3aca715c6890762435a6fecdfd1c820ec47154e41934218644cb4e3b805e006c49a844f09360ffc4ba4aad9312024472e8095155a164c4ba8dc312bd38ae86b80d701aa00b434686390536388675f85dd1d0937f64ce83b11d4535de0498e91012a3aec75f8615134235dc4cd492d8b1210fc4968d3c9be3146c24c46d7a4961b5a129c10904120562126c24d04a60d2a143c24d050d377e33d91c31cdd0fce1f9875e98530cac6144dcba3621dca6dfc3f300f534162668d04996716bc77242338cf608ca519ca33025632ca6d3c32905220ae26d0c6370475366e8068f9b06ca413a6b9c3a120f904f609e803695572aac8b9409f8392010c075809f0c461dca3f9c10903f61fca07ac04d01e9359e02b8d5a882742ec209800896af0f4c19a83b8969f359c5a78b569ae3131c02a8d5a9ad7162c23847ed871e1fb26b3c1c916ad2ef682585df20090a2617e828896f72ef41e98b7a9ac703a403b4d1b861e0b5267ec4e307f133e61ca82950565328661a901f20e6178483c4c35986a40642ed9020986b177c2ee907497cb2f940e381c31dfd2f9677881c91f59234e5f28ed890fb234c095887c97cb3d740e28f5096af3bec0e18eec969f071c7d44af587a62042135c99710ee09ac451445b80d2116c37d4ad5821a0562556c56d1d752aae947831e9553121c1684aa5881a13542304a5b89c23e1a1ddc3350775261604580891dd525fe01a8033068e1d1a4bed00906ca412a4bbc9770bbe3fec2e5906292ef3fa42e5901092db139c20c80fc802b3434230800f801e0054118494785de398a1b5c06500ce0daa48ec3ab20f90e4e48e8ab3128e2a9c33c8393148625b454986070c0a2ab45578dd70b723ebc1338ea114b6073c0b387d692db251c55385630b262aaa11ec23d078641c24a6c84d1a62439a4a3c5530726290c48e8ab31526181c5568605155e19d47d782671bae3a8452d854b0fad24761d8891c927b18d42fb491d923a1594555491d8d7611bc3458593154d0e4e1c98ab30d760e4c559884b155a0e9c2378689155e180c2b38a9290970e9c13b884b06ae1abc3f7c7ef0ae5212e332857287270e4c52d884b155e18043028aad152609dc8508573084210ec332891d1549105e1d28416923b42143f083270a5204941d2835a909707d455686071526158c55585930aa62a9a1c9c84b15661a341c9484b867a0e3c48e884b155d24760fa8ab087270e4c86b484d8b7e119c2fd484b9096213433b86010c0a2ab4549827706ae0d6c2b984971e821acc09284310876045c552882923822aa220bc2771e8242842b9835b082e017409a80369237052c6b548dd9c721262414c6630941206e3518fe4903319c46b94803846a0f5c05d47f984ce1ee619586c11f5e19042728639062638821c6c38d21b11ece7aa90d283cb15b47d941e383ca078a052c40d09aa01a404682010e06496403c91a52362128c92081a101491e06031910e836300f408581c301de06a40d880768ebf1354206845e8e6f042c0fc81a88e3308243d942d98ee633e416c43a98afe0ea2380c75d03a1175e0788076825b19e4849406190be0182094c267056d01862eb888700c2049433a909311a901862eb88870e0223e486987eb0dee009c48c8803081e01c4037806d00d601842ae89371b1604a409685970b2a1cdc1f586e107d2089417a8d7b2326463c8ec80771c761c647234737923623e2380c5d7110e009c48c87b90aba24dc8698d8b0fc21fe43b588210e02160c11e87808e03066c38088b3240a2352380c0d900da01ac0128397033208f40db45d7881e1cdc380840e8a7f14fc207875f0bae1a2c38045d78bae256a3afc75f0a7e103c29987368ebf103c2998701804e159c3af453f8c1614fc20788930b2623e229fc53f081e009c3dc85530e0114fe207853f0afe160c2c086730d3a1fa436c87e1064e43bc0138657103a206440d8553104242d4210842b217220a229fc67311ba1a743f0876b004e1964250819b0a7e217c48e88d50aa6233248ec3cb1009217e2c9840e8a7f103c339869d0fc21dac01385930a7e1a4c42f880511a914fe29f88b290bf1a4c42f40a7814e1fa248dc3cd21d5237646e888092070cd46ef48dd881e164c2a98886916f0e6c1c048938aa623c242fc3cd11a9216e09590c8900b0ccc1dd47f98256157449b47b9881e164c2c889468ebf164c48c460b8756182a39bc59312b51c062c8891a8bdf04ac29445d78aa624a229fc5531159103e013891d081e154c4a6440f80de01ac20785d71125103e7fa853f12fa103c2f7898500e201bc2dc85f92306189c45b83310e020d943704701881e1cdc1d589031bce1c0485b473780e201bc35cc53b201114fe2f789850d7222dc29f875f11260cc4013891d0e6e373c4bf475f80de01ac2ebc3a5056e09dc7fa453f8bde2614037806b0c0225dc29f889304ee0e9415b453f8d7222dc2f789850c0a247430089770e6e14cc33c83310d3a1f843ef83270a7e16b42eb47378a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a0a8c61b1269026e49a861b1341026604d839906e60354069802d0536008c1ec809911de232c47183a705962ef204cc37300460e6404c891302a2242a04cc39906e60f942ab8151074a03541b98399005a0a6c04c8073056e09dc720415181aa034c1ec802d0536035c04a809301220e9c6dc85a70d7611bc3128639194205442b682c910b1155e06a80d307ca0f641cc809911820f2c2ab88690586266a1ccc37307320e9c77e4557811e024c78b803b01d20254049903319fe40c2225c65b0cca17d21ccc37303ea39021b9c09906e621dc04c8dcd06e70ec474a837307320354069809107c2112c46588ab07a63eda225ce95073205cc03985570d12112a2abc39901aa034c74a83e106e601cc016809105360ae415b831904ce155c2d382cb879a0b2a2d3cfbf0bbe3ed22abc557112d0dce1cc807307620dcc74a817308961a2c31288fd0b3624021b9c399076201cc1b98e9502e6112c34586251116166c448437380e63a5406a83990762035c04a8093005a05cc22586890c4a0a6c31c82b9056e0c64133855702a230d41b987c10ada22d22abc8e311820f343e0444b81a60324047802b0036024423785650abe1ab4357910304923d1a117c333045d0e661cc80228593236c161896e82a305442ee85db1ffd05ee05d817782f60e020a8d0390bbe400204cc09901373a546ea40998132026c0a8817705563eba0bbc32b0aae3ebc15485cb118e38ac48941518aae026404d817701ae035431c844b02a235da0bbc2ab055e0cac2b9865721ae035406983d9005a0a6c463891311de26741e58bbc814b3bcc469409b8aae026404a808f010a024c048802302ee17ec40488c71342244c0b988ef0b4e0f2c72c8e8f1c2e3ab474b8e43058e0b0c16480ed09aa1034100810d014a0774897849b228e026c0d445fb8132035c06a85cb0c721aec320444b81aa035c31c802d0536112c71045cb8d7606aa0a8c1510896266a2d3c09301223a445568e5c8897177c22541ab8b721a242fd8f851f5d05de6ea817703560f342d385cb10961c5c41d82670e1e277a38bc08f0126201a387c681079a025413382ad05421d04825904d177a228a2e5c08f0126230c1618f17204a0b9c7f782ad2051169e0bb81ab0d760f342d386251fc5169e04a809110b20ec462541ab8d7605dc45380d5005a0ec4237868907a20a6c5de88e282ef008c422890e813302640d581771c81155e06a80d300460f62230c65b0b4d05de35d80d701aa034c047802f003600b404883b1010611bc0c98689030606342af81bf07c60a6c31c844d00461904155817708c220bc4718af5118111863018977115e233c1e588f282ef023c04881bf117a20ac0bb88e0884f3b2c2e58ed6813302640d5c1ab1d2a188443b41ab9d2a265a04cc099084e06ac225444f81aa035c31c444b81aa00b414d80d30126024473d8e5107c63a040118373876a232c165c3d1114d06ae2ef898d0bbe18644cd415182e60354016829b01ae024c31c815103560b2c2ef88c107a6238a165ce7b0c2a3a2a0d5ce8f0c2a3ac20a8c0d5005a0a6c04a8ead1c923a1c61a83651181026606a80d30132054434883e282a306ac0a88099084e035406982cb0cc6150c1f18e950a76257a165c5fb01320354069829507c509ae0e282288357026404a8093012206ac7298e931c7a15b416541ab8356026416580d3005609ac1b981710aaa16442a8898886e702541b98ea484d70264165842701a600ac135849b089605c4348837321ae2682225c44b0597035406983e3012a0244348837306fa460c331840321ae25d2135c427081a135404c85d901a600ac13582cb09461e648c791e308ca1184299847702e20d841be852d1d050b2e20684d50bb2034c0158091089605c4165873f0f1e118423b856d1cb5112e20684d50bb2035406980910a6611943c68a9905960f8a135c427081a135404c85d901a600ac048826b089611d4230878d15320b2c2a98170889715ac04c85d9084e034c017802b00360244225844d089e1e3454c82cb0a9605c2227c40d09aa176423284f51b650b2e1b0837d0a5a15b4728426b881a1354017801b09461e648c7846108ea11341ff855f12e906ae21381ab05f60bbc726863d1c7d06ae04a8e49081a024471a84db0ada023c704808504d612a425184b9097a06ac71d8e4484d7081426d80690f3601e48a387031bde03ac711818b1c6d06ae04a8e49011e3824017801b097212f4722844b0ab6113a04cc42700d202540478085005e006c049809104d63bf40c28e471a020b2c71a8e091c7a39242b684db081a026425184b9097a3914248844a81330be42b683b50f3a1e6c03c8749228e1c0c3e781ab0132004438b42cb9dfa061472382070bb20254017801b0126024426d853b0596397c74983b505f21c3c2328463081211d475a844d07fe155c2a4894a8e1f02540498e93011e387426d8069010a1e1c8c791a5232635e40768e7705523a6a165c5d9011e02443878787226a0b2c7258e0b076a04343e742cb8e1e1e2c853853b01260244729810d1bd20f4c1654e4b8bb21c3c8c784db040e01a4042809105f2228c8c980ed1caa0a8c8c04e478bb202540488ead1cb2390c451c201021a14ec387878b214e0562135ce470736391c21388c70d0202540478085012602441d5891307a2) (ReplayFast.packedGroup 6 0x166638d91e304a20d94141454d81e217847a688908a630094015801501ce47e2295c5ed0be619a2211c0ff1c0e11ec03e4419804a00ac07f8258879f0f3c20c8edf05ea109a20cc4e505da00940158031002a039416a88c71d9d07c62f581f0879f3b3417b8ecf05da00c416a428985fe14ec2f088ae80eb07ec08380031afe06dc03a4265861247e20cbc36508460a22066c80d1c0d00560668ed1002a212470340cd819a005470388070632065c1594015802a3b720c0c041229500560668ecd002a03bc764820f041a08447628ec71daa0d943c281810e26429c0028a990dd222d42ec8288802b09940668ecd03ee0f3c76c85df08f6005417e8ed50cfe43e403e43cf879e3b6c04680cd1d9a09940fb87cb1dbe10646d491731a5a3b5c7658005213e176411882f724c23b3a20cc0cd1d9a019c0fb86e3083236721e7c48b079d1066178863d1da10f3e20c80cd1d9a038406f8d271a4a114419190ab0bb20c7c76b804108fa01dc371913721463b3c85885150a550c7e2618e2c84cb038426d84d71db23b6c20c831f08ea11f476b84c304ca405a18fc0b909b63b6418f86e309ae3b6c20c8077007201042458ed70646130c2a69016863f44dc06280cd1d9a0c7c2ec90a3017a3b3c12583ce89d3122c19143cf81be0b5218fc4d71db603f62458450819b109c06680f181e603c44228ec8819b037c76982a7053e381c76586130dd6456407e8ed5019a3b141078ec9020213a2066ced3054e03f476a82f31c0e184c375915923b2018c3a1829f1d96234c022914f019a1a8476f8ec9041a0f3c6bf831f0d8a0b7476c85311d9d03f6469914f0e8607dc10b82150cfe3b146bf8ed9019a056476f80fd0e0d0f3e0fb820f041a08443c28ec51d8e35fc76a83cf0796056404481ad0b32464a33fc1f7042e08547628d7f0cfd234e371861311a5233e17a83248c273b74213874301c2037c0788ce900fa45cc76b847b1d963b6411585f10c263b7c2a080cd1d891d0e3fa8742916b01ec23e847b1dae427c76c47439d961d0c2134785841e083445a47438f0a381c01f836101e234b4371914f11b63b4c1bb8ec50e86233a46dc217042a22d645a8ec48c1314ec23140cd8c1208440668ec891a71e1470346098f0a182404488cf9d8e08343508ec88c13381c76a83010d423b241068ec709be233c01f8ecb053a18240788ed0919f137c180806503ee452c078842785463b42066c78509be0854763808903ee038470380ef084e033476e48b58af23b1a388ce071daa0f9c17980ef0fea3b2c55582dd09d313a476746a19c0e03bc76a82a31da21c443a887f523b245cc76542a385463b4a304c08903ee22d494144279aca233c76c40cd81c2033406f80d91c0e02dc17d830105ea3b3c76a8ed104be376410b82151d923b147638d7f053a3b2c01f8d2d0e861b8c3758361229e1a8414d87090d8a17642998ed90c263b5c213847d0c11233e04482b5250614cc02086131dad1f2e03182ff0bba1b2611884e78df6001449d428b80e202640728d8505da0c441838ecf1d9a3b44128828b017a03c439f86c90f9618542738eda81fb03f42f888ce81fb14cc01a80fd119f14ec76c40fd89d603f2463c2ef1183041476848bd842e05c245ac03f112d193e23d85df0c9d1e161538ed28af715ec0ad428b8132177c2ee8ed90f0a3b7a008c20700ca0d9445a919323a6478c008828a916b002c0068f08915f0a2c88b8de883fb07ec0fe8ec506fa3b52190c2ef064122ae8798076914f3b4c8688ed48eeb0bbc16e877515552166299853b10b1228e1f88ed2912f3b4c14f8eca9123201c765488b802202f20dbc1c1036d0be604582f9232505f60be8ed2910710642ba474780de349c69291731a5a3b2c01c8257008200dc3a38ed690ef3b4c1bb8ec490d305fc762485982e23b12424c2af1da521160c98e0686430b74190474b85f60b343a58632905f406c76c437186e23b4a408c08b2149203e6b48ec6901b065c76948098986296a3dac2f10462092c12882d31d9d139e27380710bba3614767825121461ed489b82dd0dc63b2c71684c31dae33a47038807855a3b4a3fac29f1da51f3e0c28ed28edb1db440247c1865a03fc15d479d8f0e18843c6c78d16f20f4c5dd478d87a20f345b240d796f60f4406b4787a2a2295c1e98a6c8e9b08ac15d474996ee0f4c5dc422781de089a3a0c61f15651c5e4088717169e3d5a38bc3e7169e3daa387c0f30e7917ee2048d6e8b9701740a745a78402429c8a3866102b21fd40d44561842a048a22fc01308bd155e1e683d116c50e661e88b5881af0f345b340998aae026434b8399000e035c0a885610c0a36b47d7826704ee20ec2d3880d1c9e21422d3cdb10c3a393c4a0456190921874493450d8a1a3cea24fc14b093d155e04c85570c0e158430c89268ac3155c279861f0c3224ca2abc8630c3a26422a7c2950571127e1e2858b1f410e9e1c88d40873313cc06b43738ab20922165d085218641fa0c8c38d00450256448880f1106227424d8095011e02440c882cb1f62072477a42cb812a023c04881911ea505462c4843f03e5035e6d7874d0725026e3608d42813302644d0809b01ae0b242c0815085930254048849e81af26242c889748133035c01780990ace15541fb409b8132035c017809b0a9e15841fb409b89ea)) (q (ReplayFast.packedGroup 6 0x48423080cd06c21a441c382a91d9605f6143803f115503367698025019a036c00a83f0819b2034703806f1d9a01b40908ec51c663b52012c0251dbe02644068015032e3b340be916701ca3b3c06683070116428c76a91e309be20020cbc099101a381c00a8df9035a3b6414e8ecb0242065a0d6c30501320af20cbc80d1c0e11ec01f84d3001a005403b86e32262118c304887710b105f617f880d1c0e134c0be819509c63b620cac47b0a6905f640681211c0d009604c8015004905760ff820910d23b2203ac1fd04360d8476880f1001a00541b88ed507ce0574769837706f20dbc762874700ea36aa0aeced51d9e024476383b51196055e1cd80ba824303bc76481951da5033670380ef1d9203c476880e701c60c2418283031dbe3b3476785dd21461cfc3c781211db2033420684091db63b5c26185a9092213fa090ce0701de3b240be8ec501e23b441828ecd060e3b541b283091dbe17741818ecf214644dc371873b214e02d40cb81570a66000c03d847508fa0b4476b40cd88f635ba05cc1ff1b3900960828264801f1fc4766400d801a3b6426d800f1d9a00940788426804b02e4763802502420d846888ecf01160332090c00f1d9a009418887cf1d8a08240068ed90a760f3c083812123a6022c92a8ece8243003476c8531024100960078ecd001a3b64012802b002a05740d680e701e23b44132830502433b7c09085db1db906b676a800d1db2041c3e78ec502ba1c648b1800f1d9a082429d8065079e474c17c8ecf061607520aec00f1d9a1f3c7628209001a3b6429d83cf06c20a8c7688ed301e20a9c14f815d1c0e3b2c01f80770dda0a0c3c0878f0bb23e920aec2a71dba11ec703400f82ba3b440068ed9035a3b7c2f082590f9e3b1400a800f02420d841494259801a3b643e78ec5020e0c0c1838ecf1daa0d942968718835b05747688309035a0756018808b05aa3b3a0d6c15d1da20c2429880cc82bb03c4007c7cf1d8a08240068ed90a760f3c018800f0bc23b7c066808b1a363b3a066c7cf1d8a0f3c104800d1db214ec0838d7a801f34340078464817302e40668edf004a00ac00a83091a5203342728ede81731f3c76280b91d9a05741b28ed506c23b440d6830c82bb003476c84db1da203c40ae41ad81e2033476f80b91d9a1f3c7628201001a3b641e781070066038c18a830f1daa3b3c1b283b50b3205740d684d50ad6425476d40cd81723b343e78ec50402003476c83cf0bc213740ea82591da203c412d8365019a3b5212cc1d5001a3b6405c8ecd0f9e3b1418183071d9e3b541288365051107560068ed901723b342f087cf1d8a005412c81d501e20484768829386ca228c76a41d5801a3b6426e80b91d9a1f3c7628201011201941e7876915320a4c768854d03aa139c70342938f9e3b1405c8ecd1da6003476c84dd04020f3c04480650ed22a642f082a91bea3b2a12dc00d1db213743e78ec504020f3c04480b91d9a178439a4259801a3b6426e80b91d9a17843e78ec5040202241e783610e6a04860068ed90f9e3b1408380250056005407380e509c21ffc76d40b9801a3b643e78ec5020e00940158031002a02e409080e701e23b441828df904ca0a6c2708edf06c23b6c76e85db0ffd048609087cf1d8a0804044800d1db20f3c12c8edf1da60a9c76e8e070bb64a2212cc0890f9e3b1410083cf00ca02e409081dd214e041c018831305360d840ab4121801a136c76c40b983361f3c00680b90336048418882590f9e3b140068ed9020e0094015801509ca3b7407284570845096600687cf0a6202e2090c1211db905763e78ec50112080408383cf080104860cd800d0f9e0094015801501720c4c09084d301ca040c08280ff1d921c4476841218f9e00340cd80b9062614c42ec87cf1d8a0804044800d1db20f3c76982a72512381a05cc25b089617d43318122801b1f3c7628065079e349c692815d062e02e40068ecd0be23b7c0908ec70112080412c876922b20a4c76a82a31da20f444674293862e0034766829302ba0d84186c01507c5096618b800d1d9a0a4c012802b002a039c12c4121823e0484295400d8f9e3b1410487cf1d8a05741b28ed5079e0c5c2ec80b9019a0d8400a8ed3001a0fc4768400d879e03c405c83170bb2204476787cf1d8a05741b28ed506c21ed4006808907ca203a006c0f10f6a0c94006893f0ea10336183830d1da23b3c07888108173033420c80b90186134c18b85d90f9e3b141e78107006601f423a83f70a660564853835d1d9a17c426f8ede883300cc269810701861f3c76286e3229e05642998824862f00cc271848b08d90ad685386e900f50a0e1e783171d9e022c3c0415d89c61f3c76283cf0066005414183f708da14cc2ec815d1c0e064c20c8ec903f60a4c2bd8ecc82bb17cc768803305060fdc28c853308da1f3c76281070412057485380f10bb21f3c76283cf1a4e34941ae8ecd0a5617c408f8edf1d8e137c15a42838c26429c374848f1c0e0a0c76685d71da212242f58ed68baf00ac00a86c68507123c7038613214e1ba43898a9908ea0f3c14185f31da10a0e2eb80050505184e3e78ec504121f3c762810702ad17ce3e78ec5020e00cc2f98305060e0c0c7668ed51d9e122c1fb846d0a6617645b7852da22e14b22f9c02b057b005415e45ed85463b322f5cce91db9) (q (ReplayFast.packedGroup 6 0xf7a00ac039002a1a3c339865b01622fa41e9858b0182434c3f087590ed648dc59b83c502960d644818fde8183147c0e08267017a2cdc1e98335103e424c104804902121c1205ec3c5133102c605880390d1215746008619000e2ff2058c0390a3e00540e0833507a602c4869881f0fc205540a9859b0eb21dac05e8b41025a201491b81a90092357a058c0390cb2162c05880148073005432c80c50b0600e40588bdc8073031432c80c3002a030406586570071032e2c18bfd0163434c3f0876b0161031686980c3002a166c5668bf30fc21dac5ab82c319bd030e3478ccd0c3a2b0a060c67321be00540e0868f0ce61dac31080c101860cd41e980c50a06434c40f86e10faa1f7c0aa81530b3616c42d9876106ce0bfc5ab9205059a03e40d440c5802a030c34780c10ed619640628cbf0b0602c2062c3270189030e347801501860302062c3ef085210ac63084f31905030e00a868f0cb62fa42818c010b623c4c3ca8afe8183327c3b586590b062f741e980bd165e02ac40240bd8cb61e52058d2050157066c250407d85862d5a01fc3c90dc100563488015007d01d62c58fa6807342e421087b2802b1a2400380390fc61f8419386910d1e2e5c33986570cb236645c5801500fa2e4201cc6910d1219cc32b865900ea00e45d1800700fb10ec6b58473024a052c1338e1f15dd00e634880390c3e2e2a01cc69100722e8c30384f3170501d6348868f172e195c5c890d30fc20c9c00a8b8b007200fe8238ba280731a24012cd99000d00562818523084210ac85c8ba2802303ec055400f862a364a006c00d204e0b8c7fb400d85ce0b7c7f8400b898e356c0108e38800b0f041c64003898e02c2000c0031d9a00040078ed105de0bcc76780051da9000e769800105fa3b541788ed121a2000476e87cf1d8a2034703801101ce000c76591730dc644dc8a782fd1daa031406080d11a4e34941b0837506da056c143864f0a661764417400380020bc41548ed0800300440818001101a135c76d8ec909b63b643e78ec51c0e002c76680030dc6453c89b848b0646114429985d911161c22001cec900163b343e78ec5101a381c008800109b63b640738d2d019a122c0018ed7213e0b442ec853306ba429c384400b912e2034703800f1da2002c00880e7019e00548b986eb22b2495476781010eea3b52005c00101861f3c762801101ce20347038361001649ec766400b802220347038103020a3b2492a80748003057400580011d9a00940078ed10f9e3b1400880e7101a381c031914b0072000c020803f08023b5c7658361001900960458ecf000b097c16940018022039c0078ed1004a0f940f5801101ce20347038d2d02ba0004002402580160044067801507bd00160078ed10f9e3b1400880e701a2203470380630df6464c8a58bc10dc6478c002853300fa02f423a845d0bb20fe476c400f820a0042005c7cf1d8a0044073880d1c0e3b54103800f084e0044073880d1c0e1f3c7628ed5040e003c00587cf1d8a3b54103880d1c0e018c00880e7004a1bec37180cd1dae03c401c803f1d96003612b8011019e032c064880d1c0e003414d85d9006e44f42088edb1db21cbc76e40f18f9e3b1476a8207101a381c031801101ce00948a540cd901a381c020801101ce20346968e06804b3b54008802502063b22012c80d1c0e02247638001001a00540db8ad080173b5400888c1004a0224763800b06c21f3c7628011101a381c006801502063b241f381b7245d00961b087cf1d8a081c00880e7101a381c03186fb23261ca48b187cf1d8a081c008880d1c0e003400a8103020a3b24768857907ce3b1c0db8226802305f40908ed900e200940668ecd05e2203470380f100c6005427180111dba0264072830f1d9e022c07e9193102247642ec8ce9213e3b5a07ec01102423b6403884e3002a3b7404c80e5062a0652008c1211db22034703802501e2065c2ec909f1dae01047c480fd02423b6427181970bb211b420380111db63b7c00a8071030206546c28ecf0c2a05f40068d271a4a1364252856b09721ef40ff82051d923b1c2d281d30371065e0088edb1dbe048476c84e3002a01c40c081951b0a3b3c30a80cd1d9a05f401282f10f9106060088edb011a065c01280cd1d9a0bc407880111db602344068e0700c605f40908ed90bb2427c0c08ed6832f05f401280cd1d9a0bc44068e0701e2018c364419584163b5207ec12109163b62008c1211db203f406685d912ce03340908ed9004a3b7c0ca8ed502fa3b3417880f1064614cc00885411d8906560908ed909c605f44068e07002a0a2c76e417d82423b64038801509be3b7c26b8edb091645a431b84508243057401280cd1d9a0bc44068e0701e204842ec8edd09b60652090c025019a3b344068e071dba177c4338726819b03341858ecf06263b7c01280f1101a381c76e87f51d961cf419086150ea23b6c8ec880919d23b5a066c06f002a45a476d8121019a3b62090c06f002a138c07280991db903360378edd004a20347038015013203942728edf0bb60bd40ae872e804b3b4476e85ed004a026400a85dd0bbe3b7c76c83090f050096012806d00de3b1476680cd024222fc1b288a6824300944068e0700e23b6423d806f1d9a04841b0817d1d960aa476940cd901a381c01280711db211ec0378ecd00da) (ReplayFast.packedGroup 6 0x1b403580a70436088c2a981990d4a049468540a780da01bc05383810792167c2a2802708d6154c36a87331c0a19cc38246d59a3e221a053c46b004e029c36a85530e2222cc34e87eb0dee235438cc3cb07d51c16235807100de01b403585ab1f1a3f647e48e65219e37aa36ac0a708d61514013821b0446154c352c06d00d6221c410813f0331029e036806b2112140c3f083270a4a049436a80a72111151601383490ac601862a98060825301bc036806b07020e1c1e4832f02521d6a096c1ff0451009e1f0846b0d4a1c6409681470e3204944948917004e103c3db813f21de260a013c91712521c6409280270aa2342c48c412d8d4a1c6409283e1125222040968d8b122d04b623588810d4a0f84494812d081e1c64013807100da05042a589831232088c7c6853b1fb104b638c8125004e151448c812d11991a961f0892908d6086c013870500de01b41c086a50792009c038806f07d61dec3d191830d3a19dc49147058e0a22b238cc06d00d60662382c0271c1e23321f0cef70ace036c06c83e10e0a11aa389c97d1f3d1c16038806f004e22b41e886bb0e0a11bc3448bbd12451c16037806d1b3511ae235889311f111ae42f84f911e10646287846a81fb1d9407e819106821c1483b871310c218744c747138c32188443647118cf219ec45947058eca199c20c8ab083230f040a381908dff31d430e8a9c8df7188453746eb887e16244b04615a0da41ac30a90348d9328942cd8a1a8d8f024467d45f39f4617cc5a046b19e5607247ed46ab8d561ac420246a18d8219022f7c2dd1e0d0d3e2f7812b069d19fe06983de8c9f022c043808d1e35145e8418470827b145c09e46458a12309a309c6a30cd2147628e851b006d182610882488237046c25b42cd84a20bdc16645fb97062e9422e8b968be7166c59b45f19b921a622f6d085211a379a2f5c1ff04123e42033c06500ce3e5a2f4c03d01de34b22f1c4790fa601046df45d78cce14442899077017916fe32d86650bed16ce2d98c990c462b8a2d9c6210e8116c65748cf48b4b0d14162459d879a37822ccca270c3228aa136c73104d915ee11182fa8af3088c053454d8b5a11ca29ecb2f0b222cb229ac817106d14c630c81a08a572bac4e5812b16b906260c483cd0a5514b685985ca8a570f4c4e6450d87960eea273c2232265136621480b089932fdc22b44ad9692271c1118b10892734746244487890e0682117c12b045d121e4f5812b17c5118e17786fe88c3070c899434f8ec60d3a117c223045d115e1e6880484d704dc0a28036820707e4135400f8206003a0d8c1f9036110ae0fd815a884f19bc2864423895a37c21bcc03106f1107e26a8f4a86ef122c1bb41978ca6065a067c68f019d10662c49086880300ec6b143f98d1e21321f8c1c30e6d0f3e1cb8802876b15fc6954391810e26121c6c0fb1a090e1633c85e286ff1a242fb4379803a44421bbc4e305a50dd662f859318cd0dc62ce913a86df1d3415c435d890e1ef2135c0eb04d508061008ad4864b1e3c3768d2c862f08d405d430f861e498a185c4770bf50bc632c853c832f195c332865d032d06860d08b1506ba2d541788b0305f744cc91090d285e30d745aa832506de1f8c3f0876b06162d3418b8b5303422c5411189c9043a089444c85950b222d1428a858309421884581819b079a45346a9908f06720bec178436f862e2d4c1ae8b550c0e154c58e431783422c541858b4d044627241ae8317166215740034317862e2cf40d08b1506162d3411189c9113622742c78b45086e048418b830b06ba25c218bc30b169a068458a822313920d7418b436d82c206621b2c43f02ce42e433185bd1ad634cc70c435d8aaa0c920d0c1a114a10d666a483438c4e1b820d0c343168a0c2c5a6835d03420d621aec5811cd106860d08af30d0235243138d611606066c43241a1992e06845a28343861616445a641a19d862d4c6a4830b169a08f40d0889b113a1604279834306b3164c59e43438a2a1a4c3368d6109322d6c6d28d4d1bb617a46eb8faf00be2dfa192cb3d0616164c5a643218d123ebc14f8e00862f154c003431187960eec0e18d8e801f1394007430b8aca0c2c5aa430d8fae375a0ddc313057106864e486a303762c0c0d08b4486170c2c2ac8b3086170c2c18684f5164d0c3621284f916390c2e3d9855116790c1e21f8dd6860740bc79682df20850bf6043806301d23eaa17cc6191edd0bc604591ea85a716a439c42bd8d463b82153c61915410a8e1e98a7e85270cd43ea428b9b92434a144c493088d0a1e0fd8228850719941a283431fc1099621c849684bf01c4893425d893206f212dc09705be254212cc90d07ed095e01880351f0232dc226422780ba0dfa105c6450d39081e26b8d8c83fb2edc3af40c98192034c12441eb823637b20eac39b05220f5488941b7867a20647b241ad80aa02b20cbc90d07f5065628e851b2131060633890e9217619a20becb5f16e5057602380eb038a36240d44155874a13220a9c41f0969048612e8f411a5e10c47e3410188820fd207ec3c11aa103e619e839102860d6a078c33d072234ea073c2950bf1033e2df84670be9033619e839121cd00360068f231e160b7478e40cb9986164c66e40c58cb2199c1c240c3810e0bbc16f917481830bdc40840b1825643942944039a41a)))) (q (q (ReplayFast.packedGroup 6 0x16fc2a5805b8236016c56b861d19dd016e02d85be8ca7164c65145bf8236164c275cac50c3a334a1efc62319090f5e53d861d1809016e1ea86050236016c2a98c6e837f434c3f586f70fc21dac1e6828b05f648ec3e386e1044a183439e405b87aa181408d805b007e154c5e58c13037e2c6c07880cd052216446f983df18d2370c22885be837f315c1a484c90b2206fc0cd873118d10f5608d803f19da2b7c2c8859319c6334469f85810c463252105d0d30fd61bdc33a820b17fe28c417d84c90386424a105c59317da139c50f411b8236154c105423b9696164c59d420b8c0200fc105862115b1082e300803f0b261884563411b807e181c300892118e2016c60a8867179a0f342c98c630a96316410582fb0dc203cc17a8621043a16548ba405b80b6046c1ea83d704750df627880e4847702646a484e509d5046e02d832b01b1016e6a4839700b603f408d83d507ae0cac04c84e5001e039407f87c105720df41468199028a09f202dc05b03ab00140c5844480b7026402d817789f6046e08d8d4880b71a5c02d856882370cac1e783970176194c6d3831302ed016e1cb803f06560f3c6a4869302d2075432990ed047a0cac04c84e50476039435580ff0f82066402d811b0f25194e04c823b0175183e7a18cda8beb00d416a45c789fe1ce408280ba88d318d423485f48b7f14540b744fb87ae0f540a6404f809e0a12277c66f0a8a1c420a6c4ef09f6039209dc14d027513ae27e80e4807f014401f43439816181c61542cd8d5a190212cc3190c81014614a8691013205a41cd8fd10e5e444c02885bf00fe18dc15b910500b60662073caf70c0e2c0201fc05101ce0b3401f84f104b100fe01f84ea84b30a5434890fb0b7e17dc2fc865304b10b36028856301cd01461ca832b0a9e33e402882950d22026409784eb079e020419b83d5127a0392073c0e706860b342e385931632181c5a445c7962e181c59c40e78686171c073888c8b8f0d0c2c980e70342186459c403f8c4e00fa073c38f01cd0d0e1a1848e8a6f0d9c622448f85f20f821a1c4eb07920e6c3488295091e060c1c383430b7d13ae1cd82950d2202648578dfd070216fc27581650c6e039431780810a9d0b361cd82950d2204bc04c82cc891f0a542a782b70632099c247420b87d21de43bd83270f46171c10542cd8ce20cf407c90af070e0cdc0b282cc868b42243f083270b8e42d209dc13b006d06de3488295073604bc33880f9036d04be1a2812e891f247c1f443e1a0c22a2a1b3c593186d039e14a8691067a0e0c1c3821707be490c18a854f091e039a166c039230624340e740f984ea03e20ceccb516a2398451a415983d63cea06dc0db0253183c33d846b21a61f843ef876b0ec20f8409483d3066a1b8440f8367240a2d5c0ce873304a2137c104867b0c421864166874b0e8a16bc8b182930a6e0562399c76b16ae183463a43e187c2280229fc3c11ae5036612380d888d708f41cc860f0a7e11ac39a87331822434c3ef85910776303a1bac3750b22166c63047358ab214fa235c53f179611ac5e485930a962f1a235c4f508d514fe307867b073204a429f873318221a742c985910fc23034607876b0b06240c6b047318b06358229fc1290732183c3988733181619ec34e87e109ea0c9c2a8853e8e6707041dbc335210a17b417d881f0fc21fac26f876b0dee2d5c8a6923b05de0eda398cc130e622c6c8428e290fc21fac3b586f700da2a72398c587078a08fc09f81ef03362fdc902460f970a18645c343bb87a6472c1dd819b07510ede07983b68a2f1b0c30740c187a60cd433a85ed210a383c3f087df0fd607fc3b587610dee137c5ab8367247603cc060439987322db41cc83d317610986130925081b7036c63b40fd828e03f20dfc1bf1635009e01385168d8f009c3634613804e184a28ec0270a3904f6013813c8baf009c2eb426b804e09aa007c027001d0d9601383648c5f009c3174283804e0a0a0cac0270329095e013825683d7009c0f54337804e0cda397c027129906060138180836f009c0db4727804e45a2388c02716fd1c160138d2e8df7009c6d0423b804e08ea20bc027082d048601381208dab009c89e46a5804e43a2339c0271a61182e01390768863009c21845ab804e4262072c02701c900de01380368a8b009c841453f981238c4606446b8c3e2f0a22acaa3081f187463e43e18c4226aa1ecc6ff054f188415341bf88aa362a094c6fb1795036e30c8c7c81b30eac05d40bd881210b2013c60b004d02d62818292814f052c05e86671ad501c628182ea80df15fc6aa406d8796458483f406b9ab606fa013c027108d018605a8076804f158c2078027074a167c030402780e211ac0538673081e036401389370cf201ac40e82230e0901ae49b867900da01ac0378199024a04fc442909311a101be49b90890fd61bdc10d806f110a1ccc458871911a101be49b90890fd61bdc037806b06920fb429f8319025222c48668e28804f154c01340d98aba009a053c071004e0f842ae894280e3009c2b1846b07c2029c2a2889f0d4a009c06d80d900e201b42d587330aa60f644ad8f990a76412a2d5c3e1081e11ac05386a5004e01b403585ab1222154c0cc83eb12b604943d246a580de01b41e48381118a0f2c47540a7814e103c339c563004d029e2358545004e) (ReplayFast.packedGroup 6 0x3ebc0678267007e29147148b7116ba0d1452e40cf802a07d406742a7823e19342bc411fa1a61d9c64b40cf802a3d041db86bf062e1a5c0038faf04ce375c210803f0586104c31380cf054e38a40d087b30c3a291a067cfaf1bae017c2dc868f019e047c2618732876f1a5c00a8007062e00fc7d782671bae10841db83430c4e104e15385ed1c523ae21e4c61d03410d0e320829d06850ede34b8007078e0f6c7d782671bae10842dc866d0d1e11a42098d2312fe1ccc70d858105850d3e62d861d15290d0e55485f8862f005401f8faf06860cac13b8f4104ce0c5c1a784f518fd0d3e1a68e291656164c5974317802a375c4048faf04ce017c2dc803f0d1e0c5c08f834d1c5214f21a6ca5d0c3a2e521a1c0151f5e099c6eb84210d2e001c01f8277068613d415383479c52325a1a1c3430aa506d628e81b51a0d0d0e34780151f5e099c6eb805f08421a5c00385b9007e3d0413b832b1012047c18b82c3854e0b0c71481a0858718747149022854f0b0c15343178b721a3c2348faf1bae017c33684f508920fe44bf82a1050a104a153cb6903420a9c4ed42c38c3a295451d89a5054f0ccc1a7411f8cda026435185150c2625fc1a38733023e341a13fc12b0eb9005615386ff069a0a9c00a87370bb2154c1f080c1180a13d421a4015802a00fc11ac2350a7d00561538317007e1bec3c686750bb21a743f08015076d039e16182ca802b00fc33a831707b61a743ef87610fc20c9c3b582a70df61e342ec86c30dc2164c1a185031fa6189c2cd801501ce068200ac9251e2609fc2d685f721aa196400a910109ea32321dbc75906860edc42d8e7c876f279c1db89f6862f0a9c18b83c90e7240da39ed0850fd61bdc2f684df1c0642740ff91b686b300fc094434d807e0d342ec8359046b0f6c222823507c618dc6a4473b8c0e1cde01f873086b314fc01f81290c0e0d6439b8a8b018229ea39bc03f0252181c30e8736868700fc094860717be03041a14737989a03046024359807e04a4303873082b30cdc0ac434d8e6e17641ac82a706990d661e4835881cf293403e80e68e730eac01f832b0e6238a486982670fbe3f1415942a78c0e0a9a1a6ce7d007e0d3439847378bb200fc39b8317054e2c6c1a68b848e6f176401f8607062e1cc473e834da1a61f7c3b0908b0fc21d6429983311c520d341f08de71a8e42dc104913b222e37d2398ca650c3a2ea2361c6070bb200fc86987e10fbe1d643b083170f1a1b8437d87310d86039a398ce29124a0cc47128df5103e1cec10490a722751bee5b28b7915e20d14532431787560c5a361c0c116210c5e04c891d0656455405d83170df517ce54a86051575154e34b85688a8f16e470084111ef50e4e61183930c362a3a29cc909092d13c62c386c32179119e2d68d96861b147424c428b84ee1fb211bc27904e200da105c5bb0b7a04ea028c16d1a9500fe028856300a2156401f4177886a05be64d862315c905ae63c861d153d00fe01f80510d2e001c0b784f505161afc0b5864102ee13c489c863901be0a4410590b3116e2b040c182b8841742e43328657215d05de0b4817682d713c401f82790416026414e82ab055218bc0b590b90a5a05960b2823682d7199432b870502d60e1a145c03f00a213d4105830d051510d630d861d07250a2e34b8007092e1084145430d8aa201420b7c6911bae16e414a830d086a05bc7bd4237846e0662145c5790be6325c63f8503025626c430e8a2082ef13d42788d451a9a11b484f8d3682df16e414c869308d2026427a84fd1a8a1ccc072846702dd01460bb8051007e10ec24b854704ce4284279873482ef14e401f805102ee026409084f30506020c1cd873902c204cc6d381990aa644145fd80c50ae6048c13381b30516324a29cc0510a72154c1338051007e13cc39c87348a7300fc02881770736020c04c812102c213cc24b82bb084214e40cc81250be719d439890de82ef02640bb428b8b2217cc2c9828b17cd1cd664b8c9305162f6453a4731864e14a463f42998d2218dc14c85f68af3434c3f08d5718fd0a5e0d9812284173d0404c838f067a09dc850857306b616ec09d824280a300fc02882970e5e1a5c003820b0e6a15e411d8c530c462a6a2bcc9ab0c4627f211dc57921a5082e028803f0e6e0a5c3978697000e152c39c86050e62082c11d473981320cf420b473780a20a5c34b856902d200fc39b86971a8a16ec8bf90b88e6f351446c8d4c8e6b302430d8c168e6742e43e885728e63308430d8c4e8e5f1b041958eef1a911aae80b90dc8cdf0264304c0370e0a146621a90b8852f1a5c01f82970a3215a229ccd39065a182228cc09909df059c21f86eb217216f413542978a9600fc028869701320a5c21a84431e8200dc28c909f1a9d0a5e028803f0d2e42e433185bb11b2353a124c4f709da0392028c697007e001c6eb8faf00a2017c2dc8691013215a40b38f7b0ce60a5c27780370a8a09ac16082c481a303440708248868b434c3f586f70fc21dac1e6828b1aea48ea02dccfd0a723c9a01fc03f0ab2016a01fc05b0ac60d1401f86050dfd00fe337803f068a016c6398cb519a242243f083271fa613d464a4345807e18043038c590cde0d14631466f8aa2016a2dfc4511a9d0f5656f861d19e5046e85f90f680b7046c2df83d50c0a31bc2ae805a8b7f)) (q (ReplayFast.packedGroup 6 0x2d403e801506ce09b433d86990fbe1eb43f386cd0fc20c9c0938b0b160a2c2485a83630842375c58941278b8a19ec34c87df0f5a1f9c36687e10eb243247378267009218747d782c310b6049c6058c2511ee30b42da845d049a3b92161c9ed13e627c41b189f884db0d9c136861d147d09b62e280150cf61a643f386cd0fc21d643ef90c91cde0494133892d1f5e4324024861d0c36302447a8c1d184227bc2da845d1dca049c126c5e70a161724126826c836f1174210847e816b01f400a82c30aba13cc33d86990fc206dc3ac867b0662306c05a885b13e50b0e03e855d105a186479c8c2a814f08dc7d7407d80fa029c0a0c563058d02d61938503216a119c3ea40a7802a19ec34c87e10ed61864161407d80fa0b1c74e407d9d3a005433d80a70d321f843b583e11b3201f430e825f150e02d453640a786ce050420983e1087e24b40538267068d104e0a083e1087e24b4053806f04ce38a4586858f16150d9e249861906cd052627980068273052409c870487c709dc10583e18c3a2a0a11ac23514850f5623c8ea686c7140c33d8362874f09dc1324305860a0a6a1b1c5b51b9e11742f3836308b10e4e56286d317d50e1e30e8a86870710fc24b43798c363f2a1b2c62314d1082e69e815104150d665ec8a7c8417082c496401f805a007a053c49f014d0d062c08422866f00cc1bc42cd8b761462076c5110831030e07680c284b704342d342578632096a00fc01f04ad0ac60a88364846b1b4c57c41b78c362c1a0bad0671d5e11e4832400583ea05d422281b7000a0e3c19581870a9d05d60ba81b7846a0e940db42178cce144c288860b06b506de1ed80150f3a413a0bac33d0d220e3c097c29507060e1c10b812f074e490c0ba82b0825f0e3c3488295067a0e0c097813b81aa19fa097c38f067a1a4414a8383070e085c01c812f01f206dc305833708361dfc2ff41018cce106419f813b02021a920dfc6451849052e03982b681fb09dc0df83a506b604d409040a78296029c6b5827b01f90a9e31485ec84b310ec24b42399ed2183a05ac5b50169039e75b8e891571005600a8563059a0f5400c80e68197032c2c88cca837f199419f8341086242e2073c359059a0f5412c803f054e19d400a8099024200cc1bc869d0fbe0e4c64980e721161d8464b911907c206fc11c43d5802a158c1ea43e187a2379c31485dd124a06821eac25906b200fc15386750d3a1f7c1c98c930ec2039c1ea85ed07a2363c31485dd044615dc4f543d58d3a1fac37b803f07aa10d42738b6887ab274430d89da86b3005401f82a70756020c1a7c32b05760ae411583130d410a9e00a82a71eee0b321a3ce29161d0a9e12c82cd1bae3ebc210826704ee0a9a166cab104b313cc00a419d864e42d463f407d80fa2a120bbc4f3156105be84287eb0dee42720aac15514ca186453441558c3a18845d4407d976601f461740c7859a031c0078404802b055400a809902cf09dc2b98665082d00561ac801502ce18140bb4167868e055404c82411e8219bc1a0841682ab059c7f58167023e06740b7867702a906760b383d882df059c00a816a82cf00540ce860502cd039e12c816f0c362abc61080e717ad06761a380150c0a067433d817702ab055421f86eb024a14e20cec60503390d1e3028607002a0f52197c12b10f1067601f825882ab05547f58155033a00fc34b800702510c5e5c3861d14b106760aa819d1a122814095834e833b00fc5c08e61139d055600a8155033a0b1e34b800684bf313c30e8a8c84b32eac30e8a66833b181430383d482ab181400a815502cf068430e8a4e82ab00540aa8605007e059c0ce82590cf63424714869d02561f843f589b713d227e43b586f700d9096600a8cb9185a17cc0738be0833b1fe47144167972639844ec41558c0a181c0ce40fd84e61512059c5130b55005607e80b3002a0c1c08fc11f1526186c550411f8c3a188c62a40fd81660f62068d0850fd61bdc3ef87610cf60f2c1658e0f0aee0fa416390a3044a42b2067c0fb1ccd02ce0598559002902ce0678faf04ee033c7d78267002a16e412283470132033c01f811f07b61a5c0038dd7002a16e412280b302ce3ebc07e8f4102aa09ac12f831701c218d40689107068618d431f84e304b20a7c2fc4317807e1a5c0678007023e00542dc824504be059c0aa8675062e189c649839322321fec8774317802a059c6eb85b9048a3dcc01f83db0d2e001c0598faf06863ee4356829f053a1aac80b896904b1097e4de89d7139a06fc4e542598e2e0e4a0aac50f0afe237207ec03f07b616e41228faf04ce059c347846901f9047e06780151f5e00fc13b8faf04ce16e412287350b72091480b8faf04ce059c3478d4908d218dc1f180fda176109c197811e819f033c30380fd007e1cc433d869d0fd61bdc1f086bf0bda4274313825881fb03f40678015062e181c04c854b082614dc2f686270bae05543ca807504ea097c2254413807e0ede5d1859317310c5e01f83db0c0e176437d80c10b261b0a060cc4501822ff207ec0150ab203f2161ca8b189a01f45dd40fd819e181c4da803f0c0e1cc42ec878d07c2363c060822317f9033e06780fd0029033e39d832b1cfa19ec36086071c521a743f0876b0c82189c067861d05ca2d5c60240cf94f60f4c3704015802a3ebc13b8317002a) (q (ReplayFast.packedGroup 6 0x29632084f709da0c54101856101c900060528e2708f22f940008163038a3d3a0b1cf5b08f23d72068c0d10bba177c82e40d1a012176c807400f87461b041e082ab01a210141fe90d90046003c6a44141898a38e209fc03d00760002068c1871b7901f6344822c80af24b421f858922be3854008c0570021012633b867918710066024801900fa2e3c27a80d0826f115c23081d081a300640248ba716fa034411d89da81a31a5c09b800701a104de024801900fa13cc5c7407d80320d94024c0490aa20124068807d04da006403e81370c3a269452e8a3b1a1e297a09bc0490282034203ec5590093006402480d10c3a20fc0b3404981a201f40248019026e2bbc5c886971cc204fa09bc07d01a2012400c80150d3e1fa436c8163018204dc00a8019009201f406880c10d3e1f7c3f083270eb205bc7308d8b0312148c2108dd713b216d429586770bf90626326834b04ce3ebc4ec86290312423a0b7c16301821a7c3f486d921de274a0b1c69715da2dc47308149139904fe0a489d6826f43bc4de40d18032055203ec0190c3a298c00a80190d3e1fa436c804900fa187452b82b121de269203ec0190c322e8c2c9854b173101261bc8019809213d400c4049827e012403e8daf02cd01f609f807d009221c40b340b5937204ac55e40b3937204ac09b401980fa0064024813f0cf60054059869b0fc21fac3b586f7016a30040b78ada816b02d41118e0f11d2059a05ac83302cd01b60a8806c816704fc03e8049121e059a036c147016500660248019027d012603e813f0b8a19ec00a81a10d360cc487187e1024a1d64737826700da06740248487125a0d62036c07d034219ec00a869b0fc21d647378267064e1dac19890e3024a04fc2e281ef009223a41ac892d17c609042b980d1016a198c332870517f22fbc0b18296809319ec34d87e10eb239bc3f586f70ed601b402441ef9cde099c198890f151e2efc61182e5125a0efc617819b048215cc05a87050cc619948b68c3a833b2a3c4fd8e61185e24b4611413f8cf6123c00a869b0fd61bdc3f0876b00fa04fc6028ae102df0f2c83f82e107d104fe03e848f0cf6005434d87e10ed61884437886b14fa41fc0b782ef0e7904de2ac8abc809319ec34d87eb0dee1f843b58ddf0662438c02483cb20fe118c1f440b58a0602d485a41138b263292068c5051cd602d678984210a9901f633d80d1002a1a6c3f586f70fbe422c3f0876b00fa14cc2a580b50aa2187409b91510466044c09f8a78822719ec34d87df0ec21f841118113134d04de4d78ab714e6088c38c40b5816a03040ce41138ed60f2c2868e0f03f21dac33d83350a1a04dc1b481130a0a1e7a0cec0d10cf6005434d87df21161f843b586190c3a29ec09fd07f0c1a379a068c0150cf61a6c3f0861d0ed629b419a861d14da1e1c847860d0771030634b8148816b02d42a8807c816b0f8484287eb0dee02d430d861d192637444d640b5816a006455840b580fa152c1f090850fc21dac3ac85330c3608d419890c9210a1f843b5861d18fe29c41e5850d1c1e04dc40f85051bc901f603e80c1016a09b4068407d827e02d433d807d002a1a6c3f083270ed6186430e8ab91d322b1453d831121b504fe06084f501a20f14060823f027e161c0f78d6d198a03d41d28198818302d403e8015018219ec34d87e90db21f8430e819d04f643bc30e8ac304e629e213dc61d134e26c4139c503026d067653989af1c222ada09bc67b026d03060688019002a01f433d869b0fc21dac30c80c1072504de1658611052502d62ac80d1028e02d409b820b02a2162421f827304f6009a09bc07d016a0d1c30e861b192626b47088a70816b01f405a82c281830a9c06040d181a213d409b41458ac6001a09bc0d1026e13cc2a940d1992e04dc068867b002a1a6c3f08ddf04ce187430d84970842067455341378ab20d9c068807d002a0d8c1588385026e2cdc1118e0f15f504de21f8dd70cf61a6c3f08137028a2d2c5a085b50a120a4c57f41458446163c7078afc826f10fc0a8806f026e051438290b8870b27142c989c086c70d9c03e8363137e186c59182231c1e2be21b3c55900fa00546ef826701a20d8c33d869b0fc21d648648125125a186c1b38a091c1a320a1b3c67b00fa186c00a8ddf04ce03447d783630d361f843ac90c9024a24b43ef8367070a38346488c8b0b6a14247724385941a163c50543678cf601f400a8ddf04ce03441b1869b0fc21d648648125125a0ea40cd867b0d361f843b5850d0c36278c7068bd486c703441a3c55d058d0346068812789ea2ac2068ce750c32049c03e80150662187455c8ad7158a140c53d8dcf01a1049e2ac81268587186430e8e991c1a2b5a093c0b500fa18640938a1d1c1a3322093c619002a049c2568e0f1601049e33d869b0fc21dac3ac90c90c32164c517831117f902d603e8559002a19ec2ae869b0fc21dac05a846a8183164c06040b58c3218741c98ad714f60b2c068860d0c220e1203ec127016a123c03e826d84ee059c2b1825f892e006c01784f5089101f603e867b002a1a6c3f08759024e187451f89a910b62a120dfd09b037d049e2ac80b5824e02d433d80150d321f9c3ef86cd0f5a0d9c1f183870c3a2a1454087b306c610846eb825e849b10fc03740b3887e082c07680b307e9049e27983e0816b) (ReplayFast.packedGroup 6 0x18220d3c279034d050e1958d4909ca18e489c82910286369a0d3c29507f219cc0d7823682db1ee46a484e502da0b34397416d84f21a4c11b867302da44e40d341f58d22375c14a854683e30e0c0b141eb947204ac65e41d5957e04ac4dd41bb8a061a0c17541b586460b4426841a3852a3af20c4c1810031049e75381271e55060611e812882ef419c2f090148253060430385c5025213cc0bb4181800a06040ea8a370fc61f843ac87df0312171473e815510b60eec76041898c42186453e418189ea05da0bdc593143105de00280150a62187c07082670c32377c5c741759672164c5a4416f8fc21fac3ac876b0dee04da0b4c12b06a2173429340e182c62ac201cc03901c20f6c14a9139228a0a9489f81a282bb07e40ae416787860af20b1cfaf013504ee36a830c8137058c12c849702c610f4210813b002a15cc8b786650cae059c33683370b060b2404d416785ae1a7a0b1c2c70275058633c867712ad04ee00287b9002a058c33a813b04b23d7c2b986990fce1b343f0876b02ce15fc414819b02c210520b3c11f02de05a40b3416f8c36188c564859b15a505a630e8aa71a322aba0b3cc8f0b36321a0b1c54b027505861e684c91aa6423c30681a08277001400a8c7f192e04f409d861d141d04e633181391ad5056633685730cba1ad20abc3970a2d051e123815682870e5c0bd4141800a325a09ec12b0c8e20d434c413b9ce226e209acdc110b504be3dc8018824f1b5c3ec40d782fa0e6422e80d6823726ac52c885b148104060c285d081fb29943118b8c81ab320404e8abe819308241b8409b8e0a184a02bc12500ad01b60368b9b0d062eb2036c6850d0e335a02bc24d00ad007e31083de800b007c002800f01360cf4348812e803f0e3c04d4005800a3a5404d400581360e3c00280d501360e3c145826d0d520322002c0050b6201b400f83a709ea15a2036c01f00da00142d840f9888611ca066cca71976117462e401f874a007c74a80cd000a212c64e40cd8b660016002827701f2082c1d3814105161aa41c78d41019213d42a940c9826a033414680c881f30014850800504ee05041c78d41028e03e402e80dc81f3061c07e4005800a03e40a083a501ab033414680d51a821fb409a86a9019103e608d855902820e9408d8ab101f20ffc080823881f3051c6a0826f21b21abc07680f912360cf400785450c16058416284f7122a066415082ab014a0e0208dcab109ea1a5c0bb8568820318643108adb01e3164c56440d584de003c33880f1019a05a4148829d05424414142819902360326349833d001e19c407c80f102d204ec09e81eb006e10742a140c3853a190204dc3a5003d01f62ab874880cf12ec140401f803e020c03382771f5e050a033c00f003e159c0b1401f81aa007c033827704be059a033c00f003e15940b1401f8202212c1ec809b0202435c32d801f06b6498413a800f078a1abc03e884b01aa15543ce83db019247bc13d82ab0542064c0c184b90c823644061806708ee4124226834104e5019e2f580668193026c08090d70cb6007c1ad926104ea003c1e286af00fa212c06a85550f3a0f6c35980c903760ca4196829d244e056409390cb089a0d0431e8249045a07dc0b781ef019505be83390351d5e3ccc80a84dd05ee0bf2093c12708a213420acc4470f7a049e11d817481873de47ee8f9f1e5e1c4c16c4067a0ce40d4799904500ce030a00fc00f01361abc080807d109603542aa879d07b60d540c68189006a007c3e2904f04760f62080c00f020209b40b14101831a026c1aa8101024e050e7a08188824f003c0b14101813603541aa8143026a0d4c08086b30d5219c40fa82b7051e15a4347822703e60562080c293013603541aa814301ba2ac206ac55f0ab20a5c04d8147001e0f14357812702020d6c155864109ca05bc0c080d50c7106060a3809b0d66152c0b786950d5e049c00783c5052e04041ad82ab0c821394137823504da110407683db042e170c0c0416f81361acc0a38297046a1abc093800f078a04041ad82ab09861904137844101da152c1ed863700322dac0b7860b049206d4644410187b6040400c8b6b02dd049e007809b028e09b414b80ed0a960f143548671024e1a54064821702020d6c334826f0b8505ce50e845d146903260b980c90331049e04d86b3028e0a5c11a80ed0a96003c1ed83c50d521abc33887c500322dac0b7821702020d6c1a181f1024d08d60f98234852f051c149c26d156109ee155808084e7032c301823884db09dc2b9866506b506ee32081bb06dd08ee11d8ea908f6418a11dc47d08ee3aaa11ac21708e108ce00c8c9c845b41b4834847b1d61008e0118ae683df17742ed9012833b186467540c389b6030a0bec17d07a62d7c5da41279e0617e204dc09b04ee448204dc1270136212c0ce90d70caa35742c081d503de18741ee41ef99de164467241d58c32188456d859115a5067604d884b1561062615d8305056d026e007809b04ee058a0c3cdaf1ba5058e00c85b081370d5c19f866506be050c09a85730282061c04d8162830f0d5c3328573028216ca0b7c0c90a69050600780188103020461840c789420504201409b8682160416480368047187467b400f8742111401183c1030e003c1af40238742068c0ea83a10782026c19580230d82031a0b1ce8d1a41))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3402680ae8077015480480131ec201cc07780a10dc61ba48988661007607040e48f0d071a36ec1088b5b1f2500ee082810d200e4034185900f0c7a07fc05390030e4e020c01d410d89c2041424884ff01b7167c09640a1802617a47b04055a012086c0098f611f66042c0e181f900aa39fc01e80ef01b61cb439591d9226a01dc0d480a11b75036e10d900900aa39fc07780131ec200f47d981f90386138408282290b3e13fc23a849100ee06c480386e30b1e01ae898815a80ab3ecc2708013020a125427f80551e1a013403580ac817b004c7b084b9098e1dcc78640a786120c548018083200902862b584ae810703cc3cb405d8b3e01742d48fc880bb021c26d806900263d8408281ff01d607243d4822905da1cb439391630426174c7c9405580263d84021808709b601a42cf810b040a071c2d48fc901d6040c3e687a90e560bb489a81a903da15ac15f84b50bea3ff2023c56d1bdd010629d827a8077085480240138082004c6da8db700aa020c023803b200e01742978411053a1d3c12181190b0a06d446c85b9180500ee009818d1cfe020c786803b01d216a47e480a12016135c20584bd014e3ecc06d80bd0f31036e08b900b0082128c2b581bc817b47643ec40a7838a09ba050c01300aa011c2a88322810704140208f7080ab011c8048013031a39fc0bc855102663e4a023c563002501060208f0d020a015405780411e1a004c0f38db51b6e386a020c0411f66075c0098db51b6e38ba020c0471f92063473f803b01d2010480380130382167c081872d0e5647648b191b10802028423a84b90a5e090c0bc84111f26402408686c4808f16a40094041808203a41494041802605e47c9818d0382167c73f85a91f920a1c151872c8063100407487e4802700c46da8db700263f240f081df031a3e2a009d00d01063c3401881c10082401c0098475008e4024204818d1cfe100438586e3226235bc807863d0516400a023cf0d01d6011c0e08475091a39fc20086e52362130405040839ae2029a018c0a7020a00c426381ac8063004c01880831cfd00c678680a7008202f4018801d022e3ecc0a5800501b608ec13e40db802611d420086e5236203a40209007008e12e405081c5022102f605e814b000a12da053c1791f26402c0209007002606342458e7f201213542f1801309161ae2020c491002704440c68e7f014e401c0f48041051e004a020c0a7200e041425c81ad01b63c32009c1791f26004c2aa8259014e401c299804108120a5a020c533031a39fc0539007008203bc03b86e30df20a94804832320160dd426b8d12854b063473f80a7200e0104077807704221b8a0f4c0131b6e063473f80ef054a079c0f48d5c854b029c803818d1cfe01040e08f0d01b6028437982a3a3b20a466d4900c81b7041425c84bd202e12cc393900a8027029c80380bd0ad2062c299818d02f23f2473f8f9301de0104009829100ee1b8c8a7842b06c2036a148c18d1cfe029c1479006802702f40bc8f93031a39fc0c58fc90ad2029c80385c5051e01040778533020a01dc37186e52262453c3288709002610bc25c87bd2012056e0fa87d2822b12e43de410f88f64032053c18d1cfe043c0bc8f93014e04cc804410f822a02f40c6810f088e1554003829c821f14cc053900902f23e4c087811183163f22087ce7f099a3c34261900b052211ec26a840d01d235f425c82a308ca1f640fd86e308b6453c37c870902b6129408781110d0a16d431585e4854739fc074803b0649045608a8f93022e3ecc151853304021c348d880bd216612e40c5818d1f9239fc07784cd12aa3c32151c1151f26029c804818d1cfe04ce806847b0a760962053c05d017a36d46db874f0822112425c80a71f6604cc14e8031023204547c982a30b72300c88686890ad10a8e208845107f611b43c8900b0a66038c26982010ada1c348bb84a705aa215214ec0050b9504ce0998099201904ce09980bd00ba1d3c20881af0891029e05e805d0e9e024408b8411014e236214bd00908160c8c8054293831a39fa05ec105017a14bc2ae87bd201206346dd854b04b214ec0bc8f9285230fcc20040bd897214bc803818d1cfe147c0c58fc9017a0a3e23e900c817b03bc147804100ee1b8c372914f0ca202f42169009080e004c27183f70a6615043848f92851f010423a848b00ee4024372865101790a2e16f82e71ffa49847f3428583623eca141c1c90fba0e2a13dc1831f25041607f81050571027e37291b1013d09de282812b0f11050e2ca874a827304e40034051872a13d4028814284eb03bc3d44273800a0682137c40b097a081c82980a083ab0754529426d85d20fb2132cf830031097e344846e82d30c9c3ac816884b32a5c30e8c64849b0f34300859d1b8e188484786db01e607fc4a341378dee1b9c3788136827f04fc03b4247854629aa120cc7b0c5231f211dd0b90b7638e211bc069011a13548c942359f1e480a113c439000d085e1ed80088423453c898853b09b6117c36240c581ca0b6c10880c48137099404d420b8706026a0fbc92d013507d626d9008834f00fc847416d98ba000450b415786da00da09cc43b027242e20a6c59102f5051e0ab81470d520dea028c1a702da0a0c09084fb00a1050e0a1832b01060f3c6d3814c828707d40a141a7834e3eba0d7cf410482) (ReplayFast.packedGroup 6 0x14cc2a081111f261c3406491770b3e04542514079881612f43b99053094501ae3e2841b004200cc6ad84cf00c6076412e40639c5e1ad435d856880ab0114018900b09ae07fc046806900764962021c01d0062402c02e90070816004c7b08fb30ada0fc43908079040e12e425e84251e1a06c407a8e7e803b004c7b0805d200e012c018900b003a3ecc08581c30ada025c098401d80ba401c0ff80312016004c7b08db51b6e00742cf80671e1a01540778e7f008638ba02ac01d00aa3e4c0c185a30b3e01140098f6100ba401c02580312016135c0ff808d1cfe018c13a91930382476408e807712d612646dd851b0f89015600e85a30b3e01140098f6100ba401c02580312016135c0ff808d02121fcc6bd81c10a6614ec80487c50066106c12e404d8306010402a403b80ba401c018900b09ae004c7b080ef1cfe060c7c9900d021211dc099401d80ba401c018900b00263d846da8db7003a084c80b8f930212013478684cf007603bc0798e7f20061f6c021c1d923dd00ee0098f610212019425c80450062402c02e90070816135c0ff808d1af649648bb859b09450076022805d200e00c480584d703fe0234021801d00d6024401d8e7f00c60a8c8c9403b807647bc786409181e6087c1108c29200501ae021805d003a284c03580f3044a400c19589f080d7017400e815b13fe0114018900b200e102c0098f610096135c0ff808d020a464c92c86fd22ee04c4083810903723e4c2b58183094604546dd403b808a017480380312016135c0ff808d00263d8407584bd02b600ea00ed0070062402c0098f61020a01bc0c881b907ea007408380ad00d5010e02e80130122010c8bd8d6a812301140098f6100ba401c02580312016135c0ff808d1cfe03bc94140438062402c04884ed01ea3c340c1804281230244022805d0062402c26b808d00263d840828db709fe1634268818303b23e4c3178fd50212400c2b485330a41025e4c983f0808b02bc73f8097092a0414299804120121f1417684e3005e03940228fb3042a40141798301017e400a022c0af1cfe025c24a81831f2602dc018900b00ba401c20580131ec2070c2b6825b07e21e6c02282070e5212e406d80a6815f02dc0098f6100ba401c02580312016135c05e847500ee1b8c24580af201102f602e9007051e017403980970a660bb4009900704360414068900909c61f1401780e5017a0662068c0131ec2012c05b80770dc600c480584d708a602be63582111f2602bc801863d01a2403205ec0312016084c0f2812c812f02dc0098f6100ba401c02580312016025c7c980bd1cfe04fc0ae90091b7607f20aec541051e096209fc0131ec20174803804b0062402c26b847500ee1b8c89887d30916402205fc63d201d02f604b827a815f041417982ef05ea40147fe900f0126080a04bc0bf05da00c4805805d200e102c0098f61009607fc046810907161efc04b8e7f0142400c1778ffd24c20aca050c24b05563f9c12782d51ff9025e85386e90141017604b8f93015e00c4805805d017902be29980ae812f025c0c18e7f201a11ec80481038a822aa204bc097035a3ecc0488103042604fc018900b09ae07fc0098f61020a018c01e80ef00ee1b8c37491310df202e433082ed0452039427284e3201e4024206875f154a163c31584a88207004c7b08f93020639fc01e80ef00ee1b8c8a7821102b9040e24880312016010c786838d099a040c12c854b0aaa001c14441ad8062402c0098f61021615b40d883f11cfe1c6c8b181831f261b140aec38b201204362998aa8817b1d54786409780263d840e081c9071a3c32035cf0d009b12f42db403b9b964962018c0bd012e3c340358fc900263d840e4810d200e012c01d84b9009a39fc6dd8030817b01ac7e481ff012e3c340098f6109c203ac082848b09d214cc2a081111f261c3414191b10b3e02f427f4097898e025a0adc0650297018c7c9813f830639fa04bc06b1f92041401d848b064615443de406b80263d840869007009604146da8db700d63c3427084c706ee0b4c8048475092a403409f900f012e0c2a09fc4c709c218ec0f18e570961025e6df8e7e80d7064c0a58097021a401c73f80e900d6044485386e9052101ae73f8533021a401c00990091b7604fc03586e28297043480380131ec205fc7c9810909d240240fa86c50a761c543c787d308ee4032099c6c50a761c543c787d2825b004c7b0820f04260a147e4411983263f22088c0131ec214cc2a082531f250436248831f09c2130c01d82d31f91020e04380131ec2041408482091af644ec176870d0d8e46c43b98fc88087004c7b081c900863e4c08481fb00ba14cc04186fd0262147c08684b90ee60a04377859f0df212542b4858f083e402477e8cfc821b3e4c02e81fb00263d840819007097a0a042cf8495014d040e2998f93015f2aa435c40a7820a1ef435c408380ba004c7b081c901d60414379872d0ee60a1c25c84bd0b3e401c1ae86b880bb004c7b0838b0e1a46c425f8772809b12e40098f610986131c05e90071e1a1bcc37a91b1010e03ac8b1866100ba3ecc026818311063e4c299838a80bb004c7b0810b020605742c7820104f501561c58f92809b402403480131ec204140fa81ff0082496489d82ed1f26084c393403ba01213840828055007639fc24a84ff00ba)) (q (ReplayFast.packedGroup 6 0x19c03080011329019e035806d00f623b4046808900d601b403d89730106251468a87b10de21c74033408380da01ac03d89730b1e152c4ae407b800a01ec2aa8593129101ee2af855500f61ec437880910e3a020a048c58f1111020e2c788d680f702240468d150b1e24e2036c06b130e258c2aa894f0a12022404680050ade00e43d886f10e3a00da035c06500d60014044808d010e022c0368039006e2604413871d0ede1dc436786d11a2e18640e6886712f200842ad8549002501e6473861d108101de30e883080db01b430e85930aaa2562036c5930aaa214a035c3c30d7a19ac15e4067800a2282032c87500c718744cf40618c32267a02dc05b0071017e1a5803880bb40f482583e71fb1016e0e8803680ab00fc34d403b8d76375c12f803b0025000e07d800280a73ebc04d404f82a213ba026c02b0149012e164813a801b0c5c1ec8e95001a125c133804d00962a8a026c0150fc61f843ac9237179e1874537400d823e00342e7826708423a540038245009a012c00a8c3d0c3a2f3a025ce95081d00362108f411d2a001c92883491f5e1ee41e3811f087e012c18c84cd0996056431d839b009a0034181803f0481013653789ab01622a52025c04b140627b450389e10cfa0f3400a86da8097012c0268bd11cc22f12026c16b0cfa0f340b787fd008e0902025cc191cc2302a023c03f0fc50106314849c80730f24525403794f21874600402f827a008200ec4b901c1004e2dc86890ae6375c35d8547053e097a000c4f9000215f427a801d09323694009401d8a1e3512009c4f51c71002673c801c800313d400083ab006d00060008657217213d42ac85630052112401790b30ae615940098009000e00146d384fd096e05941be40098aa2156427a85631a8a000432a86570ae642e485980090032159464e4009802616a4336800f09e212dc01c400189ea158c2ac8d450aa2159400985a90cda00042b990b9216600240078145096e0eac01cc199065603640a388bc806f15940204009800213d42ac85631ab2004c01b80090072013a01bc66d0aca05140238e2e800315942b1800709ea159400985a9006e000408e8199075601061cd8232806f063c0bc865d09ea19b433285590ac6012c47285b90aa2065c0a98013006e0054753905f20b641547cd84d70a76178a01bc18f024a156427a856301ba099c2a885651e6e00dc6c08caf197a3204066849b20b100de2ac84f50aca008c2b180dd00b615642a885650ac613d433685a300c60d540d08b4716522ccc59f849b084a117483740018ab213d42b1804b01ba099c32e866d0cca23942dc8551032e054c2de85bb0b5a35142b280130b52013402980370b4a0064011806d00aa016c067800102da28e45168a110082126c212906e80b7001458f405580aa31746368a0704ee2e2202ac0cf000205b450889dd1446109419881ba80a716e40cb809900a6058434f87e10eb2001404a8099069217c41a8887d1025014e047892b000220da026c6650b7216f42dd8d45009a061c01b404d824616940c2834e80973f1c2b28563000e017c3dc85630ab2154432e866d0b46018c023c005078d00a666385728027158c27a866d002615cc24b865d0cca195c029855911c9004e27a826705560a84156856501ea00a42a8855903061afc2d48f41008a001427a8f9d0ac6004c003864f008e013402580150d623dd2026cfcf1e2a07247b3404b85ee09440258f1f1df63ca477180f303fe135c3a9853b0462176402d404b81aa012c04e82df165204ac7b5404b95462acc52984251315011e0238015147228b450889bb09363ca481582df207d011e81690411e56210c49782f70711011611a82d48087066c6a9404194461174503403d825628ba01dc489064100ce3068031879a069a010cab70c3a32c200ec22b0626030a00bcbbd209d004e00e8e7f0082401c147801700263d8400e8e7f007a00ec15a8110802f005c0209007003a0a3c73f401780263d8400e8e7f007a01ec018900b09ae008401d804307ee00cc02090070816005c7e486e30df2128c103856b1f6608340dc823f06e9008601d804307ee008402090070062402c25c84bd1ab63c32021c4e300750106020810d0075010600e8e7f0076005c7e480312016004c7b084e3155201047c987551e1a03a41bb84b909ae082408880830e1a3ecc89a80468083040c01dc0171f9205fc00e8f93201200c480580131ec239fc01e8041008600ec3af40439cfe043c80440418d723e4a01dc78b0f1e429c37680612275007608c801783fe00c480580131ec20174803804b008a005c23a8495091639fc80480ef00ee476411b4017808a017480381ff0062402c0098f6100aa005c78680eb097a1dcc03386f30dde163c8b180b90716052a00bc04500ba07fc018900b00263d8400b9009007608dc0209163009a36ea00bc043003a147c022803120160174803840b00263d8402584d703fe02346da8db700d614cc2a081111f26429c032810903ba005c29080ef200639fc19480a0808301140098f6100ba401c02581ff0062402c01d8237231e476402040558086007428f80450062402c02e90070816004c7b0804b09ae07fc03c8f0d0122402401d823700aa463c8ec917709461094020c0770ebe010473f40918062402c26b80131ec204146da8db700d6) (q (ReplayFast.packedGroup 6 0x159c006842902f60cbc26c833116c101762af8555000a00e45128b9d0042018465f404586c20062006c00d00120f62006c04506c2001402e861d001a290202ec00d0341011622a83d9002a0064003800f062e19ec34d811f0fc21d64022861d034201363fc8dde808b290408d8e6f21922a541338125060e07da001c675008e1f843ac803f246e371c018800304d2050a01dc27900f500ae71480fc8053254402285ef1e3d005e00a8e7d02aa3adc09a8ab8802727ac30e89a6801315542b380090656001435d866d00261a8c01482a908de189400b90c7035e10dc1e340178d76002401482a908de195c85c8659002e004c74a832d06560014000809122ae022c8808d6d122a14b40cc40298012005c7a083291d2a00ec14d83b1056d005e35d82ab055e1fba009c00906563a541ed800906563d041948e9500760a6c67e8013000218f400b817d0b2601f200bc04d20d1004e7a0800906523a5401d829b002601642b3800906561aec00982a908de19641968001002e022c48a81d31035005e00482ab1e820ca474a803b05360cac00083db002d004e009800906563a541ed40138762004a00bc0d708a60172009cf4100120ca474a803b05360cac35d846f0cae00a485c855f00261b542b38017035e19bc04980d3089e05c406b8d9b0c2a230a00bc001000a3d040048e9508a61aec2378657005242e42b982ab0abe004c2b386d50cb20ca401d829b002e00ac0cc814f220201761ba863d045a013604180ca8057405c0b8401780120cac74a85670076035a009c5670d7611bc32b90b9216600ac00483290d7611bc32b8573055609240af8219022e0662004c6bb0002190474a809700e6125407f818d18621bac2aa83b11fc6064c16680130aea113c32c865b0cae06bc2b990b9009a002421084c30996126400b80bb00ba34d40df85230f4e1b2c2408374802f02ec0008375019611740be8016812f025c35d8f410c823a5438383b10571025e35d81ab07621aec15c8009057502560a686c88123455c1da408d8eb20952045c0c71b4a100a044c6290061010633e8040810f0e0c2b440799bce137c1e883310dee1b9c36f83e907d639bc85b80f303fe01e2042cac70c3a3352041c1ef02ed01ee07c81628007000c126407980063d3203bc0030e0501b600181dc80d7000c3184067800645d2032d05507aa416a031c61d1741018613f885a80bf2ad473089b280af28ac7308cac80ab1a6c3f0875900be0d4402b805480bf1a6c3f08759246e27947308bda80ab005434d87e10eb248dc5fc861b17a501164a8825705c63fca01ac09f0bd1002e01c90ff00bd000e001861900161f84030400b800a1dac03140038016000c1f28019006a022404580470fc21dac03340358016005401a87c30f461a7a01ac03510ce0114036800b00060f9400c85b91f5e0a640058015011a022c931915720750116005800307ca006401a88670d2e0214044808d011601142d686430c92192c02a87e10eb21dac3d780650cda00947d7806b04ce00a4166856f0e220efc1a58077032a21ea03bc005111d0196001808b1952237a022c00b00060f9400c803510ce023404586170c4e011403287e1008d0196001808901161dac6a988de808b002c00183e504c900d6046808b1a2d000e00580650006005401a80451bba22ea01ac00b00ca00d40238180808b002c03280468007002c00a803500ee3524043808b0006359c1878f1c800700d46a484e51e821b04001808d01160b3484a8045207501de005808d010e00540b1849709861d5479f400380160194023803500ee1b043368167011a021c0458f4100f2011478e8003207501e600a800a80ef002c01a818100ca421445d406d8c3624c2032c079000a1f843b5871d10721874031c1a10e3a239a01ac061006a1f82030d0d3001500d63b5800500d9002e002806100ee002c00288388017002c03b803510ba072c39290c100ca018c41e885b0abe213a03bc035000a019403b80390aaa164c444407780ca0ec401a800b00f601dc2af90d7066218840108657065e365c4bc407b80ca3a5400581cb00f61c8c8e5871d114901ee00581cb0da21df439290c1044609b473740779d2a22e2005c00b00ee202a036c87f0e3a2322033cd5311cd018e74a806480c3019400580610112021c40a887f11921c743b886d1039a157c47b40358aca0192005c00b10ea018c005c0610aca00d4005839d011202340438de31e5201b47dd4035801602240468087042e0f6c01a807b114a0f44033407b801600d41ed82170112023404383cd00cf3f040368f30806b24142c8859311fe3ef447d400b801601ec0ed8067221200d203dc067010e022c041807b1e2d020e04a8083012102561e89278812322a41e688a480f7021c045807b07b501b60ed803480cf002c3358087076649541678dfb034a019c06f81b30ae20984345868d0d1205c44b6886700da024435b8f0f0bc23cba048cf351e7a3b9c29d817c80db019c2c183b3006b07646ae400b812a0b3c04a92550112021c0d2925101c600d41318d9f06fe219c4b6806d012e17840058ee880db43d40448fc30122164c0364097a1ea022435b8fbe812b002c1c8409190ba18744c04083810e022c03dc39f1e2901b647d83cd11ad019e6d18dff21e10186033856500c101ae160819e80c3) (ReplayFast.packedGroup 6 0x6c002801100aa0f5c73e81d1024a01bc40483b48063001402a8267005b0f5c91b8e7c805300a400dc01b00260014028806a805315ac00a801100aa152c11c401b80260e54008800500aa00b4049801b011e061c0a8827d10c60cac01440158ab20042009c061002300cc0088361025e099c71480308023005402f80470fc21d64018801104ce48dc01980670d2e0d4409580630025004601984970066014c0b180430d2e021c01981630086014c03384210dba000c02387e1064e148c28084431f5e1a5c0088d4e80cf011c019803118fe019c30e894100a234d402b8be280cf31fc02380330d2e214455e80511a6a019c0128a7301122aea033cd35008600843f586f7142a139c539405f869a00c4019812f04ce017c34b8c3d00c7001c279841480bf00c473089a50c46017c4e84043800200ce00b80330085015e3f0875900ad00ce02387e10ed61d6402a803107ae08f491b8333091e00cc0314043800a039a018c0670062001402180470fd61bdc64b883b0002014403480388087001402f8c968063001402a8043000200c2033c0051cf9010e11e8043000a068430e8a3c8087001475c8675000a00e402a83cd0b261a742c882fb0dc21f843f585970b2a000c112876b0dee37142c1843724760bd403688951672019c6b082e1008501b634b8121000d01ae64b80470fc21d640b18267246e1052034c1a10c3a268c51e84e7147d01862ae800a806700cc654405f89e6002a013c58903e6009a02ac0550302011c3f086190c42017c0028759034229f456d81d1047a02d42a580f080bf00141ca80470fc21d6407b81a114fa02cc0e8405d8932000a02ac5c500aa1d640c480470c42001417c86191cfa015c53e40558fc2011c0c4404d801233b2025c0ab0ed900ee5d783d3180d00de21b804a806b011c005402b950e187461d40198d2e04e2008c7bb0956141a005c01700321ee41338017000200ac00a869f0fc21d640028697001600442dc80190b76236432b86630fd21b646a4832b09ca44e42d0821b020202ea017c5810005004600b80010056003400a869f0fce1b2c3f08327000a1a5c003803b0ae642e4138826708420044242802f006e000c00a869f0fd21b642d08809084200d4714883b192e14742658498806b005434f87e1064e00641a68529006a0eac795402f8d3e1f843ac80391cde00bc4eb403787de1644010402b8032005c0278017075600046a486c10656139461890fd0b8d005e00c80170ab200ac00b804d0cea015434e87df077601742c9803680bb06045f5405583020eda026c54b002f003c11e80168057013402f823d0056017402a402b89ea00aa02fc5590a96060411c402b81c2099c0c0802b009901762c8800280ab06045d18a2f1a060082026c00f030240da018c4f51649000e00180310c4215942aa80a3159900c600180090006017c66d85551c25000e0268f110032000c30e8a77009a2a24788803f0b3a011c3f586f7247603cc42b81ff00620bd4001862d00cd000e78880470fd61bdc3f386cd0fc21dac3ac803f06c219d40268003038231045fc8ad30b3a48ec01881ff06360c7426f800500aa068416e923680af48dc199806280ab0f3465483bd0c960cec19c81a90e3e451c353806b00da18cc03485e6809b08f40014045987a1052001c045009a000c02b8045033901362b28002809310a4006404580ee0114030804d008e01ec0b7804900ba011c02a87e080f701242cc404d807e018403b804d13ea04f469a40458006000402240618006001403080050006187c27a8b2080ef156400140638fd61bdc3f0876b226648ec3878ca880c300045a140578002339a02ac16917b5012600080038006001402480390b26155459a40498092000c0048055144e336c74a8b9f1b0604ac11c854b195501560018e9500aa1d643bc87570ec2422c024862100ae0cc41e886811bce351c85b83eb07d20dac26f820905fe03cc033405780922e744ea84e716c10156001805513aa2d8412a805680ab000c02a885b00af157c2aa8c9e80ab000c2aa80948093000c2af804d1a6a01340248b75009a27d40028b0d0256000c6c385551865012674a8003809a000c621804d000a2c344fa8e611a6a310400a861b0c32307c61f854b060e082c024826700a9000e0268005000600e45128ce10032011c0b780368007000c5fc861d14ed000e0028003138615ec5a340038006099c91b87590ef2015c2738a2c80af48dc37387eb009a011c00c40039e22007400185c51f5e00543f185950fd604dc1e6859d068a1b8437b882314520fa410e82250c520bd42ea80768007011402b8823144e188430c800280af05bc0234045809a01140948b9e809b015c02f804d159a188c645862119b62594028405f80be0004782405f80023c6202bc063000a018402f805680c7018c80e80630c42384a031c00500c2152c02b405f80c63c4433a804d007e015413381f080af018c78880570c3a017a031ce95009901767308caa809b013403d805d02522e7c00a8acf1bbe1f8c3f082e50ed62d5c5fa405d809a0174673805d03390136026805d1e21013603d8015009a018c530407b800a01861e48a4880bb1594002855500ba01842c98b3480c3002403d807d0aaa33045cf8061144d01f62af8009195501ee2af807b0c422ad203dc05d0aaa)))) (q (q (ReplayFast.packedGroup 5 0x125c01182670081002e0008007000a0074005804b009e006c028822f0055002e00585930041002e28185930015001e00780190c3a00a40138035003a13cc00380550e01002e00585250ec6016a02bc005003901361d6834e801b11fc006404588ba0032001c4a10005010e2c18002807f1454001403b809a008a00ec0190c3a007201bc61d003100b62b280010021006600c8559003200ec2c9854b006d00660088015029200b40088001007600fc00c8043008a139c3bc875904aa09ca005c00b1465015600581d480a7002c12340238016008a028c00b194d013e0058bf08097002c6674047801626ea022c00b1471010e0058c50807f002c65e403b801633c201bc00b19b100d60058abe8067002c56e403180162a42016c00b180d00a60058a7e804f002c565401d8016294a00dc00b1445006600585b10016006436080070eee327200cc00b193a000400580050342005c0f58cbd180e33c400c8cd9003600ec2c880030a2a1604025401b80162684028401980161c046034017809e00560058c9c8027180c00640118b62002e008801301c20e0c008801300c20e6c00582b70022004c0708015088210cc005801d00c20e6c2ae80350fce1b2c01f800d0b12015414a828d0a9600641358156802b0044030839b001600fc2ae800d0a96005414a8cfd00c900560088013001601841cd82b68017004400980e100c20e6c03f818d0306002c1fa8015004d002e0c180110016004c0708061073601fc0c680ed0ab2005c33981a30a9647bc039801d0aba00d43f386cb007e003402a8421090605cc358802c802f007400b800b003601544158907044625ea00ec1930022002c00980e100c20e6c01484411e0200fc00e8059024e49547fc40298016004c07080110b1207cc030839b003613dc1b984ed0316037c06283f4802f0044030839b007e3f6a009c013002e004c02387e10eb200c2009c267002600fc0148045028100b601f839b1ee900a60278010803307cc4a981b71319005614682f080170054008854b001600cc02a84ea801700440218019005a11042c5800b0b82166c01b800280170044014800b0a6600640168433039d010e0198055008600a4005802d008e1f9c3658421001a00fc83d40438b2633b2016c02d002201d4288850f0032162c70a80190022162c0f980290cce196400580a90a8a0a3485790f51bed00b6133803300aa00a400580470fc21d64002802c8067030400ccab1006600441ff8018806700a434b800700060044014800b008e006c0028055164a152c019861b189a015c602403380aa166c64240298aba004200dc0290006004c02387e10eb2) (ReplayFast.packedGroup 3 0x3322015c32300b9000686b80008017002c6234029801600aa013c00b07b500960058c448047002c5bb401d8762000200dcefd000100662aa8000802f0cc434280490b5e01c200ace950001003e01e8020801700042b3800f0002159435e832b0102002a008c5670001003e00083af1dfa002c19581931a9202ec27691388017000474a80010cbe0132004c55f0001001e00480018022005c00a801100ae0d240008149000e13cc005802f0032187401a802900aa011c04687f7001e008c7d78ef91bad003e31485d9007e365402985bf00b9002e00080370b2200ca003c0190c3a001c002801d0016089c01280310052)) (q (ReplayFast.packedGroup 2 0x1e2004c6211585000e00080190b2618643108ac88003006401683b7003200b4002817507a2000432c80210032004401680090036000c664803b00623d0c022800f008600ac013904a800716442c98085003e00bc001819b19a621cc5f5401f803e2b12010c019005a002401086530c32044a018cba31b0e) (q (ReplayFast.packedGroup 1 0x8a001c0050b2600e2000c005000214c400880210002012400c802d0036000c0048503216a1e9c3d087ab0d96003c5d285fb00260032007d08b1966) (ReplayFast.packedGroup 0 0xe8015000e008400d8019002200b400080290006164c0058025002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33902 : (runProg 6 (evenMask 217) (s33902,get4 s33902 0) p33902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h54 h63 h64 h76 h84 h86 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u111 := (R u47 Z2401 47)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s33902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3935,Z7577,(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4996,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R (R Z5568 u93 93) u117 117),Z1656,Z1656⟩,⟨Z2668,(R Z6668 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4266,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z928,(R Z5235 u86 86),Z928,Z928⟩,⟨(R (R Z1840 u40 40) u44 44),Z5715,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6809,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4440,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5334 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z3388,Z6939,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),(R Z4659 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨(R u126 Z2382 126),Z6268,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,(R Z7156 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4086,Z7622,(R u65 Z23 65)⟩,⟨Z773,(R Z5025 u117 117),Z773,Z773⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6730,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z269,Z4307,Z269,Z269⟩,⟨(R u84 Z999 84),(R (R Z5254 u86 86) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R Z3119 u116 116),(R Z6840 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4493,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5365,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2145,(R Z6022 u116 116),Z2145,Z2145⟩,⟨Z3449,Z6983,Z3449,Z3449⟩⟩,⟨⟨Z609,(R Z4716 u117 117),Z609,Z609⟩,⟨(R u84 Z1431 84),(R Z5484 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6356,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3707,(R Z7270 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4199 u86 86) u93 93),(R (R Z7695 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z798,(R Z5196 u86 86),Z798,Z798⟩,⟨Z1756,(R Z5628 u117 117),Z1756,Z1756⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6754 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4352,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,(R Z5277 u86 86),Z1027,Z1027⟩,⟨(R u54 Z1943 54),Z5790,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4576 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),Z5390,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2224 108),Z6100,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩,⟨⟨Z652,Z4943,Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5519 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3799,Z7364,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4230 u86 86),(R (R Z7768 u28 28) u116 116),Z88⟩,⟨(R u65 Z854 65),(R Z5214 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨(R u121 Z2960 121),Z6780,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1080 54),(R (R Z5299 u86 86) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5821,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3341,Z6901,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z522 76),Z4622,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5423 u93 93),Z1341,Z1341⟩,⟨(R u108 Z2285 108),Z6192,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3572,(R Z7097 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z691,(R Z4967 u93 93),Z691,Z691⟩,⟨(R Z1604 u127 127),(R Z5546 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,(R Z6544 u28 28),Z2632,Z2632⟩,⟨Z3859,Z7461,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3966,(R Z7590 u28 28),(R u1 Z10 1)⟩,⟨(R u47 (R u7 Z723 7) 47),Z5003,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u1 Z1663 1),Z5587,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6714,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4279,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),(R Z5239 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1846 108),Z5723,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3046 121),(R Z6816 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5342,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3415,Z6950,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z584 76),Z4668,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1392,Z5452,Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z6296,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z7173,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4098,(R Z7643 u28 28),(R u65 Z27 65)⟩,⟨(R Z780 u12 12),Z5031,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,Z5610,Z1726,Z1726⟩,⟨(R u63 Z2836 63),Z6735,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z291,Z4319,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5260 u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,Z5761,Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z6848,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,Z4506,Z450,Z450⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5371,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6036,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z621,(R Z4924 u86 86),Z621,Z621⟩,⟨(R u76 Z1436 76),(R Z5495 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6372,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3713,(R Z7297 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4208 u86 86),(R Z7733 u28 28),(R u1 Z43 1)⟩,⟨Z808,(R Z5200 u86 86),Z808,Z808⟩,⟨Z1760,(R Z5634 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2945 57),Z6758,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4371 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1041,(R (R Z5281 u86 86) u117 117),Z1041,Z1041⟩,⟨Z1957,Z5796,Z1957,Z1957⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨Z484,Z4591,Z484,Z484⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R u108 Z2271 108),Z6116,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨Z663,(R Z4948 u117 117),Z663,Z663⟩,⟨Z1553,(R Z5525 u93 93),Z1553,Z1553⟩,⟨(R u54 Z2573 54),Z6464,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3821,(R Z7413 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4236 u86 86),Z7781,(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,(R (R Z5218 u86 86) u117 117),Z873,Z873⟩,⟨Z1808,Z5681,Z1808,Z1808⟩,⟨(R u121 Z2964 121),Z6785,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1089 54),(R (R Z5308 u86 86) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2019 71),(R Z5828 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z529 76),Z4630,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1364 u28 28),(R (R Z5427 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2289 108),Z6208,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3589,(R Z7116 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z696,(R Z4974 u93 93),Z696,Z696⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5552 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6572,Z2651,Z2651⟩,⟨Z3863,Z7492,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7597,(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z5591,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2726 54),Z6719,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4284,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),(R Z5245 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5733,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u121 Z3059 121),Z6822,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4462,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z6964,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z589 76),(R Z4680 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1423 76),Z5466,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6312 u28 28),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3656,(R Z7200 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4107 u117 117),Z7653,(R u65 Z31 65)⟩,⟨Z787,Z5037,Z787,Z787⟩,⟨Z1741,Z5615,Z1741,Z1741⟩,⟨(R u63 Z2842 63),Z6742,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4330,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u84 Z1017 84),(R (R Z5264 u86 86) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u117 117),(R Z5770 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3206 126),Z6855,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4531,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5378 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6052,Z2187,Z2187⟩,⟨Z3488,Z7003,Z3488,Z3488⟩⟩,⟨⟨Z629,(R Z4928 u86 86),Z629,Z629⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5509 u93 93),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2512 57),Z6404,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3741,Z7301,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4216 u86 86),(R Z7740 u28 28),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R (R Z5204 u86 86) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R Z5648 u117 117),Z1764,Z1764⟩,⟨(R u121 Z2950 121),Z6766,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4382 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R Z5287 u86 86),Z1049,Z1049⟩,⟨(R Z1975 u118 118),Z5802,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3323,Z6890,Z3323,Z3323⟩⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6136,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3547,Z7061,Z3547,Z3547⟩⟩,⟨⟨Z680,Z4955,Z680,Z680⟩,⟨(R u63 Z1560 63),(R Z5530 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6492,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3830,(R Z7432 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4240 u86 86) u117 117),Z7802,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5224 u86 86) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1816,Z5688,Z1816,Z1816⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6792,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4422,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5321,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3373,Z6924,Z3373,Z3373⟩⟩,⟨⟨Z545,Z4642,Z545,Z545⟩,⟨Z1372,Z5433,Z1372,Z1372⟩,⟨Z2339,Z6236,Z2339,Z2339⟩,⟨Z3595,(R Z7128 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z702,Z4981,Z702,Z702⟩,⟨Z1637,(R Z5557 u93 93),Z1637,Z1637⟩,⟨Z2658,Z6600,Z2658,Z2658⟩,⟨Z3875,(R Z7510 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,Z7612,(R u65 Z19 65)⟩,⟨(R Z754 u111 111),Z5021,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),Z5596,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6723,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z261,(R Z4297 u117 117),Z261,Z261⟩,⟨Z961,(R Z5250 u86 86),Z961,Z961⟩,⟨Z1874,Z5741,Z1874,Z1874⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6831,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4478,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5356,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z6975,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z593 76),(R Z4695 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,Z5475,Z1427,Z1427⟩,⟨(R u47 Z2412 47),Z6328,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3665,(R Z7248 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R Z4191 u86 86),Z7672,Z35⟩,⟨Z794,(R Z5052 u117 117),Z794,Z794⟩,⟨Z1750,Z5620,Z1750,Z1750⟩,⟨(R (R Z2877 u117 117) u127 127),Z6750,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4343,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5271 u86 86),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,(R Z5779 u117 117),Z1924,Z1924⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6862,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,Z4555,Z473,Z473⟩,⟨(R u57 Z1253 57),Z5384,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2206 47),Z6068,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3501,Z7016,Z3501,Z3501⟩⟩,⟨⟨Z647,(R (R Z4933 u86 86) u117 117),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3760,(R Z7355 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4224 u86 86),(R Z7748 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z5210 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,⟨(R u121 Z2956 121),Z6770,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4390 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z5293 u86 86),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5812 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩,⟨⟨(R Z515 u12 12),(R Z4607 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1337,(R Z5419 u93 93),Z1337,Z1337⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6176,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3564,Z7073,Z3564,Z3564⟩⟩,⟨⟨Z686,Z4961,Z686,Z686⟩,⟨(R Z1600 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,⟨Z3840,(R Z7446 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4256,(R Z7842 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),(R (R Z5228 u86 86) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,(R Z5698 u117 117),Z1822,Z1822⟩,⟨(R u57 Z3021 57),(R Z6804 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5329 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5956,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3382,Z6935,Z3382,Z3382⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4651,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1376,Z5437,Z1376,Z1376⟩,⟨Z2346,Z6252,Z2346,Z2346⟩,⟨Z3615,Z7138,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R (R Z5562 u93 93) u117 117),Z1649,Z1649⟩,⟨(R Z2662 u116 116),Z6628,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3883,(R (R Z7529 u28 28) u116 116),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R Z7578 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,(R Z5570 u93 93),Z1657,Z1657⟩,⟨Z2669,Z6672,Z2669,Z2669⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4272,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z938 u20 20),(R Z5236 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1842 u44 44),Z5718,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3032 57),Z6810,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4442,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1158 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3390,Z6940,Z3390,Z3390⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4660 u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1389,Z5447,Z1389,Z1389⟩,⟨(R u126 Z2384 126),Z6272,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3633,Z7157,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4089,(R Z7633 u28 28),(R u65 Z24 65)⟩,⟨Z774,Z5027,Z774,Z774⟩,⟨Z1713,(R Z5604 u117 117),Z1713,Z1713⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6731,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z270,Z4308,Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5256 u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4494,Z436,Z436⟩,⟨(R Z1206 u56 56),Z5366,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6028,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3451,(R Z6990 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z4921 u86 86),Z615,Z615⟩,⟨(R u76 Z1432 76),Z5488,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6360,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3708,(R Z7276 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4200 u86 86) u93 93),(R Z7696 u28 28),(R u1 Z40 1)⟩,⟨Z799,(R Z5197 u86 86),Z799,Z799⟩,⟨Z1757,Z5630,Z1757,Z1757⟩,⟨(R u57 Z2939 57),Z6755,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4356 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R Z5278 u86 86),Z1032,Z1032⟩,⟨(R u104 Z1951 104),Z5791,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3306 126),(R Z6883 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4582,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z5391,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u111 111),Z6104,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3519,Z7046,Z3519,Z3519⟩⟩,⟨⟨Z653,Z4944,Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5521 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2556 u117 117),Z6452,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,Z7369,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4232 u86 86),Z7769,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z5215 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z5675,Z1790,Z1790⟩,⟨(R u121 Z2961 121),Z6782,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4404 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5301 u86 86),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5823,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3351,(R Z6907 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z523 76),Z4623,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1355,(R Z5424 u93 93),Z1355,Z1355⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6196 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3574,Z7100,Z3574,Z3574⟩⟩,⟨⟨Z692,(R Z4968 u93 93),Z692,Z692⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2634,(R Z6548 u28 28),Z2634,Z2634⟩,⟨Z3860,(R Z7466 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4055 u86 86),(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R u47 (R u7 Z725 7) 47),Z5004,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u1 Z1666 1),Z5588,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2722 54),Z6715,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4280,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R Z5241 u86 86),Z943,Z943⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5725,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z3047 121),Z6817,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5343,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),Z5980,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3422,(R Z6957 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4674,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1393,Z5457,Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z6300,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4100,(R Z7646 u28 28),(R u65 Z28 65)⟩,⟨Z782,(R Z5032 u117 117),Z782,Z782⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨Z2838,(R Z6738 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z294 u86 86),Z4320,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u84 Z1008 84),(R Z5261 u86 86),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,Z5762,Z1899,Z1899⟩,⟨(R u126 Z3200 126),Z6849,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5373,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2164 108),Z6040,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3470,(R (R Z6999 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z623,(R Z4925 u86 86),Z623,Z623⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5499 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2500 104),Z6376,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3715,Z7298,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4210 u86 86),(R Z7734 u28 28),(R u1 Z44 1)⟩,⟨Z811,(R Z5201 u86 86),Z811,Z811⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨(R u57 Z2946 57),(R Z6762 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4372 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5283 u86 86),Z1044,Z1044⟩,⟨(R u104 Z1961 104),Z5797,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3320,Z6887,Z3320,Z3320⟩⟩,⟨⟨Z485,Z4592,Z485,Z485⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6120,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3525,(R Z7058 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4952 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z5526 u93 93),Z1554,Z1554⟩,⟨Z2576,Z6468,Z2576,Z2576⟩,⟨Z3823,Z7416,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4237 u86 86) u117 117),(R Z7785 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z5220 u86 86),Z882,Z882⟩,⟨Z1813,(R Z5683 u117 117),Z1813,Z1813⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6786,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4414 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1095 54),(R Z5313 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2022 71),(R Z5833 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨Z531,Z4632,Z531,Z531⟩,⟨(R Z1365 u28 28),(R Z5429 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3591,(R Z7118 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z699,(R (R Z4975 u93 93) u117 117),Z699,Z699⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5553 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6576,Z2652,Z2652⟩,⟨Z3864,Z7494,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4068 u93 93),Z7598,(R u1 Z16 1)⟩,⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2729 54),Z6720,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4286,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),(R Z5247 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1859 108),(R Z5734 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3060 121),Z6823,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4464,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),Z5347,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z5990 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4686,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1424,Z5468,Z1424,Z1424⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6316,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3658,(R Z7217 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4108 u117 117),Z7654,(R u65 Z32 65)⟩,⟨Z788,Z5040,Z788,Z788⟩,⟨Z1743,Z5617,Z1743,Z1743⟩,⟨(R Z2848 u56 56),(R Z6746 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z298 u86 86),Z4334,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5266 u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1921 u117 117),Z5772,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3209 126),Z6856,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4540 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨Z3491,(R Z7007 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z632,(R Z4929 u86 86),Z632,Z632⟩,⟨Z1458,(R Z5511 u93 93),Z1458,Z1458⟩,⟨(R u57 Z2516 57),Z6408,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u86 86),(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),(R Z5206 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R u121 Z2951 121),Z6767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4384 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5288 u86 86) u117 117),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1977,(R Z5803 u117 117),Z1977,Z1977⟩,⟨Z3324,(R Z6891 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z509,Z4600,Z509,Z509⟩,⟨Z1320,(R Z5404 u117 117),Z1320,Z1320⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6148,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3548,Z7062,Z3548,Z3548⟩⟩,⟨⟨Z681,Z4956,Z681,Z681⟩,⟨(R u63 Z1566 63),(R Z5534 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6496 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3833,Z7437,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R Z4246 u86 86),(R Z7821 u116 116),Z141⟩,⟨Z899,(R (R Z5225 u86 86) u93 93),Z899,Z899⟩,⟨Z1817,Z5693,Z1817,Z1817⟩,⟨Z3018,Z6797,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4424,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5323 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5853 u117 117),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3375,Z6925,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),Z4643,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,Z5434,Z1373,Z1373⟩,⟨(R Z2342 u111 111),Z6240,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3596,(R Z7130 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z703,Z4982,Z703,Z703⟩,⟨Z1638,(R Z5559 u93 93),Z1638,Z1638⟩,⟨Z2659,Z6604,Z2659,Z2659⟩,⟨Z3880,(R Z7512 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4078,(R Z7616 u116 116),(R u65 Z20 65)⟩,⟨Z758,Z5022,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5598,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6724,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z265,(R Z4298 u117 117),Z265,Z265⟩,⟨Z969,(R Z5251 u86 86),Z969,Z969⟩,⟨Z1879,(R Z5743 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6833,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,Z5357,Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4696 u117 117),Z599,Z599⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5479,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R Z6344 u116 116),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3666,(R (R Z7255 u28 28) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4192 u86 86),(R Z7676 u116 116),(R u1 Z36 1)⟩,⟨(R u76 Z795 76),(R Z5193 u86 86),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1752,(R Z5621 u117 117),Z1752,Z1752⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6751,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4347,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5272 u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u54 Z1930 54),Z5781,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6863,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z476,Z4558,Z476,Z476⟩,⟨(R u57 Z1254 57),Z5385,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2207 47),Z6076,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3503,(R Z7020 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u93 93),(R Z4935 u86 86),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z7356 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4226 u86 86),(R (R Z7752 u28 28) u116 116),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z5211 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5668 u117 117),Z1771,Z1771⟩,⟨(R u121 Z2957 121),Z6771,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4392 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5294 u86 86) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5817,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨(R Z518 u12 12),Z4614,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1338,(R Z5420 u93 93),Z1338,Z1338⟩,⟨(R u108 Z2282 108),Z6180,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3566,Z7074,Z3566,Z3566⟩⟩,⟨⟨Z687,(R Z4962 u117 117),Z687,Z687⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5543 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2619,(R Z6528 u116 116),Z2619,Z2619⟩,⟨Z3841,(R (R Z7451 u28 28) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4259 u93 93),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z910,(R (R Z5229 u86 86) u93 93),Z910,Z910⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4435,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1145 7),(R Z5331 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5960,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3384,(R Z6936 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z577 76),Z4652,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z5438,Z1379,Z1379⟩,⟨(R Z2347 u111 111),(R Z6256 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3616,Z7145,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R Z4987 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,(R Z5564 u93 93),Z1653,Z1653⟩,⟨(R Z2663 u116 116),Z6632,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3885,Z7532,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨(R u47 (R u7 Z720 7) 47),(R Z4998 u117 117),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1658,(R (R Z5573 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2674,(R Z6712 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z194,Z4274,Z194,Z194⟩,⟨(R Z940 u20 20),(R Z5237 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5719,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4443,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1161 71),Z5340,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,(R Z6944 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4666,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1390,Z5448,Z1390,Z1390⟩,⟨(R u126 Z2388 126),(R Z6288 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,(R Z7161 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4092,Z7634,(R u65 Z25 65)⟩,⟨Z778,Z5029,Z778,Z778⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R (R u54 Z2795 54) u56 56),Z6732,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨Z271,(R Z4315 u93 93),Z271,Z271⟩,⟨(R u84 Z1002 84),(R Z5258 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R Z5757 u117 117),Z1894,Z1894⟩,⟨(R u126 Z3195 126),(R Z6842 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,(R Z4498 u117 117),Z440,Z440⟩,⟨(R (R Z1207 u20 20) u56 56),Z5367,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6030,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3454,(R Z6992 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z618,(R Z4922 u86 86),Z618,Z618⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5489,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2495 104),(R Z6364 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3710,Z7294,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4204 u86 86),(R Z7703 u116 116),(R u1 Z41 1)⟩,⟨Z800,(R Z5198 u86 86),Z800,Z800⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z6756,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4362,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1034,(R Z5279 u86 86),Z1034,Z1034⟩,⟨(R u104 Z1952 104),(R Z5792 u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z481 76),Z4583,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),(R Z5393 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2269 108),Z6108,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3521,(R Z7051 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z654,Z4945,Z654,Z654⟩,⟨(R u126 Z1545 126),(R Z5522 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,⟨Z3806,Z7404,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4234 u86 86),(R Z7774 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R Z5216 u86 86),Z859,Z859⟩,⟨Z1791,(R Z5676 u117 117),Z1791,Z1791⟩,⟨(R u121 Z2962 121),(R Z6783 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4405 u93 93) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1083 54),(R (R Z5303 u86 86) u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5824 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3352,(R Z6915 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),Z4624,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R Z5425 u93 93),Z1358,Z1358⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6200,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3575,(R Z7105 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z693,(R Z4971 u93 93),Z693,Z693⟩,⟨Z1606,(R Z5549 u93 93),Z1606,Z1606⟩,⟨Z2635,(R (R Z6564 u28 28) u116 116),Z2635,Z2635⟩,⟨Z3861,(R Z7472 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4056 u86 86),(R (R Z7595 u28 28) u116 116),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z5005,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5589,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2723 54),Z6716,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4282,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z5242 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1851 104),Z5726,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4453 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5344,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z5984,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,(R Z6961 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4676,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1421,Z5458,Z1421,Z1421⟩,⟨(R u126 Z2394 126),Z6304,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3649,(R Z7192 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4102,(R (R Z7650 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5612,Z1734,Z1734⟩,⟨(R u63 Z2839 63),Z6740,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z295,Z4322,Z295,Z295⟩,⟨(R u84 Z1010 84),(R Z5262 u86 86),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R Z5764 u117 117),Z1902,Z1902⟩,⟨(R u126 Z3202 126),Z6850,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z460,Z4514,Z460,Z460⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5374,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2173 108),Z6044,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3471,(R Z7000 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z625,(R Z4926 u86 86),Z625,Z625⟩,⟨(R u84 Z1438 84),Z5501,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,⟨Z3716,Z7299,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4212 u86 86),(R Z7735 u28 28),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R Z5202 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,(R Z5639 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2947 57),Z6763,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4374 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z5285 u86 86),Z1046,Z1046⟩,⟨(R u104 Z1963 104),(R Z5798 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3321,Z6888,Z3321,Z3321⟩⟩,⟨⟨Z486,Z4594,Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5399 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2273 108),Z6124,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3545,Z7059,Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4953,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1557 63),(R Z5527 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u54 Z2579 54),Z6472,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3824,(R Z7421 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4238 u86 86) u117 117),(R Z7796 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z5222 u86 86) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6787,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4415 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5314,Z1129,Z1129⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5838,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3359,(R Z6922 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z535,(R Z4634 u117 117),Z535,Z535⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨(R u47 Z2310 47),(R Z6228 u116 116),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3593,Z7121,Z3593,Z3593⟩⟩,⟨⟨Z700,Z4979,Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5554 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6580,Z2655,Z2655⟩,⟨Z3866,(R Z7502 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R Z7603 u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R Z5017 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5593,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6721 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4289,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R Z5248 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5738,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z3069 u127 127),(R Z6829 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4470,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5348 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),(R Z5992 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,(R Z6972 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4687,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1425 84),(R Z5469 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6320,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3661,Z7220,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R Z7658 u116 116),(R u65 Z33 65)⟩,⟨(R u76 Z790 76),Z5042,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1744,Z5618,Z1744,Z1744⟩,⟨(R u120 Z2857 120),Z6748,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4340,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5269 u86 86),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1922 u117 117),Z5774,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6857,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4548,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2200 47),Z6060,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3498,Z7008,Z3498,Z3498⟩⟩,⟨⟨Z638,(R Z4931 u86 86),Z638,Z638⟩,⟨Z1461,(R Z5512 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3757,Z7323,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u86 86),(R (R Z7746 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),(R (R Z5208 u86 86) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z5659 u117 117),Z1767,Z1767⟩,⟨(R u121 Z2954 121),Z6768,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4386 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5290 u86 86),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5807 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6892,Z3325,Z3325⟩⟩,⟨⟨Z512,Z4603,Z512,Z512⟩,⟨Z1331,(R Z5413 u117 117),Z1331,Z1331⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6168,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩,⟨⟨Z683,Z4958,Z683,Z683⟩,⟨Z1584,(R Z5535 u93 93),Z1584,Z1584⟩,⟨(R Z2611 u118 118),Z6500,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3835,(R Z7442 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4247 u86 86),Z7822,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5226 u86 86) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6798,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4427,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5327 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5858 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3376,Z6926,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z4644,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1374,Z5435,Z1374,Z1374⟩,⟨(R Z2344 u111 111),Z6244,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3613,(R (R Z7135 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z704,Z4983,Z704,Z704⟩,⟨Z1639,(R Z5560 u93 93),Z1639,Z1639⟩,⟨(R Z2660 u116 116),Z6608,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3881,Z7513,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,Z7617,(R u65 Z21 65)⟩,⟨Z768,Z5023,Z768,Z768⟩,⟨(R u65 Z1701 65),Z5599,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6725,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z267,(R Z4300 u117 117),Z267,Z267⟩,⟨(R u84 Z997 84),(R Z5252 u86 86),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1883,(R Z5748 u117 117),Z1883,Z1883⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6837 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,(R Z5359 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z6980 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z605,Z4704,Z605,Z605⟩,⟨(R u84 Z1429 84),Z5481,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u47 Z2423 47),Z6348,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3668,(R Z7256 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4195 u86 86),(R Z7690 u28 28),(R u1 Z37 1)⟩,⟨(R u76 Z796 76),(R (R Z5194 u86 86) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1754,Z5625,Z1754,Z1754⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6752,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4348,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1023,(R (R Z5273 u86 86) u117 117),Z1023,Z1023⟩,⟨Z1931,(R Z5784 u117 117),Z1931,Z1931⟩,⟨(R u126 Z3303 126),(R Z6867 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4562,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),(R Z5386 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),Z6080,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3505,Z7021,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u93 93),Z4937,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7361 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4227 u86 86),(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z5212 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5670,Z1773,Z1773⟩,⟨(R u121 Z2958 121),Z6772,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4394 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R Z5296 u86 86),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,(R Z6899 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z519,Z4615,Z519,Z519⟩,⟨Z1339,(R Z5421 u93 93),Z1339,Z1339⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6184,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3569,Z7075,Z3569,Z3569⟩⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2620,Z6532,Z2620,Z2620⟩,⟨Z3854,Z7454,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4260 u93 93),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z915 u86 86),(R (R (R Z5231 u86 86) u93 93) u117 117),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1834,(R Z5703 u117 117),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6807,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4436,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5332 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5962,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3385,Z6937,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z578 76),Z4654,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1384,(R Z5439 u117 117),Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z6260,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3618,(R Z7150 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z713 7),Z4991,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R Z5566 u93 93),Z1654,Z1654⟩,⟨(R Z2664 u116 116),(R Z6648 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3886,(R Z7568 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3955,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5582 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2680,Z6713,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4278,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),(R Z5238 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5721 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨(R u71 Z1163 71),Z5341,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5976,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,(R Z6949 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),Z4667,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1391,(R Z5450 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6292,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,(R Z7172 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4095,(R Z7641 u116 116),(R u65 Z26 65)⟩,⟨(R Z779 u12 12),Z5030,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,Z5609,Z1724,Z1724⟩,⟨Z2825,Z6733,Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4316 u93 93),Z288,Z288⟩,⟨(R u84 Z1004 84),(R Z5259 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,Z5759,Z1895,Z1895⟩,⟨(R u126 Z3198 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z446,(R Z4500 u117 117),Z446,Z446⟩,⟨(R u84 Z1213 84),(R Z5369 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3456,(R Z6994 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z620,(R (R Z4923 u86 86) u93 93),Z620,Z620⟩,⟨(R u84 Z1435 84),(R Z5490 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6368,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3712,Z7295,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4206 u86 86),Z7705,(R u1 Z42 1)⟩,⟨(R u76 Z803 76),(R Z5199 u86 86),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1759,Z5633,Z1759,Z1759⟩,⟨(R u57 Z2941 57),Z6757,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,(R Z5280 u86 86),Z1038,Z1038⟩,⟨(R u104 Z1954 104),Z5794,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z482 76),Z4590,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1282 u93 93),Z5395,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2270 108),Z6112,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3522,Z7055,Z3522,Z3522⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R (R Z1547 u86 86) u93 93),(R Z5523 u93 93),(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u54 Z2572 54),Z6460,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3817,(R Z7409 u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4235 u86 86),(R Z7780 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z5217 u86 86),Z864,Z864⟩,⟨Z1805,Z5680,Z1805,Z1805⟩,⟨(R u121 Z2963 121),Z6784,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4407 u93 93) u117 117),Z334,Z334⟩,⟨Z1088,(R Z5305 u86 86),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5826,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z6916,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z526 76),Z4626,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1363 u28 28),(R Z5426 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6204,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3579,(R Z7108 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z695,(R Z4973 u93 93),Z695,Z695⟩,⟨Z1614,(R Z5551 u93 93),Z1614,Z1614⟩,⟨Z2637,(R Z6568 u28 28),Z2637,Z2637⟩,⟨Z3862,(R Z7491 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R Z7596 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R Z5008 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5590,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2725 54),Z6718,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4283,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5243 u86 86) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1853 108),(R Z5728 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z3058 121),Z6820,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4456 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z5986,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z6962,Z3425,Z3425⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4678 u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1422 84),(R Z5460 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u47 Z2402 47),Z6308,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3651,Z7195,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R Z7651 u28 28),(R u65 Z30 65)⟩,⟨(R u76 Z785 76),Z5036,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1735,(R Z5613 u117 117),Z1735,Z1735⟩,⟨(R u63 Z2840 63),Z6741,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4324,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1013 84),(R Z5263 u86 86),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨(R u126 Z3203 126),(R Z6854 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4530,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z5375,Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6048,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3472,Z7002,Z3472,Z3472⟩⟩,⟨⟨Z626,(R Z4927 u86 86),Z626,Z626⟩,⟨(R u76 Z1439 76),(R Z5504 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z6400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z7300,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u86 86),(R (R Z7739 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R Z5203 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5643 u117 117),Z1763,Z1763⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6764,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4376 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,(R Z5286 u86 86),Z1047,Z1047⟩,⟨(R u104 Z1965 104),Z5800,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨(R (R Z1312 u28 28) u58 58),Z5401,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2274 108),Z6128,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3546,Z7060,Z3546,Z3546⟩⟩,⟨⟨Z679,Z4954,Z679,Z679⟩,⟨Z1558,(R (R Z5528 u93 93) u117 117),Z1558,Z1558⟩,⟨Z2596,(R Z6488 u116 116),Z2596,Z2596⟩,⟨Z3825,(R Z7424 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4239 u86 86) u117 117),Z7797,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5223 u86 86) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1815,Z5687,Z1815,Z1815⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z5320,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5839 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3372,Z6923,Z3372,Z3372⟩⟩,⟨⟨Z538,(R Z4636 u117 117),Z538,Z538⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),Z6232,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3594,(R Z7126 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z701,Z4980,Z701,Z701⟩,⟨Z1633,(R (R Z5555 u93 93) u117 117),Z1633,Z1633⟩,⟨Z2657,(R Z6596 u116 116),Z2657,Z2657⟩,⟨Z3868,Z7503,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4072,Z7605,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5594 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2745 u61 61),Z6722,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,Z4296,Z247,Z247⟩,⟨Z958,(R Z5249 u86 86),Z958,Z958⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨Z3071,Z6830,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z5354,Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5996,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,Z6973,Z3441,Z3441⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4688,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1426 76),Z5474,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6324,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3663,(R Z7225 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R Z7671 u116 116),(R u65 Z34 65)⟩,⟨(R u76 Z791 76),(R Z5043 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1746,Z5619,Z1746,Z1746⟩,⟨(R u120 Z2858 120),Z6749,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5270 u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1923 u117 117),(R Z5775 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6861 u116 116),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z470 76),Z4554,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1250 57),Z5383,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 Z2202 47),(R Z6064 u28 28),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3500,Z7009,Z3500,Z3500⟩⟩,⟨⟨(R Z646 u93 93),(R Z4932 u86 86),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1464,(R Z5513 u93 93),Z1464,Z1464⟩,⟨(R u57 Z2521 57),(R Z6412 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3759,(R Z7353 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4221 u86 86),(R Z7747 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z5209 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,Z5666,Z1768,Z1768⟩,⟨(R u121 Z2955 121),(R Z6769 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4387 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z5292 u86 86),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5809,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),Z4604,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1336,(R Z5418 u93 93),Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z6172,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3563,(R Z7072 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z684,Z4959,Z684,Z684⟩,⟨Z1585,(R Z5537 u93 93),Z1585,Z1585⟩,⟨(R (R Z2612 u116 116) u118 118),Z6508,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3839,(R Z7444 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4248 u86 86),(R Z7832 u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z905 84),(R (R Z5227 u86 86) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z5696,Z1821,Z1821⟩,⟨(R u57 Z3020 57),Z6800,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4431,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5328 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5864 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z4650,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z5436,Z1375,Z1375⟩,⟨(R Z2345 u111 111),Z6248,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3614,(R Z7136 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨Z1640,(R Z5561 u93 93),Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z6624 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3882,(R Z7520 u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R Z7621 u116 116),(R u65 Z22 65)⟩,⟨Z772,Z5024,Z772,Z772⟩,⟨(R u65 Z1704 65),Z5600,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6729 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z268,Z4306,Z268,Z268⟩,⟨(R u84 Z998 84),(R Z5253 u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z5753,Z1885,Z1885⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6839 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),Z5361,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z606,(R Z4715 u117 117),Z606,Z606⟩,⟨(R u76 Z1430 76),Z5482,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3670,Z7258,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4196 u86 86),(R Z7691 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z797 76),(R Z5195 u86 86),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1755,Z5626,Z1755,Z1755⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6753,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4350,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1025,(R Z5275 u86 86),Z1025,Z1025⟩,⟨(R u54 Z1934 54),Z5789,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6868,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4566,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),(R Z6096 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3506,(R Z7025 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z651 u93 93),Z4941,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5517 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z7363,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4228 u86 86),(R (R Z7757 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),(R Z5213 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨(R u121 Z2959 121),Z6773,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4399 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z5298 u86 86),Z1079,Z1079⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5819 u117 117),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3339,Z6900,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z520 76),Z4616,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1340,(R Z5422 u93 93),Z1340,Z1340⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6188,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3570,Z7076,Z3570,Z3570⟩⟩,⟨⟨Z690,(R Z4966 u93 93),Z690,Z690⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5545 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2623,(R Z6536 u28 28),Z2623,Z2623⟩,⟨Z3858,(R Z7459 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4263,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z917,(R (R Z5233 u86 86) u93 93),Z917,Z917⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5713 u117 117),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6808 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4439,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5333 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2078 104),Z5964,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3386,Z6938,Z3386,Z3386⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4658 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1386,Z5441,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z6264,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3619,Z7152,Z3619,Z3619⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4992,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1655,(R Z5567 u93 93),Z1655,Z1655⟩,⟨Z2665,Z6652,Z2665,Z2665⟩,⟨Z3931,Z7571,Z3931,Z3931⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33902 ok33902)
