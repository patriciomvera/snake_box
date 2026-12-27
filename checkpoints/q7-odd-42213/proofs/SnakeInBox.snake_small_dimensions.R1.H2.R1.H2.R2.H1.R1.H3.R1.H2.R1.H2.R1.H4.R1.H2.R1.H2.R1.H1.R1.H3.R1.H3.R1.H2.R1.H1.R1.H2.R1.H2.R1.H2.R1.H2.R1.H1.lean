import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2612792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884494345342271550) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (lf 1646665) (lf 105785658228184424664121374)) (node (node (lf 756683911430455428) (lf 3211569) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745419407) (lf 16108052592) (lf 11745419407) (lf 11745419407)) (lf 7449747535) (lf 1062977070576468132)) (node (node (lf 1302675) (lf 3342701) (lf 1302675) (lf 1302675)) (lf 1531963) (lf 14430134419) (lf 1957999)) (node (node (lf 12819095707) (lf 116558836432926) (lf 12819095707) (lf 12819095707)) (lf 140200551768223) (lf 14832853203) (lf 2056403))) (node (node (node (lf 2483101701) (lf 141303419248833) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 14228676692) (lf 792726454291169416) (lf 792726454291169416)) (lf 128107668906183) (lf 140202699579551)) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 14966972559) (lf 1071984270166769830)) (node (node (lf 10404369013426366930962) (lf 3473785) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 8117540287063797563540) (lf 140203773452495)) (node (node (lf 53330676293661) (lf 1597475) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620231053472) (lf 53332555702301) (lf 2007253))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430754) (lf 126457259802696) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1679555) (lf 12986944728738332016672)) (node (node (lf 7674638256168252850316) (lf 3375445) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 123709085573321) (lf 132506789404873)) (node (node (lf 51131384602653) (lf 3539327) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472877) (lf 48934106603593) (lf 132507192107217)) (node (node (lf 1008894837821505680) (lf 983075) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13758963909) (lf 123709890928797) (lf 8523833435))) (node (node (node (lf 2751537159) (lf 3440925) (lf 2751537159) (lf 2751537159)) (node (lf 15906349229) (lf 15772336214) (lf 15906349229) (lf 15906349229)) (lf 5167947789) (lf 141302345441489)) (node (node (lf 5704491029) (lf 3318163) (lf 5704491029) (lf 5704491029)) (lf 1098981675319574692) (lf 8855446076609906966728) (lf 1941613)) (node (node (lf 8117288054694580748428) (lf 116558702215196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11732417495893935505438) (lf 8120967257) (lf 1007735)) (node (node (lf 12148088997) (lf 131952670539816) (lf 12148088997) (lf 12148088997)) (lf 56630687948871) (lf 69825498701915) (lf 139105067180253)))) (node (node (node (node (lf 1106053) (lf 1153061709118423230) (lf 1106053) (lf 1106053)) (node (lf 3288670247) (lf 109964048269376) (lf 3288670247) (lf 3288670247)) (lf 57729796874311) (lf 123710025195679)) (node (node (lf 42333143965709) (lf 3506485) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 16913358972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5302181903) (lf 1892455)) (node (node (lf 14429708423) (lf 3309935) (lf 14429708423) (lf 14429708423)) (lf 12685107379) (lf 51132995625029) (lf 69826572574799)) (node (node (lf 2214846493) (lf 10604077086) (lf 2214846493) (lf 2214846493)) (lf 106115691421873) (lf 14698569883) (lf 1728691))) (node (node (node (lf 4630814725) (lf 3162371) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957384) (lf 15436636262) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119311039013001) (lf 9371954918371161194654)) (node (node (lf 96217938927759) (lf 3408201) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 53331750412361) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 9003002018649834291348) (lf 8855513644349823500462)) (node (node (lf 53330676293649) (lf 14227767331) (lf 53330676293649) (lf 53330676293649)) (lf 680003) (lf 68725718556701) (lf 8121147495))) (node (node (node (lf 4765048839) (lf 3293455) (lf 4765048839) (lf 4765048839)) (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 1794255) (lf 123710025212065)) (node (node (lf 1220755) (lf 3490133) (lf 1220755) (lf 1220755)) (lf 12148170899) (lf 123709085573265) (lf 16175145129)) (node (node (lf 85837127663781805736230924) (lf 92368640737296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971869) (lf 66526963769431) (lf 141303419347153)) (node (node (lf 811043) (lf 17046683683) (lf 811043) (lf 811043)) (lf 13490495621) (lf 139103053717709) (lf 16980598971))) (node (node (node (lf 4899020805) (lf 3178789) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 126458870415456) (lf 3288719399) (lf 3288719399)) (lf 15906513101) (lf 9445746397716005191840)) (node (node (lf 46732801187861) (lf 3473761) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319459988) (lf 8855446076609906933904) (lf 13429734148749316948012)) (node (node (lf 8117414157133615890572) (lf 10469859356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575599) (lf 123709622509769) (lf 1007715)) (node (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (lf 118211393167559) (lf 53332690001951) (lf 139104127525053)))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 126456722931776) (lf 7046766601) (lf 7046766601)) (lf 99135164195684672269221896) (lf 140202833862863)) (node (node (lf 95118293082253) (lf 3211583) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688721) (lf 138554572243056) (lf 62125695688721) (lf 62125695688721)) (lf 14027448519) (lf 108203214755541699262988326)) (node (node (lf 2214764553) (lf 3482023) (lf 2214764553) (lf 2214764553)) (lf 9224227824150620029082) (lf 102762974726248130400632852) (lf 110620845065368920025317422)) (node (node (lf 4362346527) (lf 138549069316126) (lf 4362346527) (lf 4362346527)) (lf 141300197744817) (lf 68725987057755) (lf 8121131093))) (node (node (node (lf 13221568645) (lf 3293443) (lf 13221568645) (lf 13221568645)) (node (lf 1433773) (lf 983107) (lf 1433773) (lf 1433773)) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 927837190414786694) (lf 3162443) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766673) (lf 62127843418185) (lf 57731273269289)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 12617996333166656897094) (lf 62129856946281)) (node (node (lf 106113677910161) (lf 15033720928) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 123709890978005) (lf 7986798679))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 15772319828) (lf 11879686309) (lf 11879686309)) (lf 1053962173398220994) (lf 141302345490641)) (node (node (lf 1269907) (lf 3424599) (lf 1269907) (lf 1269907)) (lf 1482805) (lf 114912724066449) (lf 893035)) (node (node (lf 121506572230797) (lf 15771762704) (lf 121506572230797) (lf 121506572230797)) (lf 9298023808194401632412) (lf 8120901719) (lf 8892402629997261095088)) (node (node (lf 1859747) (lf 13087604776) (lf 1859747) (lf 1859747)) (lf 14295801989) (lf 9298167940976811344076) (lf 9372081034554964132026))) (node (node (node (lf 79791760605864921497911300) (lf 3375401) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 15033368672) (lf 7449468967) (lf 7449468967)) (lf 13758931085) (lf 1859683)) (node (node (lf 99516339626117) (lf 3228003) (lf 99516339626117) (lf 99516339626117)) (lf 532533) (lf 6107603027) (lf 16175177901)) (node (node (lf 52231030431771) (lf 138548935098396) (lf 52231030431771) (lf 52231030431771)) (lf 140200686117039) (lf 123159866687688) (lf 811059)) (node (node (lf 10846892702916925472774) (lf 116560312827956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 118210990497927) (lf 69825364451415) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597587) (lf 141304358772929) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 12885884992) (lf 128104984289447) (lf 128104984289447)) (lf 114912455614661) (lf 122610245099679)) (node (node (lf 112711552966797) (lf 3408193) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695639569) (lf 139654889193596) (lf 62125695639569) (lf 62125695639569)) (lf 14966972615) (lf 131407143297191)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 121510599237843) (lf 132507192058031)) (node (node (lf 2214830097) (lf 12080021539) (lf 2214830097) (lf 2214830097)) (lf 869299194305052832) (lf 53332555767885) (lf 7852433461))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 1433763) (lf 17047249022) (lf 1433763) (lf 1433763)) (lf 8560262142083443753096) (lf 12986944728738600517712)) (node (node (lf 82209907429036952849072140) (lf 3293515) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607913) (lf 53331750363153) (lf 66527500509225)) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 14564384967) (lf 13577312605488510992432)) (node (node (lf 123705863938193) (lf 1335403) (lf 123705863938193) (lf 123705863938193)) (lf 46734143692805) (lf 121510733455517) (lf 2056315))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 7315529805) (lf 123709890961569)) (node (node (lf 3556941843) (lf 3440987) (lf 3556941843) (lf 3556941843)) (lf 93091568025196665124454420) (lf 132506252353737) (lf 1941739)) (node (node (lf 121508719763613) (lf 92369446043676) (lf 121508719763613) (lf 121508719763613)) (lf 69823350956091) (lf 5973385289) (lf 974965)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (lf 56630151028807) (lf 9298154428528259072156) (lf 14020088513050675216444))) (node (node (node (lf 92918464454789) (lf 3195179) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819243183) (lf 15772467302) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898083468) (lf 15906709669)) (node (node (lf 810733704834072708) (lf 3457383) (lf 810733704834072708) (lf 810733704834072708)) (lf 532521) (lf 14430150867) (lf 16980484301)) (node (node (lf 10805829787) (lf 98966650126366) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 6241869851) (lf 2007267)) (node (node (lf 11342766215) (lf 12080472116) (lf 11342766215) (lf 11342766215)) (lf 7896134315035445444742) (lf 52232641437727) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 139650057355316) (lf 15503515783) (lf 15503515783)) (lf 44535120453701) (lf 105785658223678075989245982)) (node (node (lf 900799099506311300) (lf 3375413) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 983147) (lf 16040452263) (lf 16040452263)) (lf 5436465167) (lf 1099005867595432100)) (node (node (lf 14429708435) (lf 3211631) (lf 14429708435) (lf 14429708435)) (lf 4228358203) (lf 14698569875) (lf 69826572574823)) (node (node (lf 14966579343) (lf 117658348077086) (lf 14966579343) (lf 14966579343)) (lf 1581121) (lf 16846135515) (lf 2056371))) (node (node (node (lf 4630585349) (lf 1157564759124345056) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 14362894422) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128106595147913) (lf 140202699514015)) (node (node (lf 9961593105863934074886) (lf 3211591) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030849705) (lf 16040714383) (lf 1071983720075411622)) (node (node (lf 87421711769747) (lf 3506553) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 9003002018649834406036) (lf 140203773452463)) (node (node (lf 4362346513) (lf 1597603) (lf 4362346513) (lf 4362346513)) (lf 1153027620096835744) (lf 68725987057693) (lf 2007221))) (node (node (node (lf 1006706695) (lf 3227913) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 15772221512) (lf 1417261) (lf 1417261)) (lf 1794253) (lf 12986944727638820388896)) (node (node (lf 7674638256168252850312) (lf 3391829) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 132505178595529) (lf 132506789404841)) (node (node (lf 85835946946058649289785356) (lf 85771570872336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 66526426882133) (lf 132507192107185)) (node (node (lf 1335331) (lf 1335416) (lf 1335331) (lf 1335331)) (lf 112713432342661) (lf 139103322218701) (lf 8523833403))) (node (node (node (lf 4899020807) (lf 3522845) (lf 4899020807) (lf 4899020807)) (node (lf 15906218125) (lf 131955757547606) (lf 15906218125) (lf 15906218125)) (lf 7315496973) (lf 141302345441441)) (node (node (lf 3556941829) (lf 3375457) (lf 3556941829) (lf 3556941829)) (lf 1098981675319574676) (lf 8265082710607389065360) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 117658213859356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575611) (lf 8120901705) (lf 974947)) (node (node (lf 11342749829) (lf 11275272232) (lf 11342749829) (lf 11342749829)) (lf 56630687883271) (lf 53332690034719) (lf 139105067180221)))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 116561118134336) (lf 2751782921) (lf 2751782921)) (lf 44535120453641) (lf 123710025162959)) (node (node (lf 9887797121270329483268) (lf 3522869) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 17046683755) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 61029942616135)) (node (node (lf 1761439) (lf 3375473) (lf 1761439) (lf 1761439)) (lf 12685107355) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 18144022470673) (lf 15771877406) (lf 18144022470673) (lf 18144022470673)) (lf 106115691421857) (lf 9224371956933029675162) (lf 1126034062429536434))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881915941000) (lf 1597547) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 128107132035209) (lf 9371954918371161129118)) (node (node (lf 113810124972175) (lf 3424585) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 62127843434569) (lf 62129454243881)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 95507501207548606221221916) (lf 1761367) (lf 9372026984762365821102)) (node (node (lf 88521357631633) (lf 14228414548) (lf 88521357631633) (lf 88521357631633)) (lf 811075) (lf 68725718491165) (lf 8121147479))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 117661971955796) (lf 3020201997) (lf 3020201997)) (lf 1925327) (lf 123710025179345)) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 132505178595473) (lf 15638012073)) (node (node (lf 88521223397525) (lf 98965710602256) (lf 88521223397525) (lf 88521223397525)) (lf 139100905906333) (lf 6510288983) (lf 132507057660081)) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (lf 14295867589) (lf 121510330736797) (lf 17114816731))) (node (node (node (lf 2751602697) (lf 3227941) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 15033262176) (lf 4228259887) (lf 4228259887)) (lf 14027432077) (lf 9445746397716005126304)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 1564851) (lf 8855446076609772716176) (lf 13429788191944845393964)) (node (node (lf 1302559) (lf 15771861020) (lf 1302559) (lf 1302559)) (lf 12953575583) (lf 123709622493385) (lf 1007699)) (node (node (lf 12148056197) (lf 12080144436) (lf 12148056197) (lf 12148056197)) (lf 127007486189767) (lf 69825498701903) (lf 9445872513900345131228)))) (node (node (node (node (lf 1335431) (lf 141304359002305) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 12885778496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 99135754527523827993837576) (lf 123710025097375)) (node (node (lf 112710479126669) (lf 3244351) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 14966989007) (lf 108203214782563847118569510)) (node (node (lf 172041) (lf 3506545) (lf 172041) (lf 172041)) (lf 1548349) (lf 102762974708232082422267924) (lf 110621361578709332567638062)) (node (node (lf 6509830175) (lf 139648580960286) (lf 6509830175) (lf 6509830175)) (lf 106115557105825) (lf 53332555816989) (lf 8121131061))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 1417379) (lf 1597560) (lf 1417379) (lf 1417379)) (lf 8560226109437932765320) (lf 53332690051153)) (node (node (lf 927837191354310790) (lf 3195211) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607917) (lf 62128917192781) (lf 66528037642313)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 12618104422856315822162) (lf 62129856946257)) (node (node (lf 123705863954577) (lf 15435874339) (lf 123705863954577) (lf 123705863954577)) (lf 1859779) (lf 139103322218715) (lf 8121147497))) (node (node (node (lf 1171591) (lf 3408153) (lf 1171591) (lf 1171591)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 141302345490593)) (node (node (lf 1728659) (lf 3473751) (lf 1728659) (lf 1728659)) (lf 4094074931) (lf 132506252353741) (lf 909419)) (node (node (lf 103914654638229) (lf 9664659472) (lf 103914654638229) (lf 103914654638229)) (lf 9298010295745849426076) (lf 66526963769429) (lf 9445818464107209818288)) (node (node (lf 1351717) (lf 109962437656616) (lf 1351717) (lf 1351717)) (lf 7822338331541218279556) (lf 8265136760400524181660) (lf 2072701))) (node (node (node (lf 92918464454791) (lf 3408169) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228243471) (lf 138553498501216) (lf 4228243471) (lf 4228243471)) (lf 15906611405) (lf 13060772241828601151522)) (node (node (lf 117108525670533) (lf 3359079) (lf 117108525670533) (lf 117108525670533)) (lf 434217) (lf 5704933395) (lf 139104396091597)) (node (node (lf 10551960966121102983182) (lf 139648446742556) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 140200686117023) (lf 123159866671304) (lf 679987)) (node (node (lf 11745435815) (lf 117659824472116) (lf 11745435815) (lf 11745435815)) (lf 127007083520135) (lf 52232909938719) (lf 9335178535360133824700)))) (node (node (node (node (lf 873787397950718084) (lf 141304224686305) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121808009) (lf 138551351017536) (lf 97318121808009) (lf 97318121808009)) (lf 119310502125765) (lf 140202699612319)) (node (node (lf 774704907479523460) (lf 3440961) (lf 774704907479523460) (lf 774704907479523460)) (lf 62126769446929) (lf 16040714439) (lf 1071984270166999238)) (node (node (lf 17044376608787) (lf 3408249) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 117112149942421) (lf 140203907735759)) (node (node (lf 4362346525) (lf 12080930868) (lf 4362346525) (lf 4362346525)) (lf 1153027620231151792) (lf 68725987057749) (lf 2072821))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 1532079) (lf 116561655005256) (lf 1532079) (lf 1532079)) (lf 647245) (lf 106389051217826615441096736)) (node (node (lf 6493974569610265067656) (lf 3342667) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 62127843385361) (lf 16175145191)) (node (node (lf 33537319477275) (lf 3408255) (lf 33537319477275) (lf 33537319477275)) (lf 106115557138589) (lf 999917878962176198) (lf 13577312605488510795824)) (node (node (lf 123708011454621) (lf 1925283) (lf 123708011454621) (lf 123708011454621)) (lf 11953832472922519257092) (lf 139103053766813) (lf 8523849851))) (node (node (node (lf 13356032135) (lf 3522841) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 123159664394326) (lf 11611185293) (lf 11611185293)) (lf 5436448781) (lf 141302345474257)) (node (node (lf 5704425491) (lf 3178845) (lf 5704425491) (lf 5704425491)) (lf 103915996881045) (lf 123709085524113) (lf 1958123)) (node (node (lf 121506572181645) (lf 98966515908636) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956063) (lf 8120901717) (lf 1007733)) (node (node (lf 95119098552453) (lf 126455112319016) (lf 95119098552453) (lf 95119098552453)) (lf 56630687899719) (lf 9298167940976408625308) (lf 14020088513050138345532))) (node (node (node (lf 110510650499205) (lf 3244331) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702671) (lf 131956831289446) (lf 11879702671) (lf 11879702671)) (lf 1695823) (lf 15906414757)) (node (node (lf 954848892909928580) (lf 3506535) (lf 954848892909928580) (lf 954848892909928580)) (lf 8120705065) (lf 14698586323) (lf 16980484269)) (node (node (lf 122606352326811) (lf 105563719991326) (lf 122606352326811) (lf 122606352326811)) (lf 12819226783) (lf 6376087579) (lf 2007251)) (node (node (lf 15503532199) (lf 15772057652) (lf 15503532199) (lf 15503532199)) (lf 8486430125394151096454) (lf 69825364418591) (lf 14093884496544902529086))))) (node (node (node (node (node (lf 155655) (lf 1153061709118554334) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 12885450816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729259987013) (lf 123710025195735)) (node (node (lf 900812293645844612) (lf 3391797) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040583343) (lf 1925240) (lf 16040583343) (lf 16040583343)) (lf 6375989319) (lf 1099008066618687652)) (node (node (lf 1761427) (lf 3244399) (lf 1761427) (lf 1761427)) (lf 8254890043) (lf 8043744303020015894674) (lf 62129856897103)) (node (node (lf 8191210140627843104910) (lf 123155906297886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356260897) (lf 14832853147) (lf 1859795))) (node (node (node (lf 2483134469) (lf 1157564759124345024) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 15033172035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455598217) (lf 9371954918371161194702)) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 8781650092566125265038) (lf 1908841)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 9002984002601856041108) (lf 131407143362735)) (node (node (lf 6509830161) (lf 13422362659) (lf 6509830161) (lf 6509830161)) (lf 565315) (lf 68725718556749) (lf 16443416757))) (node (node (node (lf 4764803079) (lf 3244301) (lf 4764803079) (lf 4764803079)) (node (lf 4094042157) (lf 131954818023496) (lf 4094042157) (lf 4094042157)) (lf 1925325) (lf 123710025212121)) (node (node (lf 7674638256168252833928) (lf 3424597) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482931) (lf 114912858284177) (lf 128108608430249)) (node (node (lf 85837127537679366701088780) (lf 86871082516496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103915996946589) (lf 5973401685) (lf 141303419363537)) (node (node (lf 303139) (lf 16912449571) (lf 303139) (lf 303139)) (lf 14295834821) (lf 123709890863261) (lf 17114833147))) (node (node (node (lf 1140924421) (lf 3440927) (lf 1140924421) (lf 1140924421)) (node (lf 8707709976289488437388) (lf 14362280022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027432133) (lf 9445746397716005191888)) (node (node (lf 5704425477) (lf 3408225) (lf 5704425477) (lf 5704425477)) (lf 1098977826827436180) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 8117414157133615939724) (lf 123155772080156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405471) (lf 123709622509781) (lf 974931)) (node (node (lf 99517413499013) (lf 138549740404776) (lf 99517413499013) (lf 99517413499013)) (lf 98530627489893313900199942) (lf 53332690001999) (lf 141304224653501)))) (node (node (node (node (lf 1335429) (lf 1148555359906676926) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 117660629778496) (lf 3288670217) (lf 3288670217)) (lf 44535120437257) (lf 140202833862871)) (node (node (lf 86321394720901) (lf 3178813) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622097) (lf 17047576702) (lf 35737416622097) (lf 35737416622097)) (lf 7449731087) (lf 108203214782563847118798918)) (node (node (lf 1761415) (lf 3441009) (lf 1761415) (lf 1761415)) (lf 16845873339) (lf 102762974726248130400632900) (lf 69826438291535)) (node (node (lf 53328528793629) (lf 131951999451166) (lf 53328528793629) (lf 53328528793629)) (lf 141300197744829) (lf 1810525) (lf 2007157))) (node (node (node (lf 10000343173) (lf 3227907) (lf 10000343173) (lf 10000343173)) (node (lf 876591) (lf 1925315) (lf 876591) (lf 876591)) (lf 128107668906121) (lf 9371954918370892693662)) (node (node (lf 113811198713999) (lf 3457353) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 62128917192783) (lf 66527500755017)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 52232641470535) (lf 9372022478413690945710)) (node (node (lf 106113677910173) (lf 14362001443) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 105180088500219139439820828) (lf 8523800679))) (node (node (node (lf 1122439) (lf 3358995) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 123159530176596) (lf 7315365933) (lf 7315365933)) (lf 1794243) (lf 141302345490649)) (node (node (lf 12013707411) (lf 3359063) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 123709085556937) (lf 132506789159081)) (node (node (lf 103914654638235) (lf 105562780467216) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401697964) (lf 66526426882121) (lf 9445818464107210014928)) (node (node (lf 1368227) (lf 98967321215016) (lf 1368227) (lf 1368227)) (lf 117111747289221) (lf 139103053717661) (lf 17114816699))) (node (node (node (lf 4899086345) (lf 3227943) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 15772418144) (lf 7449485359) (lf 7449485359)) (lf 14832738501) (lf 9445746397715736690848)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 1564839) (lf 1728595) (lf 16980517101)) (node (node (lf 52231030448159) (lf 131951865233436) (lf 52231030448159) (lf 52231030448159)) (lf 17114341567) (lf 123159866687700) (lf 1007667)) (node (node (lf 6641602578041397330052) (lf 13087703092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 113812943986823) (lf 53332689936415) (lf 9445872513900345131196)))) (node (node (node (node (lf 1597575) (lf 141304358904033) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 15772155968) (lf 97318121824421) (lf 97318121824421)) (lf 99135754527527676485877768) (lf 140202833862815)) (node (node (lf 112711552868493) (lf 3309887) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 16912449656) (lf 35737416605713) (lf 35737416605713)) (lf 16040730831) (lf 108203214782563297027211302)) (node (node (lf 729097) (lf 3359091) (lf 729097) (lf 729097)) (lf 33539064504349) (lf 102762974726246480931749908) (lf 140203907735783)) (node (node (lf 53328528793617) (lf 11274616867) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728433) (lf 68725718605909) (lf 8389566549))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1532077) (lf 16913031292) (lf 1532077) (lf 1532077)) (lf 8560262138234951729288) (lf 53332690051105)) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 53331750395921) (lf 66528037642281)) (node (node (lf 981886983818403986) (lf 3539325) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 12618104419557713788998) (lf 62129722695761)) (node (node (lf 123708011454623) (lf 15436374118) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 123709890977949) (lf 8121131113))) (node (node (node (lf 11208351879) (lf 3424537) (lf 11208351879) (lf 11208351879)) (node (lf 11879686285) (lf 14228062292) (lf 11879686285) (lf 11879686285)) (lf 5436448837) (lf 123709890961617)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 123709085556881) (lf 876643)) (node (node (lf 121506840682645) (lf 86871887822876) (lf 121506840682645) (lf 121506840682645)) (lf 9298023808193998979228) (lf 6510288981) (lf 9445818464106941382832)) (node (node (lf 10773096719422698307588) (lf 116559507521576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1630279) (lf 9298167940976811344028) (lf 14020088513050675347548))) (node (node (node (lf 110510650499207) (lf 3506473) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600047) (lf 139653010145376) (lf 7449600047) (lf 7449600047)) (lf 14832738445) (lf 1892579)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 8120606761) (lf 6107619411) (lf 139104396091565)) (node (node (lf 10551960982613844549658) (lf 10940039198) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 12819325087) (lf 1794139) (lf 111830139851395718072385586)) (node (node (lf 96218610196615) (lf 123157382692916) (lf 96218610196615) (lf 96218610196615)) (lf 127008023109831) (lf 69825364451359) (lf 9445872510601273245884)))) (node (node (node (node (lf 1089541) (lf 141304224686273) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 139650862661696) (lf 128104984289445) (lf 128104984289445)) (lf 110514274869385) (lf 140202699579599)) (node (node (lf 918828891648401540) (lf 3547567) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494649641645491191848) (lf 13893165199) (lf 1071984270166999206)) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 121510599237781) (lf 140203907735727)) (node (node (lf 6509830173) (lf 12885426211) (lf 6509830173) (lf 6509830173)) (lf 1153027620231151776) (lf 53332555767837) (lf 16980549845))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 1925295) (lf 117661166649416) (lf 1925295) (lf 1925295)) (lf 12175328519692063703106) (lf 12986944728738600517664)) (node (node (lf 7674566190327676371080) (lf 3359055) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607889) (lf 62128917192721) (lf 15638257865)) (node (node (lf 51131384569883) (lf 3441023) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472885) (lf 1777753) (lf 13577312605488242360368)) (node (node (lf 123708011454609) (lf 16107044899) (lf 123708011454609) (lf 123708011454609)) (lf 11953868503918561476612) (lf 123709890928845) (lf 8389615707))) (node (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 123709890896033)) (node (node (lf 29139004465171) (lf 3277149) (lf 29139004465171) (lf 29139004465171)) (lf 134702322458773) (lf 132505178546321) (lf 1925347)) (node (node (lf 121508719730829) (lf 105563585773596) (lf 121508719730829) (lf 121508719730829)) (lf 69823216705567) (lf 66526963769417) (lf 958563)) (node (node (lf 11611218085) (lf 11275165736) (lf 11611218085) (lf 11611218085)) (lf 47833655336967) (lf 1826911) (lf 114852565098911132447113276))) (node (node (node (lf 110512261111941) (lf 3309867) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040468655) (lf 15436021862) (lf 16040468655) (lf 16040468655)) (lf 5436465223) (lf 1099008067021586628)) (node (node (lf 954862087519248530) (lf 3178861) (lf 954862087519248530) (lf 954862087519248530)) (lf 991297) (lf 14295916691) (lf 15906480301)) (node (node (lf 14966595743) (lf 13087522846) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 104576584825608357357961242) (lf 2007219)) (node (node (lf 127004935774343) (lf 131953475846196) (lf 127004935774343) (lf 127004935774343)) (lf 8486466154191170060422) (lf 69825364353055) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061709118554302) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 13087801408) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 140202833862875)) (node (node (lf 24740957921293) (lf 3424565) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452239) (lf 16912449643) (lf 16040452239) (lf 16040452239)) (lf 7449731143) (lf 1099008067021340836)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 12819341499) (lf 1744981) (lf 62129856897071)) (node (node (lf 1318945) (lf 126454441230366) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 14967070875) (lf 1859763))) (node (node (node (lf 4630683653) (lf 1157563658807279808) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 15033983072) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119310502109321) (lf 8265145767599913156766)) (node (node (lf 113809185431687) (lf 3375433) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607919) (lf 1712209) (lf 66528037642343)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 9003002017000365523092) (lf 140203773255855)) (node (node (lf 6510092321) (lf 13423108168) (lf 6510092321) (lf 6510092321)) (lf 581699) (lf 51132995575837) (lf 8523817079))) (node (node (node (lf 4764852231) (lf 3326221) (lf 4764852231) (lf 4764852231)) (node (lf 3288702989) (lf 13422755912) (lf 3288702989) (lf 3288702989)) (lf 1695939) (lf 141302345490653)) (node (node (lf 10109185075051814354963) (lf 3473749) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12550840499) (lf 132506252353743) (lf 16175145161)) (node (node (lf 85837127663781805736280084) (lf 10939924496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 53332287348809) (lf 132507191877809)) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (lf 117111478853765) (lf 139103322218653) (lf 16980599003))) (node (node (node (lf 2751537157) (lf 3522847) (lf 2751537157) (lf 2751537157)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 8302034753247350751392)) (node (node (lf 5704687637) (lf 3440993) (lf 5704687637) (lf 5704687637)) (lf 9002857884217955877012) (lf 8855446076609906966672) (lf 68726792233005)) (node (node (lf 8117414155484147122316) (lf 126454307012636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200686117051) (lf 119311441764553) (lf 974899)) (node (node (lf 12148121765) (lf 139649252048936) (lf 12148121765) (lf 12148121765)) (lf 98531217785703672605851654) (lf 69825498701911) (lf 141304224522429)))) (node (node (node (node (lf 1597573) (lf 141304359002353) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 123158187999296) (lf 7046832169) (lf 7046832169)) (lf 99135754527527676485877828) (lf 123710025162911)) (node (node (lf 112709673787525) (lf 3309885) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446959) (lf 16107110512) (lf 62126769446959) (lf 62126769446959)) (lf 100949364644900102929432590) (lf 108203214782563847118798886)) (node (node (lf 117658348568710) (lf 3457393) (lf 117658348568710) (lf 117658348568710)) (lf 16845889723) (lf 102762089264516544363790356) (lf 69826438291503)) (node (node (lf 2214846481) (lf 10604183582) (lf 2214846481) (lf 2214846481)) (lf 106115691323553) (lf 53332555817045) (lf 8389599349))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380318609442) (lf 16107724912) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 8560262142083443769540) (lf 9371950412022486253726)) (node (node (lf 113811198828687) (lf 3490121) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833321) (lf 53331750395977) (lf 66527500754985)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 103367511432038939215151174) (lf 1974385)) (node (node (lf 123705863954589) (lf 14362632278) (lf 123705863954589) (lf 123705863954589)) (lf 1630403) (lf 105181121531399715726917660) (lf 8523800663))) (node (node (node (lf 11208302727) (lf 3522835) (lf 11208302727) (lf 11208302727)) (node (lf 7315234829) (lf 126458065109076) (lf 7315234829) (lf 7315234829)) (lf 1925339) (lf 123710025179297)) (node (node (lf 14161191059) (lf 3408215) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 132505178579145) (lf 1080992019110232232)) (node (node (lf 121506840682651) (lf 13087408144) (lf 121506840682651) (lf 121506840682651)) (lf 9298023808194401697948) (lf 5973401673) (lf 9445818464107210014896)) (node (node (lf 1466531) (lf 105564391079976) (lf 1466531) (lf 1466531)) (lf 13758931077) (lf 139103053652125) (lf 16846119099))) (node (node (node (lf 4899282953) (lf 3309863) (lf 4899282953) (lf 4899282953)) (node (lf 4228243495) (lf 131956428636256) (lf 4228243495) (lf 4228243495)) (lf 15906480325) (lf 9445746396616225063072)) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 12752142502) (lf 5839167571) (lf 16175177933)) (node (node (lf 34636696870927) (lf 10469965852) (lf 34636696870927) (lf 34636696870927)) (lf 106115691307167) (lf 119311374647496) (lf 811091)) (node (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 69825498701855) (lf 9445872513900345000124)))) (node (node (node (node (lf 1335443) (lf 141304358904001) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (lf 99135754527527676485861384) (lf 140202699612375)) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 17046683768) (lf 62125695672337) (lf 62125695672337)) (lf 14027448463) (lf 128108608413863)) (node (node (lf 1261056276323008520) (lf 3252619) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 68723570860085) (lf 102762974726248130400518164) (lf 132507192058063)) (node (node (lf 53330676293663) (lf 11275624488) (lf 53330676293663) (lf 53330676293663)) (lf 141300197728417) (lf 51133398294557) (lf 8389566517))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1925293) (lf 17046683715) (lf 1925293) (lf 1925293)) (lf 8560262142083443769480) (lf 53332689952801)) (node (node (lf 44531361882121) (lf 3260747) (lf 44531361882121) (lf 44531361882121)) (lf 106114751733905) (lf 62128917192777) (lf 62129453998121)) (node (node (lf 981886983952621714) (lf 3359103) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 12618104422856315822150) (lf 13577312605488510992464)) (node (node (lf 106113677893777) (lf 1925155) (lf 106113677893777) (lf 106113677893777)) (lf 46734412161093) (lf 139103053766869) (lf 13872496543863466164312))) (node (node (node (lf 1368199) (lf 3473689) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 6241787981) (lf 141302345474265)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (lf 7852171285) (lf 132505178579089) (lf 1007723)) (node (node (lf 121506840682637) (lf 10940022812) (lf 121506840682637) (lf 121506840682637)) (lf 1564735) (lf 66526426865737) (lf 9445818463007429755056)) (node (node (lf 10773132750418740527108) (lf 117659019165736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 47834058006599) (lf 9298167940976811278492) (lf 14020088513050675347516))) (node (node (node (lf 110512261111943) (lf 3162411) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702695) (lf 15435915366) (lf 11879702695) (lf 11879702695)) (lf 15906480269) (lf 15906660517)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (lf 991285) (lf 5839151123) (lf 132507057627309)) (node (node (lf 10551960982613844549646) (lf 92369580261406) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 17114325179) (lf 6376104027) (lf 2056437)) (node (node (lf 127005338443943) (lf 126455917625396) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044231) (lf 69825364418639) (lf 2089087)))) (node (node (node (node (lf 872488965) (lf 141304224555201) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 13423370312) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614601) (lf 122609976598687)) (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 16040845519) (lf 1044962122311188646)) (node (node (lf 50029859676187) (lf 3449251) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311917) (lf 9003002018649834406084) (lf 132507191861423)) (node (node (lf 53328528777233) (lf 12886237248) (lf 53328528777233) (lf 53328528777233)) (lf 9445602264933595480224) (lf 68725987057741) (lf 16980549813))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1532067) (lf 123158724870216) (lf 1532067) (lf 1532067)) (lf 1695949) (lf 12986944728738600452128)) (node (node (lf 7674638247921714299016) (lf 3178833) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 15638257833)) (node (node (lf 33537319477269) (lf 3506559) (lf 33537319477269) (lf 33537319477269)) (lf 106115557073053) (lf 53332287348821) (lf 13577312604388730732592)) (node (node (lf 864779649745649808) (lf 16107462768) (lf 864779649745649808) (lf 864779649745649808)) (lf 117111747322053) (lf 139103322218709) (lf 8389615675))) (node (node (node (lf 1140924423) (lf 3391773) (lf 1140924423) (lf 1140924423)) (node (lf 12684992653) (lf 14362173526) (lf 12684992653) (lf 12684992653)) (lf 7315497029) (lf 141302345474209)) (node (node (lf 3557007381) (lf 3211615) (lf 3557007381) (lf 3557007381)) (lf 846776247694688404) (lf 132506252353681) (lf 2056427)) (node (node (lf 6936696433977169445004) (lf 13087506460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216607263) (lf 6510288969) (lf 958547)) (node (node (lf 99517145063557) (lf 15771959336) (lf 99517145063557) (lf 99517145063557)) (lf 56629748359175) (lf 53332690034775) (lf 14020088509751603462204))) (node (node (node (lf 110512261177481) (lf 3326251) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 1099008067021586596)) (node (node (lf 954862087519248516) (lf 3309933) (lf 954862087519248516) (lf 954862087519248516)) (lf 991273) (lf 14698602707) (lf 9298240007368015970476)) (node (node (lf 10671579279) (lf 109961766567966) (lf 10671579279) (lf 10671579279)) (lf 17114325151) (lf 14967087323) (lf 2056419)) (node (node (lf 11745419399) (lf 12080578612) (lf 11745419399) (lf 11745419399)) (lf 8486466157489704943750) (lf 105784551419033653416149022) (lf 14093884496544365527102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a6e2ae85531475 0x2a761ed85470a5d 0x2a7e1f085e50a5d 0x2a8652585491499) (w 0x2a842a9854314b5 0x215448f88e69543 0xb7c3be82e89547 0x3c40f2834505bf)) (q (w 0x3c40ef82de954b 0x2aa63dd87fc954f 0x1432555c4ef0a65 0x902556c7d50ed6) (w 0x1ff21b3c36706e2 0x19ba557c7650ed6 0x1d942984ab19032 0x1ddc3f845318a6e))) (q (q (w 0x152c29845378fea 0x187429d47f18bd2 0x2ace49c88cc8feb 0x1ac42098531114e) (w 0x24bc4964ab587b6 0x1f5455cc8e5156f 0x1de43434abb8c7a 0xa1c05846818d02)) (q (w 0x2af63c3869c8d0f 0x201255fc7030ff5 0x1bb43f54ac18f02 0x4c2561c79d0f8e) (w 0x4da0a5c14b0196 0x4de0b081690616 0x14ca562cab310a1 0x14823b3c7670ee6)))) (q (q (q (w 0x148a290c5290ef6 0x1f143f545298f02 0x15042884ac78f3a 0x24da565c4ef1593) (w 0xf1c2924acd9272 0x1bb45004acf81ee 0x1e7c54a4ad193fa 0x286c0da899095a7)) (q (w 0xdbc1204ad594e6 0x24bc42f4ad786ca 0x246256cc8e510bf 0x1fba56dc9371272) (w 0x230256ec7c51026 0x286256fc8cd1272 0x2b86538898f036a 0x2b8e443891f10c1))) (q (q (w 0x1fba572c9291165 0x1e7c56e4ae78f8a 0x24e44714ae9867a 0x1904576c93715d7) (w 0x20fc48a877495df 0x1f141a387ee8eeb 0x1a9c39e49159022 0x2a5c4098a1895e3)) (q (w 0x24444694af3952a 0x24bc4614af591f2 0x282257cc8e515ef 0x233257dc9cf0d96) (w 0x2b8c16c4aeb95d6 0x2bac2974ae38292 0x2bfe41f888295fb 0xfbc580c1fb0d3d))))) (q (q (q (q (w 0x23ae47688ea9607 0x2184582c91f1189 0x1fe2583c1490a2a 0x2c2e2978b098ed6) (w 0x1fb2586c3bf0a3d 0x20445734b0f8f8a 0x2c4e3e483109623 0x148258ac2ab0481)) (q (w 0x24e44854b17877e 0x2c6e37685369633 0x27c258ec79d14a9 0x22e258fc79f0f3a) (w 0x8bc21e887d11c2 0x1b6c38e82409643 0x2c963cf89fe9647 0x2c9e07782c905c5))) (q (q (w 0x2c2a594c0ef0035 0xe6a244c489091a 0xfc400d4b0b8572 0x2cb60ec82de9657) (w 0x1fba597c71d0e9d 0x145a598c79f067a 0x21fa287c50f0ebe 0x148a43fc22f106a)) (q (w 0x1e7c3f74b3389f2 0x1ebc54b4b358692 0x17343ce8522966f 0x2cee16282e29673) (w 0x221259ec2510481 0x28cc00d4885925e 0x2be43214b3f9386 0x2d0e1a482e29683)))) (q (q (q (w 0x145a1bbc3770481 0x1e2429345179682 0x2d1647688c89683 0x1142595c3af1655) (w 0x194c3f74b478982 0x72c0e682268ca7 0x2d2e48f891c9693 0x23ca5a6caf71235)) (q (w 0x1f1c2c54b4f9272 0x2d4e376874e96a3 0x19ba43ec87d045d 0x2c6449b4b558b1a) (w 0x15fc23684509633 0x2d663be87ea96af 0x4ae281812b0b15 0xe82281cb4d0f6d))) (q (q (w 0xabc3ab4b5b8572 0x25f400d4b5d8dea 0x168c0a4497d92ea 0xb143cf8b4296bf) (w 0x2d862a485309687 0x2d8e36682b90451 0x2ca25b2c91f1261 0x168c3ec4b2981ee)) (q (w 0x2c5e2e58b1696cf 0x2ea5b4c3c50a49 0x2d5c2914b6b811a 0x1d843ec4b578a4a) (w 0x2dbe234867c96db 0xf143414b7188ca 0x1f3e3e7878a96e7 0x1c4421e8ae51205)))))) (q (q (q (q (q (w 0x2dde48f88d096eb 0x2dee2978b79927a 0x239c5bec91f1155 0x20125c0c41516ff) (w 0xd7c1174b838f8a 0x245c4164b8586ba 0x20fc4668530970f 0x1a0c12e86fe9713)) (q (w 0x9741154b8b8cfa 0x9025c6c6ff04ae 0x22d25c7c335068e 0x2e1e21e8007170e) (w 0x2e4641b892d0fb1 0x190c5c9cab90fb1 0x2e5e0f282e4972b 0x2e663d785e70a5d))) (q (q (w 0x2e6e461892f1151 0x162a5cec0790455 0x19f25cfc1270b76 0x1be433f4ba18df2) (w 0xb3c3e4878a9747 0x2e9e0f382e0974b 0xcde19b834b0481 0x1ff25d4c1e10cfd)) (q (w 0x17bc3208bab95da 0x20d44194bad86b6 0x20d6165878a9067 0xeea46ac8ed11a9) (w 0x22c41ddc82b113e 0x3ac5a1489f887a 0x1f641c28aa89687 0x238c495893d0c7a)))) (q (q (q (w 0x2334468883f1072 0x1eec27787af0a5e 0x1f521c2c59b0f2a 0xb143c5483f8f76) (w 0x2ec63b78512975f 0x14425d9c7c70f15 0x2ed63cc859d01d2 0x190a5dbc7bb0fb1)) (q (w 0xd8c1ce4bb99572 0x2ef657c863c9777 0x231441c89310fa9 0x12dc3214bbf8a22) (w 0x124437b84509783 0x2f0e1d787550e9e 0x18f25e2c4ef0a21 0x2bac31e4b939726))) (q (q (w 0x2f263e68240978f 0x22ba5e5c6e50fad 0x20f442d4bcd91da 0xe8419f8ad690b7) (w 0x19025e7c1ad0746 0x3844ad4bd1897a 0x2f56582893097a7 0x2f5e3ec876b0a21)) (q (w 0x20e441d89311192 0x1a41cc8871112 0x20e2416c82f105a 0x9dc1cd482f8f2a) (w 0xc4c3ec483984fe 0x1f3e27f87ce9077 0x1f52443c6e10ea1 0x854340488988be))))) (q (q (q (q (w 0x20ac47e86e89193 0x143a5ecc43d1162 0xb141704bdb81ae 0x2f7e16289fa97bb) (w 0x1fea5f0c1f70481 0x1adc20a4be386ae 0x5925f2c06f096e 0x20f44454be7824a)) (q (w 0x222e15b80c4907b 0x2f725f4c6e10fa9 0xb3c3c54beb83ce 0x21ec11742cf8f9a) (w 0x1d843b28bbe90f7 0x1dac3ea4bed8f2a 0x22d645a843c97df 0x9025f8c32d0481))) (q (q (w 0x2574199c3450666 0x1dac3ec4bf3942a 0x230c496850d17eb 0x24444874837906e) (w 0x20325fbc8e9121f 0x49c2c54bf98bba 0x2e925fdc7cb0c36 0xbc04245018a02)) (q (w 0x2e9612c82e2810b 0x215c456c9111159 0x2f4e0738bd297fb 0x25725ffc6fb0cfd) (w 0x214a600c1a7033a 0x20a40034c0395ee 0xdac1cc482b9056 0x301e2ce8510980b)))) (q (q (q (w 0xeee00383bb1051 0x20a614583130731 0x18f2604c59d0c79 0xdb44034c0b833a) (w 0xe162f38384981b 0xb8c01c80c90035 0x1b7c5e44c0f97ba 0x300e60185109793)) (q (w 0x30463e5861b1019 0xc42609c1b10731 0x2f1c5cc4c158596 0x1f144034b998bce) (w 0x21a64938868982f 0xd4260cc3d10d05 0x203260dc261061a 0x48c0b14c1d86fe))) (q (q (w 0x308602e80c2983f 0x308e2988aeb0c81 0x10e2612c3d10a41 0xf1428f4c27878a) (w 0x275c2f389e69853 0x30b6166878a9857 0xde44064c2f89fa 0x30ce0fd89ce9863)) (q (w 0x1e5c193818d1725 0x1b9419287d6986b 0x18f43b08afc986f 0x10f457288de95fb) (w 0x30c2301c60315cb 0xa6c1c34c318f9a 0x30ee19c8bf09873 0xb9261ec25906a1))))))) (q (q (q (q (q (q (w 0x8d41aa4c3f83d6 0x11bc33f434f869e 0x13e429243558d06 0x17ec1ad87fc9883) (w 0x31165ea87d89887 0xc9c07485a91596 0x11a43a74c478f2e 0xa040594c498eaa)) (q (w 0xb8c5cb8bf09897 0xb1461d8c0e972f 0x16c1d781cd0402 0x30ec5f5824097e3) (w 0x5c009810e981f 0xf6c2fd8530989b 0x1dbc3464c4f8a9e 0xd9a629c53518a3))) (q (q (w 0xcec1ce83a30562 0x2b16562811698ab 0x45a62bc4bb0829 0x24e4292885101ae) (w 0x313c55a88cd076a 0x153c03781890bf6 0x4d4057818498b3 0x16f42d8864508a2)) (q (w 0x8ec19d85250a4e 0xb945cb82e3007a 0x2be00d81b51652 0x2e5e48f89310fb1) (w 0x16a462dcc450a21 0x317e3ca87bb18bb 0x3186162836b05dd 0x318e61d836905dd)))) (q (q (q (w 0xbba632c7030ff1 0x16a42884c67858a 0x2aa45698c0e98d3 0x14cc468891f127a) (w 0xda41b68a970bf6 0x1514633835706c6 0x1ec44e18a8509de 0x318650c8c61131e)) (q (w 0x291c4a984db017d 0x174037806b0142 0x2144432811702ee 0x23344688939123e) (w 0x47408f8b208143 0x31ae58c873c90cb 0xd8c1b481e70481 0x2f744e18a8518db))) (q (q (w 0xbfc17989ff0f4a 0x16f42d88b4698df 0x15ac1e2851f0862 0xb1463782ee968f) (w 0x31c617f82f313fe 0xe8413d827d0949 0x195c322865908a2 0x129c29385bd0b62)) (q (w 0x229c08b841501ae 0x23341da893910a2 0xf6c6278c59156a 0x62403786b10a9e) (w 0x2ca429246458bf6 0x1e945a383c5009a 0x31ac3fc48cd8ad6 0x29546318c70956b))))) (q (q (q (q (w 0x28644e18a8518c2 0xbcc4ff82c514fa 0x1e8c5ee4c5985fe 0x9040f2c1e518c3) (w 0xd8c1b48b3f1876 0x2994177810d020a 0x28644ff82c518b2 0xbfc1798a851386)) (q (w 0x4140f28b3e98b3 0xda41208c3b021a 0xbbc1b189c3150a 0x2de440141e5858a) (w 0x295438085451556 0x2b4c3d286a30f76 0x2aaa631c7af0ef2 0x2faa050c5450142))) (q (q (w 0x79453285fb18c6 0x263c61d8241152e 0xdac1b1836906da 0x27fc16282ef06ae) (w 0x79654289c31432 0x43a631c6750d3d 0xbba635c00b0012 0x94c15f4c718efa)) (q (w 0x31ce1d0839d04fa 0xd425cdcb9b082d 0xe40788bdd060e 0xbcc0f28c5898eb) (w 0x7ac59f41e585fe 0xb8c61d81ff020a 0xb1454281cd05ca 0x75c434887698b3)))) (q (q (q (w 0x474125822f03af 0x21d40a481470426 0x216448f88ed10c2 0x1ac42ac811710aa) (w 0x14ea434c18900de 0x114443ac4ff0c0a 0x15a421884c1099a 0x263c4348a4718ef)) (q (w 0x8042d48a7d0216 0xcf461d8a9504ce 0x29545ee896f0626 0xe4078802d0076) (w 0x7340f7801d01ee 0x27045198a851506 0x21a64ff8c5901ae 0x15c62cc105167d))) (q (q (w 0x2022434c86918f3 0x21a263dc36d0c1a 0x28644ff8a650f46 0x21a60f282ff05e6) (w 0x234448f893d1551 0x29542a28aab18fb 0x31fe3d78ad30f4a 0x27fc13f8c3b18dd)) (q (w 0xbfc54281cd05e6 0x207c5548a9498df 0x61c48f83a3127a 0x151455580a111a2) (w 0x94406b8c6f14aa 0x31fc5ee82e304b6 0x2a5c12087af0bf6 0xdb41b18c3b131e)))))) (q (q (q (q (q (w 0x7341ab827f06d6 0xbcc4ff82c5150a 0x1e8c17140a185fe 0x43c637c0c904ff) (w 0x9fc01c8c609903 0x32040808b3f04ff 0x2a5a630c057058a 0x320640c87d90f76)) (q (w 0x202c57085fb152d 0x2aac2ee8c810742 0x24bc48f88cf1262 0x14443d888c3118a) (w 0x1e5407085a914fa 0x25bc14182770402 0xcf419d8c3b152a 0x13bc2a28c610626))) (q (q (w 0x2a1429581cd0c62 0x193c5ab4c619432 0x191454b880b0c22 0x20427e8b47148e) (w 0x2b840de8c6b021e 0x81c3188397036a 0x28645198a850a56 0x2d5e27e8b3e968f)) (q (w 0x191c2908523007a 0x1914523464d8c9a 0x13f408088cd131e 0x25bc5428c3b167e) (w 0x28cc59482e30676 0x4d2322c7a5058a 0x31ac057818509f6 0x2a5c32686450016)))) (q (q (q (w 0x29f45a383a11032 0xa0c13b82810402 0xcec61d832d12de 0x1e9459482e505c6) (w 0x73402b8c6114aa 0x28645198a850a56 0x2b7c28840af858a 0x28405746459556)) (q (w 0xbfc1798a1913fe 0x30ea050c86903ca 0x9020f2c33d1512 0x45a326c32f067e) (w 0x300c08b486990b6 0x1ec41ed8534919b 0x14d2601ca11168f 0x32163498c8395ea))) (q (q (w 0x6ec1d14c8787b6 0x126430683fe9913 0x15c14182011016 0x90440c836d05de) (w 0xcb454289c3152e 0xebc17f82c50672 0x28417f82f313fe 0x323617989fe9917)) (q (w 0x1ddc4034c8f85fe 0x9dc102869917e2 0xdb41cd82ef00ae 0x2a144e18a971032) (w 0xbfc1038c8f058a 0x45a34ccc8b0142 0xb8a5fec41517fa 0xda46074c8b9652))))) (q (q (q (q (w 0x324616282ef06c6 0x1e8c4e18a8517e2 0xb940f58c789927 0x270c54287a31922) (w 0x17643324c95858a 0x199407885d8992f 0x32429c8b25167e 0x1645948a851922)) (q (w 0x325a648c3af1386 0x20e419e833b0a72 0x32545948c91040a 0x10fc22484990922) (w 0x81c64983fb07fa 0x100402c89c3075e 0x1b940eb8b849923 0x24f410987390ff6))) (q (q (w 0x263c00e88711216 0x42c63c8939123e 0x1c0c34988f311ee 0xf5453e83fd0f5a) (w 0x1644e08a83075e 0x2fc20ebc1ef0f76 0x100454281d70f46 0x2cfa0ebc6b700de)) (q (w 0xb8c5ee80c90072 0x126c3954871858a 0x2e163d1887091e7 0x2a3c0eb82ef071a) (w 0x324440f8821152a 0xb1402c82ff05e6 0x2fc612d816883af 0x2c8263fc5fb18fd)))) (q (q (q (w 0x2e12387c70d0e1e 0x2a1417783691876 0xbfc16280591386 0x61c08e81469923) (w 0x320408583a1131e 0x31842d480e114ca 0x31f429a4c818632 0xd5c1b5898f0bf6)) (q (w 0x1ebc63084ef0a8a 0x29543d28c8a98fb 0xfbc61d8a6518fa 0x2a141d783d50402) (w 0x31f616280591386 0xb9429281eb16ad 0x270c594856b078a 0x1dbc3484b298f46))) (q (q (w 0x45c288821116af 0x10e426c8a8e8423 0x1452645c6a50d56 0x1dbc387851588c2) (w 0x84c34886930496 0x47c10881151916 0x5240a3802d023a 0x21cc47a8863118a)) (q (w 0x247c0c482e510a6 0xf240f5892f113a 0x24b449a8931131e 0x2edc0858c790a72) (w 0x31842d480e114ca 0x25bc5948a550f2a 0x1e8c43883130676 0x29f410287ad06d2)))))))) (q (q (q (q (q (q (q (w 0xebc1ea820718fa 0x270451889c31506 0x75c52382c500b2 0x1a6464881ef05fe) (w 0xcf443841158142 0x16408a8a9515a6 0x2952050c2ff0142 0x27fa08ac3fd1652)) (q (w 0x28617f82f30142 0x24320ebc6750d39 0x28450c4211923e 0x2b7c29a40a185fe) (w 0x1ec41ed85411596 0xa9c1d0421389de 0xe8c1b4864c8d33 0x19345dd48738742))) (q (q (w 0x21cc15982a70482 0x2b7e3b4868c9597 0x19ba594c5a90fb1 0x1f725ddc5c3099a) (w 0x2bfc49b4c7997aa 0x2ad63dd8ab4926f 0xe741d182b315ad 0x23e648888f895ff)) (q (w 0x19b2488c171028d 0x182c3364c7d8c1e 0x16d43344c8b898e 0x23442994c918c0a) (w 0x1482468c93d123e 0xc1c61e4c938b1a 0x22aa61ec2e505c6 0x9dc1d042118422)))) (q (q (q (w 0x325605482889157 0xd8c1b482b30481 0xbba64bc39d0746 0x2d9448e4c998402) (w 0x1eec48ec7b70fb2 0x193c1d04b658f1e 0xbbc14182771016 0x246264dc3691032)) (q (w 0x1edc2988c9d9566 0x1d5264fc54d07b6 0x328e26c8ca18d8e 0x14ca652cadb0f6d) (w 0x13bc64ec7b7193a 0xd8c1204ca78a86 0x32ae09283109953 0xbba656c3b50861))) (q (q (w 0x32945544caf86da 0xbc16f4ca58f4e 0x206463d4cb1805a 0x2d365a6851098f7) (w 0x1abc5204cb38f6e 0x1e4452b4cb58d72 0x1b843424cb78f1e 0x32ee37687ec9973)) (q (w 0x1a7a59ec2791679 0xb1c59e4cbd80a2 0xba61d182e305d2 0x22be47688af0829) (w 0x32fe2a1850318d1 0x329e3c887ab194d 0x25ba660c0310d05 0x1e1c1704cc38b52))))) (q (q (q (q (w 0x331e33f8cc58ef2 0xb92664c4bb082d 0x27a665c7790f0e 0x20cc0034ccd88ee) (w 0x52404388649067 0xbba667c18b028e 0x3032455c3691156 0x1e8c61f4cd18eee)) (q (w 0x334e05280c2987f 0xbba1bbc37d06ed 0xdf44038cd58506 0x84420a4cd78f8a) (w 0x84625d87030e7a 0x32fe3c884ef197d 0x1ce25d2cba505c9 0x1eac65f4cd98e06))) (q (q (w 0x32b66568a46997f 0x1fca66dc30d0f15 0x310a66ec6e10f72 0x1ebc3dd85fb11a2) (w 0x15c63682ee9887 0x1ebc3818c8699bf 0xb1466b8b8e990f 0x33865e4880699af)) (q (w 0x2ba671c2ff1431 0x15c1008c61022a 0xda4519852b058a 0x30ec1b482ef015f) (w 0x219208ac2c5150a 0x1c343b782470a2a 0x1a4c3488149028e 0x247c47a8863118a)))) (q (q (q (w 0x24c41ea892f113a 0x2edc63b892d126a 0x28c45198a851506 0x16a43ca87ad1382) (w 0x1dbc387868e848f 0x14441248463023e 0x32043ee8149028e 0x24c443088fb1186)) (q (w 0x214c48f88ed125e 0x156408b885510b2 0xec0168247148e 0x1e5407085a9187e) (w 0x824107820d0516 0x27045188a830626 0x99c19e8a950f76 0x1eb419d896f0312))) (q (q (w 0xb14177820114fa 0xf4292420986d2 0x295407b84f905ca 0x6c3d182c50412) (w 0x4340858105131e 0x28cc08a8c3b14ca 0x28417f8ce3150a 0x45c5cb88548413)) (q (w 0x6243ca80e10b52 0x42c2b2898f14aa 0x25bc3dd811514ca 0xcec19e8313152a) (w 0x28410682090a7a 0xbba08acce305fe 0x303a104c2c518c2 0xd8c1b4898f18fe)))))) (q (q (q (q (q (w 0x2a14104835706d6 0xb8466f88708413 0xb141048a550f4a 0x4345c24209950a) (w 0xbfc08a820914ca 0x1834532411599c6 0x30ec14180af1016 0x20641b68caf0736)) (q (w 0x4541628a85152e 0xbfc050828b19c6 0x15142778c5e8143 0x153c52340af81c2) (w 0x6d456b83a0822b 0x4400480fa8413 0x83e02b82ee841b 0x2aaa123c0c9021e))) (q (q (w 0x247c47b45158a82 0x28617c80a090ab 0x1e3c2a184ef18d1 0x28417f89c290c3) (w 0x21962df85228143 0x902461c27d1791 0x1fb2462c3410662 0x1e3c65248f78f36)) (q (w 0x24b62fd8978923f 0x24be3cc80e918d1 0x28ce118823b06a5 0x2e16462827d182d) (w 0x1a6a5cbc783100d 0x13bc3224c0f8cea 0x31861ed852e8c8b 0x323a433c89d10cd)))) (q (q (q (w 0x1eac59b40a18142 0x202438e8bc8966f 0x1b8c44f4c779016 0xce415983a298ff) (w 0x32963bf86849903 0x2f2412083791011 0x1e0c36c87ec99bf 0xcf41ce82e305d2)) (q (w 0x33962fd8aa885d3 0x312a343c4a30d0d 0x1b7c3e8405580aa 0x1cb636d872c8fa3) (w 0x1ca21ffc3af07fd 0xebc1fd47298db6 0xfe61d783f887f7 0xf4a282c3b10a09))) (q (q (w 0x73410243d3875a 0xff61d783fc840b 0x1bfa395c6db0e55 0x72c0f646ff8db2) (w 0x306e3f18c1a83db 0x23ca59ec1cb1679 0x1b4437548f38db6 0x1ba636886e88dd7)) (q (w 0xef20f8c1c703e1 0xe9c1f243bd874a 0xf9e1d383e687cb 0x1c42389c6d30e25) (w 0x1b5433947118da6 0x7160e281d48ce7 0x2e8a0eac79f1229 0x267c5f949158f36))))) (q (q (q (q (w 0x2dce3d08b729747 0x30625f9c79b17fd 0x1ec454e4bff8f42 0x2a7e3d88a9e953b) (w 0x2f9260cc7a70ff9 0x1e546344be58abe 0x2d963d38b649897 0xe12634c7af19c9)) (q (w 0x8dc5e143858a7e 0x2e3636c8b8c9787 0x30d2244c5f70911 0x1ec46424c358b46) (w 0x2efe3ca8bbe990b 0x2e1264fc7b1193d 0x1b4463f4b85872a 0x321e3548c8698ff))) (q (q (w 0x842387c6d30e1d 0x20c400342118d52 0x20c642680c6800f 0x8ba063c84f018d) (w 0x21e4117484d90ee 0x213e458843c845f 0x10f243bc8b30879 0x22e421e4879916e)) (q (w 0x10f645d843c9163 0x15f2247c8bd091d 0x23c4339457d91b2 0x20c649c88308ce7) (w 0x2162247c939091d 0x2274431485991da 0x212e44e884a90c7 0x2132063c89d018d)))) (q (q (q (w 0x249c427484d924e 0x8be494822e909f 0x210a43bc92910ed 0x245c4354843922e) (w 0x21b648b886c90d7 0x229244ec9171141 0x245c33948a1922e 0x21e648388788ce7)) (q (w 0x1a424c8e11091 0x2384458400791c2 0x217644b885c914b 0x6a423c897108d) (w 0x111c00d4897945a 0xec61d8801a888f 0x6a1d6c3ad0035 0x28ac00d48b19342))) (q (q (w 0xebe1d7801a9167 0x6a1d9c3b30035 0x113400d44418882 0x22de4e8801a889b) (w 0x6a45cca1f0035 0x281c00d48bb9442 0x236651a801a917b 0x6a470ca390035)) (q (w 0x288c00d48ed945e 0x241e514801a91e3 0x6a48bca270035 0x253c00d492793da) (w 0x6e4af801a9253 0x114200cc01908a1 0x3c22849399346 0x5600a8450801f))))))) (q (q (q (q (q (q (w 0x225a228c9bb1271 0x70c45848979376 0x22ce4dc88b29163 0x19ca1d9c1d10765) (w 0x265c45b46738392 0x22e64d388b8916f 0x22f245dc9ab1175 0x271c46c48bd933e)) (q (w 0x23864e588e091b3 0x23c2476c9bf11d9 0x26d448348f1935e 0x245e4d88916920f) (w 0x24a2493c99b124d 0x255c00d4929928e 0x12263d784888037 0x327a49cc1971759))) (q (q (w 0xe245c249478d5a 0x257e1d28c7e929f 0x268626c86c7184d 0x3c00a8019167d) (w 0xf2421c49a3950a 0xb924ddc6c709b2 0x27da4e8c1e10592 0x20b24f6c9ef07b6)) (q (w 0x14cc29884f707ba 0x27f438189f6940f 0x28860ef82e4943f 0x256a511c79f058a) (w 0x1992513c31d0642 0x46c4184a29898e 0x7ec34e48318586 0x202c12988c29457)))) (q (q (q (w 0xdcc1d0839d1012 0xdc41d048c38c42 0x32a24a7c8c5129e 0xe8c1ce82a50562) (w 0x28be1b483a0945b 0x28d651688c5054a 0xe7251cc55514a9 0x157c5e0494f929e)) (q (w 0xb825d6c1a7170b 0x13c45c34bc18072 0x1f144044b8789e6 0xac41528240984f) (w 0x327e1ab839898ff 0x32a625684b30879 0x2e7a672c5e30c79 0x2e7e3e3861909fe))) (q (q (w 0x270c5428c7f12a5 0x229447f86ea99cf 0x33a6085898e91ff 0x33ae2c785e10c79) (w 0x33b61b5836d1325 0x268a672c58f19c9 0x309c24f8cef8c2e 0x1f243f74cf1982e)) (q (w 0x33d605580c099e7 0x204c3108373184d 0x25340d5895c99ef 0x33ee1f487f499f3) (w 0x22f267ec5c91619 0x33fe00780150032 0x337639b8cdd0ff1 0x3406046807b0189))))) (q (q (q (q (w 0x334a681c813184d 0x1b8439b4cd380ea 0x341e1b9839e9a0b 0x1ec00784c50189) (w 0x12cc3214d09811a 0x34361ae87fc9a17 0x2382687c10b12f5 0x166c3214d11821a)) (q (w 0x3456446832a9a27 0x208a182c305109a 0x345e1d1839906da 0xc1268cc36d1019) (w 0xc163ef87d50dae 0x3d468dc5670a45 0xc643df87d89a3b 0x34046698b3e9a3f))) (q (q (w 0x2b3e3d28ace99a7 0x34860818109167d 0x1fea62cc10d18b1 0x2002691c26b04da) (w 0x2c3a692c26b04da 0x205c6834d279026 0x12fc42788be9a0f 0x22fe1f7853a897f)) (q (w 0x2e0a64ac37b1929 0xdfc6134d29901e 0x1b6c1418b8e9a57 0xce463b4d2d839a) (w 0x34be40b836d0736 0x341a698c2450fbd 0x122c3464d33835a 0xcec4b84d35890a)))) (q (q (q (w 0xcf459d4d37867a 0x1c543aa4d398f3e 0x1e7c19e8bdc9a77 0x34fe1b6839a9a7b) (w 0x1fe268dc4f91a35 0x285a6a0c6d70da6 0x2a4a6a1c80f1026 0x350e6a18a1d103a)) (q (w 0x2a4450d88171531 0x1c544054d439a86 0x351e1f7869a9a8b 0x10526a4c4f90a4d) (w 0x12043fc4d4b80de 0x34726a6c5eb0c82 0xeb268ec7a509f2 0x12e420b4d4f807a))) (q (q (w 0x34c61248d309aa3 0x20244068715104d 0xcf44e381e49aa7 0x3556181832a83cb) (w 0x33fa6a7c1cb1a9d 0x1f0c3fd4cff942a 0xd1c37a8b0e9aaf 0x1c045f14d598f3e)) (q (w 0x1c5c1fa84a497c7 0x129630f80ab0996 0x2b9e3cf880f15cd 0x2ab26adc019075d) (w 0xe7a22ac45508b2 0xdcc0d68c770566 0x129c21b4d5d902e 0x1c64100869c9abf)))))) (q (q (q (q (q (w 0x358e4078d589ac3 0xdb469782b318ed 0x544784d2f902e 0x35965308019001e) (w 0xe6a6b3c3690735 0x6ac6694d6986d6 0x334e1898bb68357 0x2da26b5c77f1019)) (q (w 0x190a6b6c7a501de 0x1d843ff4b819702 0xd9c63b47ff9002 0xd9c6704801902e) (w 0x338640b82b3054e 0x1e9419d80f51675 0x159c27c88be9adf 0x35c61ab839a917f))) (q (q (w 0x35ce26184cf1345 0x2e4a6bac7c90fd9 0x35e62f78d778f76 0x22d26bdc0151a9d) (w 0x13826bec5eb0bc2 0x166c31e4d7f8922 0x360e2d1863c9b03 0x361615982a70481)) (q (w 0x361e0e781cb05c1 0xb926accd5906cd 0x55407d4d898f06 0x3d407b801a9b17) (w 0x255462a89449b1b 0x31564c589751326 0x363e4ab833b1b0d 0x356e1f483f11ab5)))) (q (q (q (w 0x190a6c8c2a90181 0x3bc1d74d939952 0x365e27c8ace9b2b 0x10ba6c6c0ef1b19) (w 0x14926ccc4370062 0x2be42884d9b81de 0x2f041714af98c7a 0x367614287289783)) (q (w 0x18f26cfcc271706 0x13442184da191d6 0x1fe26d1c07b0786 0x1eb4576c63d15da) (w 0x1eec3fc4da58e06 0x36a638e88069b4f 0x36ae37985c9158d 0xaa615480a90181))) (q (q (w 0x35426d6c37b1931 0x3846254d5180da 0x15842af8a469b5f 0x34d669a86409b63) (w 0x1a321f2c04907c9 0x34d669a848108fa 0x3026d9c37d05dd 0xbba6dac0c30056)) (q (w 0x185c29d4db783e6 0x36ee3c886449b73 0x1da440687010d1d 0x2d3c6dec7d90f72) (w 0x1edc48d8919156e 0x1dac48e4dbf8f52 0x2d2c3db491d8eca 0x2e4c47387611b83))))) (q (q (q (q (w 0x126c1fd4dc38c7a 0x152c2f48b929b8b 0x372606985049b8f 0x17526e5c4b70c71) (w 0x248a2eac5db0886 0x373631e85db91d6 0x373e0d284b90c81 0x304061802b013d)) (q (w 0x30262a98c089ba3 0x19b26e9cca313a5 0x14c0594dd58982 0x56c04f44a18942) (w 0x30c12a803308ea 0x12641ff4dd7817a 0x150c2778cb29bb3 0x207c3cf82e89967))) (q (q (w 0x194e324865285d3 0x253a6edc6ad0f6d 0x3614517494f86da 0x325e64b8331118a) (w 0x2d143db893316d9 0x1eda5b6caf71236 0x1c546704ddd8aae 0x8461ed82109bbf)) (q (w 0x1d5a65ec04f1979 0x19d465e4de18dde 0x37963d085249bc7 0x18fa6f3c3db0a61) (w 0x2bac299463f9572 0x14ca6f5c63d1bd3 0x176c3204ded9566 0x1d0c6934def8f6e)))) (q (q (q (w 0x305c38e88c50736 0x17bc3dd8c349be3 0x1eec5c8893a986b 0x2e462d183271552) (w 0x14da230c4610291 0x176c3db4df38df6 0xc9c3b58b929beb 0x239457b8799125e)) (q (w 0x253a6fbc59b0c7a 0x204c60b4df99026 0x37f635987b69bf7 0x37ba64bc81d192d) (w 0x37aa6ffc6b3096e 0x211c6544e018f5e 0x1c141ec868c908f 0x1cf45fb86429c07))) (q (q (w 0x32041b3839c9c0b 0x37d66fa8c089c0f 0x38264e986ad13b5 0x382e5c9876b1bd5) (w 0x1f7a706cccb0d05 0x12740594bb99772 0x38462ee88089c1f 0x17a43db85db0c71)) (q (w 0x2af41774e138f56 0x385e1898b649c2b 0x10ee374843b0e21 0x1e243f9867b0a4d) (w 0x1eda70cc2e30f06 0x19d433f4dcd9b9a 0x38763d78aa89c37 0x33526c0c5551b01))))))))) (q (q (q (q (q (q (q (q (w 0x3dc45b4cd5850a 0x1dac6e34e1f8192 0x1ec46e3cdeb0ebe 0x4044eb89770a96) (w 0x3dc61f4e21820a 0x389607588b69c47 0x1482713c7b11555 0xb141074e29878a)) (q (w 0x238c3b58dec841f 0x38ae3d786411272 0x1ca2716c2fd13c5 0x31fc15f4e2f893e) (w 0x37ec1cd827d04ae 0x1d4a718c99713be 0x2732719c6e1094e 0x32ba71ac2f71ade))) (q (q (w 0x38de1008723172e 0x45a71cc0570409 0x38d44ac4e3b80da 0x38f62cd85a313aa) (w 0x22dc1008e2113b5 0x30fc0ce83131876 0x38d470f89591676 0xb143d1899713be)) (q (w 0x38f402b82f7139a 0x2f02710ce2d139e 0x4145c988b70626 0x218428889d70ed6) (w 0x302407088e515ee 0x2734162878f033a 0x38b44e78e3d05ee 0x2cec5e08e249c6b)))) (q (q (q (w 0x275471a89590676 0xb1465780571c42 0x278c17b89cd0f46 0x278a710ce2d139e) (w 0x173456e4e258ac2 0x15fc0994e358686 0x5f418880c902aa 0x349c6138df11c62)) (q (w 0xdb4162894f1a72 0x27343cf833d15d2 0x204c3e289e305ee 0x277c7128e2113ca) (w 0x55671689cf132e 0xbbc0648057116d 0x2eae5d5863c929f 0x2f0463682c5129d))) (q (q (w 0x277c3cf8d391a7a 0xb1471689cf132e 0x3682693c2f7139a 0x2aa44bb893f0326) (w 0x27826d0c35706d6 0x1cd41cc8949057a 0x18f431c8187034a 0x2d2c47587d50f6e)) (q (w 0x24ec49e893f156e 0x38f46d0878f0f76 0x15843d38d2713ca 0x38b44e7815513ce) (w 0x252415e88228e6b 0x61c0d2839d0732 0x279471e8da10c62 0x278c2b087a71a4e))))) (q (q (q (q (w 0x38b44e7815513ce 0x1cc425a86e89be3 0x35c0b78144896b 0x1e8c2318b3b0172) (w 0xaf44a484b50dd2 0x1cc44f082f7139a 0x274c356843a8173 0xe643a881c109ba)) (q (w 0x4e44f0829d0172 0xcac352873102d6 0x223447e87b706c2 0x2d2c44088911206) (w 0x8bc42688631096 0x93418188ef11ce 0x2aec5c9863d0dc2 0x1fe413a87011be2))) (q (q (w 0x38f46d087351552 0x349c4f287bb0f1e 0x273c31889dd132a 0x1e9c2b082f71c5a) (w 0x2e64f1815513ce 0x1e3c71e819d1725 0xcec4f289590f76 0x273405c8313067a)) (q (w 0x273c4f182f70ac2 0x2e60aa89e71c5a 0x123a0a2c2570735 0x2acc38483d70912) (w 0x2bd43464155959a 0xa763d68c6482df 0x147a195cb190e6d 0x1ebc322443b89f2)))) (q (q (q (w 0x202466a8bc88913 0x30fa247c3771016 0x38b44e744b581e2 0x17bc08589768dd3) (w 0x2e9a398c9e71856 0x31fc1cc47358672 0x17bc4bb484b8362 0x22061b6836b13ce)) (q (w 0x1e3c71e86a71b7d 0xcf410089e513b6 0x15844ef83131876 0x265c69789e11102) (w 0x1cc465781ef0bba 0x273416286e90172 0x2cea446c9e305ee 0x23f61628bc1129e))) (q (q (w 0x2734440888d0f46 0x2e437489e305ee 0x16a407086448173 0x1544064852313aa) (w 0x1ea44eb810f0f02 0x1774324860d100e 0x33540ff89db036a 0x32bc71b88ab091e)) (q (w 0x2e44ec88191936 0xcec4ac83390f46 0xb1419e89e50f1e 0x265c4ef8c3b06d2) (w 0x1ab46e989e09103 0x80413b89db0d4e 0x2e44ec8cd505de 0x27941898b65111b)))))) (q (q (q (q (q (w 0x30ec1b482c5067a 0x22044f3899713be 0x2c662b58c2895eb 0x38a2108c06d0421) (w 0x15945994ba78ad6 0x2e9c4e98c4f13ae 0x276c4bb89191566 0x8040da87b71c3e)) (q (w 0xbbc455888d03fe 0x2bd42c685a913aa 0x25643d180b913b2 0xda4162878f0676) (w 0x27944cb89df1876 0x22044f387a7067a 0x148c27e88b6911b 0xbba57ace1f187e))) (q (q (w 0x1b46644b3383fe 0x27c06289491853 0x13f429383b50796 0x30fc3308085116e) (w 0x2ccc70f8af505ca 0x16a449189d5179a 0x1acc5b287b70b1a 0x256405c89d913a6)) (q (w 0x2163d382c50f1e 0xb145d380f7129d 0x2e2a4a4c0b913b2 0x1a9c4ed8675078a) (w 0x16342de8b650d4a 0x2e44ec89df1292 0x276a4a4c9e113ca 0x16a45b286a71932)))) (q (q (q (w 0x2784042894913aa 0x22344108395072e 0xc4c3d180b913b2 0x279419d89590672) (w 0x30ec1b482c5067a 0x22044f3899713be 0x365c08688b6810b 0x275c4e989d5020a)) (q (w 0x14f42a885630ab6 0x2d3c6294085810a 0x2144f140b99566 0x22061b18b3c810b) (w 0x2f72446c2770409 0x229c20a48819102 0x2bd62df85369293 0x5d2599c4d90ead))) (q (q (w 0x31b447e413d827a 0x277c3d1808517ba 0x2de414e4085932e 0x6f451a48fd8a66) (w 0x273417b89e2946b 0xd145f54085810a 0x21604286e8967b 0x177c374c4f51bd5)) (q (w 0x2ae43ef4ba78b22 0x30ae2cf86e3170a 0x314e2b484d90cd9 0x148a632c6750f15) (w 0x190a636c51f0076 0x16742874c9b833a 0x6545e84d2781c2 0x374e3d085229b43))))) (q (q (q (q (w 0x37c626c85690cc9 0x148270fc79b0fdd 0x1a6a710c0f3078e 0xb7a712c72107d6) (w 0x1c544024e2983c2 0x1bb43cd87ea9c5b 0x38f6308880a9c63 0x1e8c4e84e3f8e36)) (q (w 0x390612e81ec93a3 0x1fba721c3430a6d 0x391e3cd8e458686 0x18544054e499026) (w 0x1c6c311880a9c97 0x1f141a087ec9c9b 0x712727c6fb0f36 0x1e744324e5190d6))) (q (q (w 0x349e2aa8d2690cb 0x394e291846d0a49 0x1a3272ac1930c79 0xd5c1d04e578e02) (w 0x396e02c853a9cb3 0x1a0a72ec6ed0cfd 0x7841724e5f87a6 0x20146ce88089cc3)) (q (w 0x2da63d08b689b3b 0x13e42b3879d19f9 0x398e0d28bd099fb 0x387a732c4c30871) (w 0x1e0472d4e678616 0x39ae26686669cd3 0x19aa736c33b1c51 0xae43ab4e6f8c2a)))) (q (q (q (w 0x39ce27e85229ce3 0x1d4a6bac6ed1ae9 0x98c37f4e7584f2 0x39e627e8b689cef) (w 0x2d4273dc6750d05 0x1e6c65d4e7d8c0a 0x38d63ce8e349977 0x39fe24984951015)) (q (w 0x10ba740ce5b075d 0x1e043f54e83878a 0x1194234851f1d0b 0xc7c5e54e878f3a) (w 0xa6c25d873c9797 0x3a2613086fe8537 0x226a745c4ff1cb5 0x2bbc3ff489b96fa))) (q (q (w 0x3a3e3e28cba9d1b 0x3a463e283491975 0x1d3a749c4c30ea9 0x3a0a74ac757092a) (w 0x3a0e1f484c30d8e 0x18f274bc71f0e9d 0x140c2864e998bd2 0xf1421d45038b36)) (q (w 0x3a6e3c2867c8877 0x19f274ec7c518f5 0x1dec3c286831c82 0x3a7e26c84389c83) (w 0x3772750c1fb044d 0x9c43894ddd8f22 0x16fc3ce851e9d47 0x16fc4088ac69d4b))))))) (q (q (q (q (q (q (w 0x5160a28b0e9d4f 0xb92754c58d0fe5 0x7b2755c2c50f46 0x7bc34a4ead84b6) (w 0x4b609683108d2b 0x10c2757c1e11d55 0x6445d4eb180f6 0x3ace5288015001e)) (q (w 0xb8275ac27d0e55 0x2c5275bc1e1058e 0x1441ff4b15853e 0x3ae621784390936) (w 0x257275dc03d03d9 0x9c40f84ebd8692 0x2c0275fc68d0d22 0x1eec5764ec18cea))) (q (q (w 0x380a762c59b1d87 0x6d44614e038d52 0x166c41b48c39032 0x16cc27f8e7c9d8f) (w 0x1ab43598a7a9cfb 0x3b2e1bb8c169d93 0x1fac13083070481 0xac1104ecd8fde)) (q (w 0xb4110402b806a 0x1e8421d4ecf8072 0x36e627f8db88877 0x2d9e3dd832716cd) (w 0x3b4625c81950c81 0x3b02769c6fd0d09 0x16f45864ec18d7e 0xa1c2518728961b)))) (q (q (q (w 0x22ae3c188aa9dab 0x2e4a23ec47d07cd 0x36da76bc5a30642 0xed43404ed986d2) (w 0x26cc381868e9db7 0x16345b249b3937a 0x1afc36489b2937b 0x7240e382ff132a)) (q (w 0x24645a787a70d4a 0x156c0e4c7b7038f 0x27043d3878f0d4a 0x41408688b09367) (w 0x14f42a889ad1b2e 0x1e3c35281c70f6e 0x26cc4d489c10f4e 0x1e9407b8a20838f))) (q (q (w 0x26942b181c89353 0x1e3c35287a7038e 0xbf44ce41c79382 0x26962b38d968393) (w 0xb824d6c2fd1381 0x70c0f982171876 0x26b44ce8caf136e 0x71e16281c71392)) (q (w 0x71c10bc2ff1329 0x34f20e3c9c10f46 0x71c4e2899583c2 0x71c4d6899c838f) (w 0x89a0e3c9c1042e 0x7224d6c1df005a 0x8a416e82db1102 0x26b4458804d044e))))) (q (q (q (q (w 0x71c4e089b705da 0x30ec13f41c78192 0x7cc45882fd133a 0x3240e382ef00ae) (w 0x270416289b70386 0x71e13c82228387 0x7260fc80d1021d 0x70e10b81c31d5d)) (q (w 0x75a10bc5dd0a65 0x70c4e041d78402 0xb7658485328387 0x2fca458c78905c9) (w 0x159c5b4499d83ce 0x1b2c66349b389f2 0x19d46a349b783c2 0x272622f840e938b))) (q (q (w 0x1fe2510c46f07a5 0x190a584c7bb0bce 0x166c5e24cc78b46 0x351e27e8d6c978b) (w 0x35b63d1832d1d6d 0x320461d83670d31 0xdb45ad46999c0e 0x1a7424d83f89903)) (q (w 0xf143d085269b2f 0x3b766cb8b009c0f 0x3a624e0c2f71381 0x1c6c7494e998326) (w 0x3b7e0f1822a9d27 0x1a02770c2cb05dd 0xadc1144ee383c6 0x3b9e40d8e309dcb)))) (q (q (q (w 0x3b0433a86bf1b2d 0x16646854ee983f6 0x3bae4078cba9a17 0x2312776c3130735) (w 0x124c3374eef8e3a 0x13642b5866e9de3 0x32ae1658caa9de7 0x37ea77ac05907f1)) (q (w 0x19d45814ef786da 0x3be601e83d29607 0x3bee37984d30ead 0x70e0e189c11331) (w 0x12821d5c3ab0ce5 0x11dc73b44a18306 0x26664098e4e8ce7 0x268221dc5670875))) (q (q (w 0x1e8c59e49a18ad6 0x2c663d08b189383 0x35d259ec4671d0d 0x203c7484d758f36) (w 0x39de2b38e829c9f 0x2c0a741c7a31d6d 0x16dc5614b038d7e 0x37606e88309587)) (q (w 0x373a418c55f1aa1 0x1e8c4db4d518abe 0x2d9e3cb8b66936f 0x23fa41bc795106d) (w 0x1eac65948ff8da2 0x2db63c78b6c9967 0x36ea48ec75f1239 0x205c34c4dbb8f56)))))) (q (q (q (q (q (w 0x356640b8d588d33 0x2e251ac81f1469 0x1e5422a40b98f62 0x373e2ae8dfe88ab) (w 0xb720aac5f702a9 0x1e3c6e142dd8f5e 0x37fe2f38e2a9b87 0x13a26dfc78f1b7d)) (q (w 0x3fa274c4eb087e 0x18b207ec0fd0016 0x21207fc6290892 0x1ebc58444eb85f6) (w 0x18b63c88cb28c53 0x38da584c5431b75 0x169422a4cb386fa 0x2e463cb8b9088ab))) (q (q (w 0x254a0aac4ab02a9 0x2cfa6ddc9e300fe 0x34f2715c9e300ee 0x446c54e3783b2) (w 0x646bd4d8b8012 0x382665a8e089af7 0x1e0c1758e111555 0x2e6e5cd850c9c23)) (q (w 0x2e0a1ddc1c30775 0xad43ab4e879022 0x11bc29b42b58dea 0x3ade26d866e9d23) (w 0xf6c2a784f70a69 0x13642b74efd8f62 0x202277fc6690cd6 0x1ec453e4f0186fe)))) (q (q (q (w 0xf6c3464f038f56 0x3c1e3e2878a9e0b 0x3772784c8131c85 0x1d743b18557169a) (w 0x176c321475d8ede 0x237c30047638f6e 0x3dc6ca460190ee 0x149c20d852291bf)) (q (w 0x2224286441b91be 0x2d3655b8af70b4a 0x299a6cac4b90ec5 0x264a785c5ef0bd2) (w 0x260e78589830bce 0x32724c9c5e91b9d 0x644944c9d8a92 0x3c2e4a88015001e))) (q (q (w 0x19aa778cef10cd1 0x1cf2786c4d30b8a 0x3a92138c26904e2 0x7ec6574f0f8aca) (w 0x1cf412488fe9e23 0x2bbc14e4f138e6e 0x3c561f7887495df 0x1fe2758c3c71d61)) (q (w 0xb7278bc7c10be2 0x17cc2994f198bf6 0x17c42fb8b208be7 0x13240074f1b8386) (w 0x20446954f1d89aa 0x1de43c285269e3f 0x190422b863c9e43 0x333e0e18cce9e47))))) (q (q (q (q (w 0x20aa387c1c30e1d 0x70c5c3482b8386 0x20ce0e18832970f 0x1a416c1c31059) (w 0x70c43e40078386 0x21fe0e1887e90fb 0x213243dc1c310f5 0x70c117484d8386)) (q (w 0x281e0e18a06845f 0x2c82182c1c30609 0x15fc31341c38386 0x3c960fc82289643) (w 0x2712793c57f0c55 0xa540e149c58d7a 0x12dc51e4295897e 0x7ec35f869c9e53))) (q (q (w 0x9443a84f2b8cea 0x20ac4204f2d84ba 0x21b40f8482b80e2 0x12dc39e484190f6) (w 0x177c2c78af890f7 0x3cc62f387fe9e5f 0x640078015122d 0x133c3a64f3394da)) (q (w 0x20cc21e4f358de6 0x360e0d08d829e6f 0x227a644c64d1911 0x1b243a74f39896e) (w 0x59c0bd81689e77 0x11b62368e9082f7 0x1fb429b87c70ba5 0x3bbe7778dfa9d23)))) (q (q (q (w 0x32e63c3877d1971 0x3cf6114802f0445 0x2125acc78316b1 0x156452a4f3f991e) (w 0x1ea453f4f418ac6 0x9840b44f438f4e 0x7345f04f4584c6 0x3d1e2a28aaa97c3)) (q (w 0x16b642788db0b59 0x1a7a427c1e90d01 0x22d20fec1fd07ee 0x203246dc5e50bbe) (w 0xedc79b4f4986ee 0x3d3601684309e97 0xc427a7c3c70a42 0x14ca7a8c77f0f0e))) (q (q (w 0x1a8a7a9c7af0bf6 0xae44ef4f5583f6 0x1b7c47b4f579502 0x3d6654488f78db2) (w 0x277a7adc36d1519 0x2a1436d82f51e56 0x3d7e02883f89ebb 0x28ae36e86db1455)) (q (w 0x23de1c4839111ed 0x2a127b0c6bb0d39 0x1643514f6385fe 0x3d9636e86db0406) (w 0xb8c3c580cf112d 0x1e8c36e86df1782 0x27ec1c48f65019f 0x22841f34f659eba)))))))) (q (q (q (q (q (q (q (w 0xb147b243e7916a 0x1fb27aecf5d13f6 0x3d9636c86df0f3e 0x3d5a7b3c36b1315) (w 0x277a7abc6a70d5e 0x1eec55f4f6985fe 0x24645668f5b157f 0x3da415c8a810f6e)) (q (w 0x2a0415c8f689eb7 0x29e43d48357157e 0x3dae1b68a8d1eba 0x27ec27c87a5175d) (w 0x154417b8a511aca 0x24f45a587b70ab6 0x1b7436f878f1ed6 0x1ea4222844b089e))) (q (q (w 0x3d643528f5d14f2 0x3d6a5d7c3890722 0x3d7453c87a906ae 0x23de47b8a890f1e) (w 0x1b641e287a10cf9 0x29445218f598dba 0x3d5c47b855b0ac6 0x23de7ae8a79175e)) (q (w 0x1fec55485f50e1d 0x23de47b8a84975f 0x3d6e0cf859d0ec5 0x27ea7aec1a50ec5) (w 0xcf43f642f585ea 0x1e3c3c98a8913f6 0x277a7b5c6d90dbe 0x201c5464f639ec6)))) (q (q (q (w 0x1b7c2c687d90f76 0xc4c52887910db6 0x201a7b6ca89073a 0x70a7b7c6db0dbe) (w 0x8141774f718dca 0x38e671c82ee9ee7 0x83e10782c51ee5 0x294452186cb1eb1)) (q (w 0x23ac5fc86409ee7 0x15840d287b71246 0x3dbc40c8f33097a 0x112c15b8f0b0f1e) (w 0xae45408445089e 0x2a147ab87a91ec6 0x2fe636f86db11ee 0x1b6c5fc8dfb1511))) (q (q (w 0xbdc4fd4bf991ee 0x1b7c3f681e51edf 0x3dd654486d9047a 0x1edc321878d1d51) (w 0x24344898b4b11d6 0x12f42b081a515e2 0xa2c1ca881f1e66 0xadc78586d90dbe)) (q (w 0x1eb4222844f0896 0xae45408f570e06 0x244e5fc8a8d1ec6 0x3dd2754c78d1ed5) (w 0x2a1454489130f36 0x3dae1ed840e9227 0x262c0da8f6d0cd5 0x3d642b48a611e32))))) (q (q (q (q (w 0x129c25e8a6d0d96 0x243c14e8af10bba 0x248455b8ab3159a 0x14f43db891b1232) (w 0x1eec3e987030f5a 0x17627b6ca850f1e 0x3d64332866d0376 0x129c25e8a6d0d96)) (q (w 0x243c14e8af10bba 0x111448c8921159a 0x1eec3e98703089e 0x1b7c27c878a8bb3) (w 0x3d663d282c50dba 0xbdc2a889fb1aca 0x2944227844b088a 0x17643db8f758ab6))) (q (q (w 0x1e3c7ab87ad1eda 0x2a045fc8a8d150a 0x112c15b8f0b0572 0x23dc7b18445089e) (w 0x37f22ecc9130516 0x2bc44868b4b0ac6 0x1e3c2ec8a430976 0xadc785828b150a)) (q (w 0x1eb4222844f0896 0xae454089130e06 0x17665fc8a8d1ec6 0x3dba486c6a71509) (w 0x2bc425d8a43136e 0x1e3c3db8921121e 0x1eb436c890d150a 0x24365468a810e06)))) (q (q (q (w 0x2a142b1855b1ee5 0x244c2ec8395121a 0xadc15c8f0b17f2 0x112c222828b1ec6) (w 0x2f7c177444f889e 0x24360e98eda8bb3 0x1762489c3d50a61 0xbfc4ef81fb05ee)) (q (w 0x113c53c88f7150a 0x8f40f28f64889f 0x3aec33e45d99512 0x1b6411b88f78cfe) (w 0x28404242378dba 0x7943dd8b28936f 0x17043354bdf8626 0x1b7436c8ba897f3))) (q (q (w 0x3b6e27c8f0e9753 0x16fc3ce84f918d9 0x1b7436d8f549e17 0x1b7c306880c8dbb) (w 0x1e8c5d44f0f8db6 0x59401981629753 0x3d5e3d0867e9eab 0x113c7b2c2fd1429)) (q (w 0x16543ea444f950a 0x8644644f6d8f7a 0x232638381c28433 0x3c127b9c7bb0fad) (w 0x2bbc4718769169e 0x1eb425b86a90c82 0x21ba7bbc5e70e06 0x1c3a437cebf000e)))))) (q (q (q (q (q (w 0xcec4b5470f8b22 0x113c0c3819d0746 0x17bc0c98aee9d7f 0x3dee2d1896a9ef3) (w 0x18e27bec3030385 0x12dc2a38f7f8bce 0x3dde2a38f769f03 0x2dee3d68b7b0539)) (q (w 0x24f43b788551e09 0x1c0c3d6829d16f6 0xed46494f8387b6 0xcec1d14c9381ae) (w 0x1d8c2d1896b036e 0x111453684e31d7e 0x129c754844f0896 0x11165428a430ac6))) (q (q (w 0x303636d86df1819 0x113c36c86db1e75 0x3afe40b8c0c9d53 0x3da2222c4450bb1) (w 0x1b6436d874f0d9a 0x262a79dca85089e 0xd5c1b5891f0bde 0x111417a4f85950a)) (q (w 0x1e9c79d8ea913be 0x28545428ebf151a 0x1b6c3a9874f0d4a 0xbd622786d91502) (w 0x1d3c222c6c9136d 0x2a0422786d90db6 0x347453042f585ea 0x168c2f38a5112d6)))) (q (q (q (w 0x1d8c320858d0b36 0x1e9c26e8951034a 0x129c542878f0ac2 0x2a145158f6892a3) (w 0x1edc2ed89509a3b 0x2a143c785610f4e 0x1abc5d489de8bb7 0x113c3a88a850bb6)) (q (w 0x29e47b786d90db6 0x3dba2edca851a3a 0x38e236cca851752 0x3e1411e82370efa) (w 0x347453c86ad0db2 0x176c5218a850ac2 0x20745448ebf151a 0x2a0450a882114da))) (q (q (w 0x1ab47c286d9041e 0x176c5218d1d14f2 0x158475f8a8d047a 0x2074544882114da) (w 0x8de5428a81142a 0xc4c19d8f7b16c9 0x1b247b145db950a 0x1fe211bc2371502)) (q (w 0xbd236cc5eb0e1a 0x8de54282fd046e 0x346a17ac2fd1509 0xd646ab470d8f3a) (w 0x19042c88ca886b3 0xc5c3eb49518c7a 0x28ac53c49df8f7e 0x3dba521c6a50d4e))))) (q (q (q (q (w 0xbd450a881f0bb2 0x17665448a6d150a 0x2a12540cf2b14f1 0x290e7b182371486) (w 0x28ac36e86c51de9 0x1eec14e444b8896 0x2a3440c8c0c8dbb 0x2b342258a790dba)) (q (w 0x3d8c52187b71232 0x8dc2ec878f14da 0x2a143d585510a56 0x2a0217ac2f5142a) (w 0x1edc48c8acd053a 0x8dc3c78f630db6 0x1eec54287a71486 0x29b41ab8f0f151a))) (q (q (w 0x3dd42ec82f514c2 0x31ec7b2444b950a 0x29b436f891f151a 0xbd45308a850bb2) (w 0x2a147ba844b1486 0x1cf4124873685eb 0x28544ca89fa8897 0x3d8c54482fd05ee)) (q (w 0x168c60545d9950a 0x29446b7896b1457 0x1edc49188eb194e 0x2a143c785610f56) (w 0x370c18980ce94f3 0x262c52881930b36 0x29840858f59021a 0x28544fd82c514f2)))) (q (q (q (w 0x176452182fd05ee 0xbd654282f50ac2 0x1cda53cc0d71d5d 0x2adc37187d508ae) (w 0x2a06490890f1236 0x25aa544c8191015 0x1e3c11e833b17be 0x33c11eca850bb2)) (q (w 0xb147ac810d14a2 0x25ae1b583a0819f 0x1b6e36d86df1a31 0x26a475780ef112d) (w 0x2adc1cc823d14a2 0x262c48d8107036a 0x113c2a885fb0f6e 0xb14521878f1ec6))) (q (q (w 0x2a343d382f713f6 0x2a1417e8a150db6 0x8f62ec82f50bba 0x1edc48d8ab7019d) (w 0x1e3c7ac8a510ab6 0x290c17b89fb0bb2 0x285436d8a8d0f4e 0x2a1417a85dd05fa)) (q (w 0x17ec7b3823c819f 0x1b6c54680cf14c2 0x177454282fd142a 0x35a44c540cf85ea) (w 0x208c2b085ef0bb6 0x1b6c54680cf14da 0xbdc50a89fb1486 0x17742ec87d305fa))))))) (q (q (q (q (q (q (w 0x113c11b872f05ea 0x13bc5a640cf950a 0x207c2e38e42846f 0xbd60798c24847b) (w 0x108e211841d0d01 0x1d4a227c4a71735 0x1da434745d989be 0x1b6e381829d0bb7)) (q (w 0x1b7e13782750d1d 0x1d4244bc03107a5 0x185478f498b8d92 0x20cc1f1853493f7) (w 0x1154371873e942b 0x14bc2438da68e7f 0x23742d74a438bee 0x2941ff45af90f2))) (q (q (w 0x21e621980c3093a 0x285a46ec33d1d79 0x1f1457387f31a0a 0x3ea528c79f143a) (w 0x298669c8d3d0072 0x1fe2536c8190739 0x207c4c24a858f72 0x2a3619e8c050746)) (q (w 0x2b9e0d681bb1309 0x29b25a6c28b073d 0x101c1dd4a6d86da 0xbfc0424b9b8046) (w 0x357419f8c769753 0x1eec11b843c97bf 0x3cda605c5f10bee 0xe8a606c3b907ae)))) (q (q (q (w 0x2942612c33d103e 0x3922528ca1b11ba 0x80c34f4d058f8a 0x34363e18d0c9a33) (w 0xf843818f17113d 0xc0c3fe4d1b87b6 0x1c546074d1d8f86 0xdb44cf4d578d76)) (q (w 0x35760678c171d96 0x33c1b6899f06ed 0x16942ca88b49ad3 0x1bb436386809b87) (w 0x27d45748a729c87 0x20647374e4994ea 0x2a6469c8a029cdf 0xedc1ee8c0c9d53))) (q (q (w 0x206c40e8a0e981b 0x3ab601a8eac9d7b 0x29d275fc36d1a05 0x7341774f0f903e) (w 0x20445074f1f839e 0x3c3c50e4f3b9026 0x30744bd4f0f9e76 0x25ea79dc7c51026)) (q (w 0x33b46814f599a56 0x19d438a8f6099db 0x3d861b688089a07 0x29cc5078d3d13e9) (w 0x27a43e28f609ec7 0x1dfc33e4f659406 0x27a44098f649ecf 0x1aec33e4f659406))))) (q (q (q (q (w 0x3dbe37d81ec9ed3 0x3da27bac7b91009 0x27f43cd8f698cea 0xd9a7bdc9f715a2) (w 0x33c1204367819e 0x2b5e0678ad68483 0xcda5e7c0cf179d 0x33c1994337819e)) (q (w 0x2e2e0678b8a8667 0x193261dc0cf1875 0x33c439464d819e 0x2bfe0678afe90e7) (w 0x8221bbc0cf06ed 0x33c4624209819e 0x2e3e0678b8e918b 0x335a66fc0cf19bd))) (q (q (w 0x33c0074cd7819e 0x28b60678a2c801f 0x5263fc0cf18fd 0x33c00c4015819e) (w 0x33860678ce08033 0x2002684c0cf1a11 0x33c6c24801819e 0x1a6606786989b0b)) (q (w 0x377a6acc0cf1ab1 0x33c64b4ddf819e 0x37e60678df8992f 0x356a565c0cf1595) (w 0x33c2474d5b819e 0x212e067884a891f 0x220251ac0cf1469 0x33c7664881819e)))) (q (q (q (w 0x3b2e0678eca9d9b 0x3c7258ac0cf1629 0x33c6bd4f1d819e 0x32260678c889af7) (w 0x2f827a4c0cf1e91 0x33c7774be1819e 0x3bbe0cf8642819f 0x140a7c2c2071751)) (q (w 0x340c4da45038f22 0x3e1e0e689cb137e 0x3e264b2833b1675 0x249a7c5c28b0731) (w 0x213468a4f8d801e 0x345666a8f48909b 0x2802724ce49141d 0x6446c4f8f9eca))) (q (q (w 0x3e4e3c887b69f23 0x33e40d881ad1285 0x33e615c896a9287 0x3e5640c881714dd) (w 0x76419c877717b9 0x3e5e162848f1ec2 0x3e5a063c11b018d 0x7346574f97989a)) (q (w 0x3e6e17b89e89f33 0x19327cec2f71405 0x202414f87831f32 0xdb440c83a1073a) (w 0x39c5e989f50376 0xe8c19c83669f3f 0xd9c1ce4fa18742 0x3e8414f82ab1876)))))) (q (q (q (q (q (w 0x1d8c6858f389f43 0x1edc49188eb074a 0x4fc1824f398f22 0x1f7c39b8d3104da) (w 0xe9444f895f0e7e 0x303420a413f804e 0x4461d280db0222 0xc4c1728cb90fbd)) (q (w 0xc1671481e10f46 0x1cfe71480e11a6d 0x2b9c4b281b512a9 0x3036736896495cf) (w 0x2adc28683b50609 0x13bc3db891b15ee 0x2ea42a187ab0f22 0x2ea406b873f01ae))) (q (q (w 0x328e38e8ca2860b 0x18b265cc1f31875 0x1c743264305860a 0x205c15c880b1a66) (w 0x2f246554d3186e6 0x345c14f82ab162a 0x4fa655c1ad06e6 0x27f479c86370222)) (q (w 0x2f34487899b1a62 0x248c4908af7156e 0x25e428187b71236 0x2f4c07280e71402) (w 0x13bc2f485e50bbe 0x17742a187ab0f22 0xa2c1d141119752 0x140e00a8f8c827f)))) (q (q (q (w 0xaac1b34d318032 0x3e7a699c39d0746 0x3e745d485dd0222 0x1bc433f4111860a) (w 0x18b2182c6c903ba 0x1b2411141118222 0x39b60e78f989a6f 0x1b240ee86f10d01)) (q (w 0xed402e844e9e73 0x113e79c822b0eae 0x273c57d86bf1805 0x3e1453c89ce9807) (w 0x2822088c1111f36 0x4443164f8d9666 0x3e666b48c768223 0x2b5c7cfcb150731))) (q (q (w 0x4442ee8ebe9f47 0x3e944ca8f9c9f4b 0x2c527d2c1111752 0x35645854fa78662) (w 0xd9c58a83a09ab3 0x361c4098d589f53 0x2c526acc79f067a 0x2c52612cc251ada)) (q (w 0x3eae1d1839d06c6 0xcc44628b15145d 0x23747144a2f9f56 0x3e144e780d701c2) (w 0x4447d2862d1f36 0x18b60f182268223 0x7227d2c3810481 0xb2c18882ef02f2))))) (q (q (q (q (w 0x36c50a41c98482 0x150c3d584ef13ee 0x3eb6046803e942b 0x2ea27d7c31d0fbd) (w 0x3ece06b8fb19d5e 0x39ea706c6cb1c19 0x547c84e7b8d7e 0xbf40884f91801e)) (q (w 0x23641998aa68223 0xbbc083810103e6 0x3ed6162837f1e3e 0x1a027dbc71d171d) (w 0x38a27dcc6c90dda 0x72c1724fbb8692 0x7d41134fbd839e 0x3f063668b329f7f))) (q (q (w 0x3ed64c88fb512e1 0x29447ac87011e75 0x7845ee4a5195d2 0x3ed417e8a509e77) (w 0x17a42c685dd1752 0x243c319859d0b36 0x1e4408887b71242 0x8a2528c7ab0a86)) (q (w 0x39ea7acc2bb0d9a 0x3e827dac7a303c2 0x2ba44e38fa19032 0x7ec6428a689f87) (w 0x121424582ef03de 0x28944c2860106fe 0x43c0648c0c8917 0xb145078caf03f2)))) (q (q (q (w 0x1694245816b05fa 0x150c277852b0b52 0x276416281110aee 0x3922245ca511f0a) (w 0x4442c6848b05fa 0xbf44bd448b94a2 0x303617e895c944b 0x16a45738a25035e)) (q (w 0xcec5364ae78222 0x2a9c17e88bc94db 0xbbc08081f30666 0x28941bf81071e3e) (w 0xb145d48ae714da 0x255c7d08c0c944b 0x16a45d48ae7144a 0x34540e44a258222))) (q (q (w 0xb7c3bb81d906ee 0x36da536c2c51676 0xd145d18ae786ee 0x35a21a2c99f058a) (w 0x22f40fc82ef1382 0x2a9c5368c8581d6 0xb14295899f068a 0x177408885a91752)) (q (w 0x29b617e848b0376 0x22f268ac8191f2d 0xddc06882ef03f2 0x5a40b182df04b6) (w 0x2a9c6428aa7058a 0x29b41628c4d068a 0x2ea40b58d15181a 0x122c2d48a51144a)))))))))) (q (q (q (q (q (w 0x14ac2ee81110b1a 0xddc1998b2c868b 0xbf41a24a2586fa 0x294617e8a1a868b) (w 0x29b640c81b51f2d 0x7544fd8c4d091d 0x29420eac2c51022 0x29424fdc52b14da)) (q (w 0x14ac0ea89fb1f86 0x177424583451752 0x3ea20eac1110b1a 0x2064699832f067e) (w 0x122e05480ba868b 0x17742cd82fd1f1d 0x27a24fdc1d50222 0x29b60dd8a5185fa))) (q (q (w 0x2734536834514a1 0x27ec4fa899b1f0a 0x75408885a912b6 0xf5476089ec94db) (w 0xdf43cd8ecc965b 0x28043e288111012 0x266c4fd89f514da 0x4442c685dd03aa)) (q (w 0xabc12041d585ee 0x1b34112837d8546 0x29b608388d893f7 0x3c7c1a24c0d9322) (w 0x6ec1a24c8586da 0x279475f89ce868b 0x34563d18f3a93cb 0x16a44b98d338676)))) (q (q (q (w 0x3e144f38a030222 0xdd41204e4983aa 0xbf450e437586f6 0x392617b81d51c92) (w 0x41c4b98b4311c1 0xcf45e089830b3a 0x298279dc79f058a 0x29d461281bb0192)) (q (w 0x141c5018ea91e76 0x3aa650e8a991396 0x3cee0dd83431f55 0x3aa27cbcfa712d5) (w 0x279c088852b05ee 0xbf40ea8e491f0a 0x7560928f9e8223 0x722088c111194d))) (q (q (w 0xdb41cd829f0556 0xae4067839a8393 0x127c3134e4986da 0x2e3a313cc27182e) (w 0x3cd43f6875704fa 0x3aa63cf86f3099e 0x3c00c80150035 0x38360f08e0c9e6b)) (q (w 0x249a7cfc4690865 0x1b343aa4fa7859a 0xb0c0634fa989b2 0xb0e462839a818f) (w 0x20641b682ab0741 0x3f161b182409f87 0x329a430c0e110c1 0xbba7e3c1110bce))))) (q (q (q (q (w 0x34cc5d44fc983f6 0x3b3c064801a9f97 0xcb461d8b1503e6 0x255c4aa81071a2a) (w 0x17ec5d48fb11f96 0x255e0888fb3197e 0x22f27d1c1251f45 0x3ac0788fb1820e)) (q (w 0x255c4bd895d1d5e 0x17ec5d48fb3197e 0x1e1c17749578222 0xdac0fd8b01197f) (w 0x3f2e7d181629f67 0xf544f786c51f65 0x2854419853507ba 0x2ea427780db01ca))) (q (q (w 0x25e460589191566 0x246c4f589e90bf6 0x150c3c881110f6e 0x3f2a1eec9570f56) (w 0x27da50ac3990556 0x7479e8d1b0d7e 0x4044fe8535124e 0xa7c0f982091042)) (q (w 0x266c4f5864d067e 0x324493433f820e 0x3e8c0b280331817 0xcfc1cc8a150556) (w 0x14442c6810706d6 0x21844ad83dd0a26 0x27d44f48979036a 0x2ea427789571336)))) (q (q (w 0x8dc57b85fb1f8e 0x2b3455987bb1236 0x1e4408887b71232 0x1cfa11bc7ab0a86) (w 0x3eec4ae433f81ae 0x35c19f8a1b01c2 0xf7669c8ad4867f 0x303239fcd3914e5)) (w 0x77c17489910202 0x319a174c2df0396 0xba40f2836903e6 0x174c3dd0e7e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,792726454290980997),(42,113260906135695),(66,1376296),(80,1843241),(87,4686035992510107975709),(92,124825649627337670391423046),(99,130869245478019521155596307),(103,77078356138407532741238946),(110,15237379929192672763923),(126,116560313417877),(127,1144037465621446814),(136,4649124500410815144021),(138,109959216570455),(149,9224371956933029240979),(150,75564874335441879278280851),(155,544759509646406076895413289100),(158,708130115659372115452030607389),(159,1153027620096704561),(162,633902378470266619079974944941),(165,837758051981418645),(170,124826276857160326758129737),(183,103669742959008987713650758),(189,67405731857672160349945996),(213,515043811359123902082040602744),(225,262470492037476332793191841836),(226,1315075283132653572),(227,8560149533948669903012),(228,5192928283520622974146659508043937),(234,3914975527545450087381877440880795),(235,130857454854319),(242,869298644079460476),(246,810742502202318980),(248,1324083581899038726),(254,8560329705974398263431),(258,1035923583082487942),(260,77379554359460933129224351),(262,116558702747783),(263,1035932380047982760),(264,314470925933316346883594387473),(265,35062649212482430412857364),(267,12618577314011329257554),(268,1062957276078612647),(279,1769972931565568044),(283,2535600813986337435464735776047156),(286,1139540463197888669),(288,102266259734690),(291,963874785808597141),(312,13577312602188096593959),(319,103366241173637),(330,1248986025796747394734326425294449235749904430),(333,111225344864159680946511889),(334,14093884496544566927454),(340,72845455265533977341075596),(346,77380587593332631719485585),(353,77380587377136757714043042),(359,9408938480159858057363),(366,115465033918161135642280023),(367,103366241058964),(372,477899565293160445916060581918),(378,990910679572783237),(386,1099010815397568681),(405,14130714927699797540944),(409,851279847053607069),(411,1139514621251829917),(415,6678482531195308998677),(418,9408852893622244491421),(423,1135012671898681500),(426,1099005867595505828),(428,14093884494345342033979),(435,1148524020670759074),(442,105014904504479),(443,140200551743650),(446,1085469776657326242),(450,38388006895679902000398401),(469,26643054691),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,22972247214609227875139588),(478,1459212463857246212),(489,954875284611965060),(498,12027664488512367419431),(499,2150187984958800258232302042628102),(508,963883583378350214),(509,1035941177416278150),(510,1035945575462789254),(511,1035945575865442438),(525,4949452701291341583086985149694086),(529,1062960026334036105),(541,120960709206217),(542,15053020595190753755202),(544,923326993851793540),(546,16175145185),(547,932334193106534532),(549,13577312605488242360365),(550,986377388634980484),(551,1569455793016440002393212236552394054176032803827401506889),(552,119860593524899),(554,114860497212358231730036813),(560,703177750449056501326776868884),(566,1153060606586691772),(574,12027736547755672788998),(580,314471832295657679477908611092),(581,53199193144132843315757192),(583,9445881505702007373986),(592,14966702223),(594,8892371093253319286929),(602,99517748977797),(607,2271892346101135253292025345753104),(628,1080987069898621072),(629,11275280449),(640,9335151503865355395219),(641,8043708269822869651508),(642,981902380739747986),(647,12544200349672429617172),(650,12618104422856248696905),(651,2352999702199755993894608833871892),(656,990910679573102740),(660,9261364524272049627284),(664,1540282755513507910),(667,1153060608667254972),(702,126941712488478997090025498),(726,2150173130585465956269840052797468),(727,2515281263158786803703400460992540),(746,1135030266232471708),(748,77380144857966263972266129),(749,108203399286036679835312166),(761,103367511418528140333039647),(768,2555846082366163931527589801771038),(769,2555846082063747991168796903096350),(787,633902378470176560832933511326),(788,14093884498193632993367),(790,1044928033423687813),(799,14056855885013754445856),(802,292188911588520834529724375060),(806,869298643609600157),(809,76473782561664169179316385),(825,138554573168781),(832,129757942939812),(835,131401304367238),(842,108205022599515166208704582),(844,9408924951217087725728),(876,115457101795695841048797263),(877,7748766872050815147554488925798438),(878,14093884498193834369118),(879,108203214755541699262930991),(884,292183169190877666690479087648),(885,1639378441399271468),(895,1135039063399170220),(902,9335043411426850447508),(903,21104030009139818081447655068085469228),(904,13503521126143398363182),(905,13503584177088541343790),(916,1080995317645164718),(917,1144046262788145326),(918,1144045712428351662),(920,1144006670839177256),(922,1098984424098644141),(942,36573843412016810471006228),(945,2454463750953809599533818548191264),(947,1540282755513507891),(954,124826092412252981700476978),(999,9003029041897000100018),(1000,1144052860663316666),(1016,1540284404713701407),(1018,9408812373322977894598),(1023,1720444884026638398),(1024,9408924967160811716770),(1044,869299192425062449),(1045,178283314408939000453610389508),(1046,1787965337157812228),(1047,93394131665628081068408852),(1048,12101532540045925842961),(1049,1842008532686258180),(1050,1126034062429536443),(1051,126035128795223068785541180),(1052,1153027620096827559),(1053,14020376745076497219676),(1054,3547445),(1055,14020097521899197530204),(1056,32038674249289998237229062),(1057,3252489),(1059,81304430810679363213336642),(1060,3318031),(1061,58337681405932862709162129),(1062,262462633392378466706752110620),(1063,1062977068563013765),(1066,3449191),(1068,3514649),(1069,3547417),(1070,3350811),(1071,3416349),(1072,12544348986602209058845),(1073,3547421),(1074,9335065929974743187604),(1075,3547423),(1076,1950107019310694408),(1077,3252517),(1078,3252519),(1079,487303957653347351237809703411875531767812),(1080,1098981675319214200),(1081,9445602257235269124253),(1082,1013430327178879174),(1083,14499618272979467206722),(1084,315820256148460409418912161102249963167880),(1085,111225344864159682557190192),(1086,1819512527466643500),(1087,1842030525603495980),(1088,9002880407714322096305),(1090,3416373),(1091,8892402627796626964589),(1092,114852565098911131373248581),(1093,62871263824369476659413128),(1094,1035925232349929606),(1099,954875284611965065),(1101,2695489),(1102,3252549),(1103,262470492037476336092465086468),(1104,3252551),(1106,14942340130748496445506),(1109,1153059506269577376),(1110,3481929),(1111,129661131472797063147208712),(1112,1098994319703179412),(1113,80273342496875),(1114,14610298737421724516418),(1115,756685010740740136),(1116,900800198816596040),(1117,954843394345042004),(1118,864771401797632064),(1119,1040453574143418569),(1121,9408852905718483009695),(1122,1139516821281816738),(1124,18777597050402363529304283675741339692),(1126,287229897655069168270947024904),(1128,14130737436900499054674),(1130,3514711),(1132,1134987379439861884),(1133,119687567288493311217205314),(1134,1139514621720789020),(1135,7859209291242790887558),(1136,1143994578694602878),(1141,3514721),(1142,1080944183911415920),(1144,963850593599782998),(1145,1144046262788087982),(1147,73753182904654541010337960),(1148,3481959),(1150,2576168112700828883343039884091474),(1151,37480722203628425615786028),(1155,1035908187637710950),(1158,129757941899301),(1159,3481969),(1160,5760439563852157033776580529463316),(1161,1540340480276627543),(1162,1139538264241840292),(1163,1008886589873487968),(1166,37783396443447944108728380),(1167,38388007003775639510253630),(1171,810728206269186100),(1172,657604719426961424),(1174,6641539505101927538740),(1175,102763306749625409194074141),(1179,3137845),(1180,314473646569853334957396074527),(1185,725166955476254736),(1187,4464634540025644245065),(1188,124523196739434889154707464),(1191,7010564481112278597672),(1192,67797767502730360792979215978949263392),(1199,309519165997544756919897989124),(1205,1153027619291398303),(1214,711649014467035166),(1217,1144031963700273247),(1221,8892402629995650220201),(1225,2454463750954141640924395534024735),(1226,139101174407337),(1228,140204712665261),(1230,1139538264241643693),(1232,1085491219550249096),(1233,119860593524856),(1234,968391031363379333),(1236,959366238378991749),(1238,8560104494653659848837),(1241,118211795820692),(1243,1843368),(1245,8892344072204908036229),(1246,66797837569719464983461948),(1248,12148121757),(1250,130857387614409),(1252,812121612837113087063264665670),(1256,99517144924307),(1263,14020088509751603191861),(1266,9408839369076446330920),(1270,8486403092793753395252),(1277,596747854320938922644857962632),(1283,8052963399303364421297108674953220),(1290,36557684859612731954942076035150356628),(1295,8855473082259450224692),(1296,1067469673342738564),(1297,1139510222869659781),(1298,77076068471913219095765140),(1299,810733703222796349),(1300,77380144799411771899838671),(1301,12987070831177568550941),(1302,9445602263832338890897),(1303,9445872482559229968544),(1305,1135011022027219100),(1306,1139534413736198289),(1308,116556286402649),(1313,7748727257969816292311925057536079),(1320,105565196853300),(1328,9335007370533055725714),(1334,1134994527070748796),(1340,12148088853),(1344,933444573054567718107344601165),(1346,14094442945647475540062),(1348,9408911458013143376062),(1350,76471679349086047502598174),(1357,954873080286290009),(1358,103366958043230825345597513),(1359,103366958043227526810714191),(1360,1008923978503233625),(1361,2892057),(1362,99517413433477),(1363,846776247090651269),(1364,14093884498194169839678),(1365,12618104422856315822165),(1366,7708157486397560813708492415868996),(1367,1720444882952806462),(1368,77077323026176458423279776),(1369,3383639),(1370,2576175540341064627155384631164976),(1371,3416445),(1372,3121505),(1373,2535603292888878138225496202870816),(1374,1071984270166614182),(1375,115457101809206640602046526),(1376,1153061708313116883),(1377,1153060609002791125),(1378,1544783052847349768),(1379,9445881522748330311893),(1380,841834288957420180642357387284),(1381,9445818439363231744157),(1382,3383679),(1383,7969952822025367494789),(1384,1067452076055724084),(1385,134702322122872),(1386,9297884160865784561694),(1387,869299742987010207),(1388,2892061),(1389,3137913),(1390,9408979022452780179644),(1391,108203399286036679835312198),(1392,725145517147291678),(1393,19275672069133640936976286897315938316),(1394,12950091770787864870978),(1395,9408641214544354812066),(1396,1148557007965921461),(1397,2892119),(1398,2576168112700718175857000131002400),(1399,2576168111189302646921681460396064),(1400,111225640025578959729721392),(1401,1157494381789249600),(1402,9445872506202488479932),(1403,3416405),(1404,2352999702804366491168061698342932),(1405,1049444271125954600),(1406,2494976570029928184136791969284128),(1407,77380144655277888233537695),(1408,1044962122311188649),(1409,127008023060649),(1410,3449173),(1411,19275672131039408277628379748389519372),(1412,4464535454786058362900),(1413,9445818439365111021737),(1414,73752777004220180550230217),(1415,9445881522748867313852),(1416,9408979022453115945148),(1417,9334908288592877338778),(1418,869296994543542434),(1419,7969952819276588228756),(1420,1013430876733325513),(1421,1153060609002799292),(1422,139104663568468),(1423,139104663273524),(1424,8265145769249180598430),(1425,9408924976506190790818),(1426,139104663568436),(1427,1098995419684708499),(1428,114852565098911130903347229),(1429,7933005284632488460420),(1430,7379508370331318935604),(1431,77380661380311127191584943),(1432,9445872513898734166197),(1433,77380144848956865694474416),(1434,9445872513898734067869),(1435,17046626391),(1436,9335025395928627650708),(1437,134153036538004),(1438,9445872495206566863053),(1439,80273342496888),(1440,9003002016999425859732),(1441,139100368904339),(1442,3514709),(1443,12618036865563303231561),(1444,127554691555464),(1445,3449209),(1446,9445602264933595349041),(1447,3383655),(1448,9335052421375286984858),(1449,9445872508952140120240),(1450,9445746394416664543325),(1451,108203214755541698256355366),(1452,1153060608667254963),(1453,9445818439365110866080),(1454,77380587593332631719485609),(1455,703187724824897537175839735820),(1456,12618117935304868028486),(1457,8892235973167320187016),(1458,38388007003775639376035900),(1459,14020097521897922011165),(1460,972894631594893460),(1461,53198639728292136364343429),(1462,103065538353158300222816316),(1463,9003056067342652514500),(1464,1099005867595538637),(1465,1044959372659728548),(1466,2271904730338006202848682145497134),(1467,3449175),(1468,3137879),(1469,2576168111189302633407583976308806),(1470,3449161),(1471,2892105),(1472,2109610786955935926285395525107720),(1473,1153061709319880926),(1474,12987016787981905764384),(1475,262468981064678267941168398340),(1476,1860038329056813126),(1477,76171329727821077353693380),(1478,76171182140357687318487176),(1479,1139514621721690274),(1480,314474553264218049226603929629),(1481,2535603292888472296343975930331168),(1482,2535603292888472287334577115463712),(1483,1153061708312854707),(1484,314466089824209518745889587232),(1485,22972210321121080456060934),(1486,8560081976655388745861),(1487,1139531116677685405),(1488,9335151507164628623556),(1489,7084401004151520624668),(1490,1098977826827509908),(1491,37783285731457754704044064),(1492,1376377),(1493,2576168112700238546999185020272672),(1494,12987016787981905764417),(1495,4259615217133407037068699517697311712884391967),(1496,102762974757773327792111636),(1497,9335151503865624019122),(1498,102762273731957281459183645),(1499,14020097521899197399100),(1500,2535588435190149223542019976560672),(1501,77380587521266241387438240),(1502,12581116359116990382112),(1503,309521886043754414385807376404),(1504,1098981675319574661),(1505,633898146676441616215547707565),(1506,841837009926003066741935742996),(1507,12654903335411828588576),(1508,1148555905367113890),(1509,114852565098911132782436397),(1510,3514697),(1511,9445602257235269116061),(1512,106389641527148872540094481),(1513,98966516178965),(1514,3121493),(1515,7708157486397560741648699153154068),(1516,277331515939624790701357154348),(1517,12544457057050414456900),(1518,134153036538020),(1519,5192928280800835027920022259622045),(1520,1040433780048076967),(1521,14094388937636923261046),(1522,12101573072442572193833),(1523,66497856896837421320347788),(1524,14020592917858611003484),(1525,134153036538029),(1526,37783322674486047780020244),(1527,14020088509751603462227),(1528,66497856833789775383339156),(1529,1139538264241578148),(1530,14020088509750529646652),(1531,3023201),(1532,77379554490085665703985309),(1533,9408830389920510238877),(1534,257518127491198472072242298888),(1535,1044959372659425413),(1536,105563586043937),(1537,846821413884138749086363287592),(1538,869298093987987615),(1539,841834289141892124979079913492),(1540,106389936675054051691593757),(1541,810729855536627764),(1542,1134987379305578526),(1543,130857454854342),(1544,1148548761561579679),(1545,7121298999746992791697),(1546,1126004373065261210),(1547,1153061709319880894),(1548,14093884496545103724606),(1549,1130533811484336284),(1550,1148555359906676895),(1551,66497856775239681491239059),(1552,7674638256168252850185),(1553,29319919509905216216023072),(1554,76472859994752709825937568),(1555,1153061709319749822),(1556,99136086640982995342229521),(1557,309520072839514945129158246432),(1558,1126034062429536403),(1559,1126034062429560979),(1560,1148548761762881695),(1561,1040437078246555688),(1562,38388006895680449608409117),(1563,114852565098911132782338093),(1564,96718234826099057001496593),(1565,869298644079460514),(1566,623995531359238162279860240532),(1567,99517748904069),(1568,9002984003701568995476),(1569,38388006855147505152696351),(1570,12581242475301330190396),(1571,37783433260371048564957213),(1572,9445818464106941358256),(1573,102763306749625409193877524),(1574,14362632350),(1575,12618144960200697258015),(1576,108203214782563847118676038),(1577,77380144799411771564171424),(1578,5192774758099788792620176973725712),(1579,812122821762932697843678453768),(1580,14429487224),(1581,2535603292888287801877792377241620),(1582,2535603292888140214412753074626580),(1583,314474552157359355011298205716),(1584,846786653983331405525146026057),(1585,127558852591782),(1586,1126034062765080754),(1587,12752167078),(1588,14093884498192089202719),(1589,14362591365),(1590,9003002018649834406021),(1591,103366241173651),(1592,16443228326),(1593,633897844481704544924962390160),(1594,623995531359238162279457529989),(1595,77380661380303427791585442),(1596,103065538357668497993728060),(1597,1148555359034204353),(1598,77379554463065167451390111),(1599,869296994543485073),(1600,9445881516148374446240),(1601,13245293718063838543942),(1602,9408852893622244475037),(1603,314470925933316346884198572070),(1604,77379554359460933263442077),(1605,77380144799408473029337248),(1606,12080578601),(1607,1474601),(1608,77379554476576516559077533),(1609,972894623742074901),(1610,8781442908838572581009),(1611,1139543209829220512),(1612,127006345150639),(1613,12986944727638820388893),(1614,299617157098853710880727294034),(1615,869298093987987519),(1616,9445818464105330712752),(1617,77380661380305077797257391),(1618,1130537662727880868),(1619,544992735825420373),(1620,123314603042287727034376258),(1621,42374254127143239493926618040561295517),(1622,65289668996512139671306309),(1623,140200686010534),(1624,103366240837765),(1625,1153061707843117231),(1626,1035937873579024425),(1627,138552693170293),(1628,7121294492298605027490),(1629,1153060609606951100),(1630,1044962122310688903),(1631,15235268774),(1632,9003056067339632058501),(1633,702630269400358997),(1634,124807187701924),(1635,106390084249003342497579037),(1636,812122821762932697843544236040),(1637,124806717800596),(1638,1067447680156934276),(1639,3166850113202627131669033295454382120826470417),(1640,1153061708783009985),(1641,14020376746176210174044),(1642,16040476847),(1643,9445881522745175875746),(1644,111225861386506744800010288),(1645,9003029036947452944562),(1646,34897455272798138047227799558209602813957587583056),(1647,77380661294708645384437919),(1648,9408924975956904779938),(1649,12885426217),(1650,106389051204313617334009887),(1651,869296994543140880),(1652,14429388830),(1653,106390158035981287140532256),(1654,9408979010356339785758),(1655,9408843898520101027960),(1656,77380661434342775969005688),(1657,9445872510600199241915),(1658,62871780364728738858016908),(1659,1148557007630377119),(1660,9445818439363701506207),(1661,9408812373322977894601),(1662,1139528917520589001),(1663,981897982156210240),(1664,62871559003799854209179781),(1665,140203907670182),(1666,1148557007965921437),(1667,77077913200374231879385247),(1668,539803519761609985081052635269),(1669,106389641527145573804253216),(1670,14093884494344268242975),(1671,118210385412126),(1672,1144032512651067518),(1673,106390084249003342833516576),(1674,12617949353),(1675,76171182081789450612244640),(1676,1044962122311188615),(1678,14093884494344268259387),(1679,14020088509750529450013),(1680,118208171376760),(1681,14093884496544902029359),(1682,14093884494344268161071),(1683,1531277205324726301),(1684,1148557009375576286),(1685,1153061709319749791),(1686,1139542110049312935),(1687,9408924967160811790498),(1688,981897982156111924),(1689,106115020169373),(1690,59490092511740755843565005894603890720),(1691,1085464278562291876),(1692,139101174407316),(1693,77380661380308928101482672),(1694,139101174407332),(1695,1153061705292939440),(1696,1720444884563615838),(1697,1157494381789184064),(1698,9445881516150925017278),(1699,972894630990749843),(1700,9003002018100078477460),(1701,99135754527527676485877801),(1702,7748752016770491319457928652120096),(1703,108312969494662),(1704,1585320401457192977),(1705,631425591586592153365460287678),(1706,95507501216557454743404572),(1707,140203907670214),(1708,9408979020801700700329),(1709,65894390187793823386845316),(1710,9445881522748464136256),(1711,8560262138234951237713),(1712,1085495069049110703),(1713,1148557009375109293),(1714,981902380337037398),(1715,1153027620096835759),(1716,140200551743552),(1717,1148548762098712766),(1718,106115422920873),(1719,117110941851805),(1720,1153027620096835647),(1721,1085487370991116408),(1722,1153060609002537147),(1723,2576175539736011349473519827648544),(1724,2576175539736011340464119670374431),(1725,981897982156251301),(1726,119688342092277903713206338),(1727,8855446076609772716231),(1728,12987070831177568526368),(1729,106390084249006641569603613),(1730,1085473625552068770),(1731,134153036538019),(1732,1130537659036631188),(1733,995412076687171719),(1734,959366236432547868),(1735,1098984424098521116),(1736,72845455265533976401526924),(1737,67797767473017683897881850256382509088),(1738,20106967047813608239381041546313072657),(1739,574474002033391393989526339718),(1740,8560262142083443769477),(1741,73752444949314404689027219),(1742,77380661420845722727334094),(1743,77380661434356521609445582),(1744,106389641527148872540086289),(1745,7969916788280344584325),(1746,2576168111189302646921681728897056),(1747,14093884498194169970782),(1748,9445881521099398168751),(1749,9445881522748665798861),(1750,127005539819679),(1751,12544348968460132958237),(1752,13422567513),(1753,140199679352998),(1754,7674638256168252850309),(1755,104465551450281),(1756,1148538315999994054),(1757,905298849701363728),(1758,34714656067124385479087459189928223306220388712486),(1759,347124904190207610425597335876238062354470),(1760,15532703510497325809752),(1761,119688268305299409180672066),(1762,1076486768202145926),(1763,20771580998661322183954002371116531743),(1764,119861130461395),(1765,106389641527148872808988745),(1766,2454463750953809599534918328320032),(1767,299617157098894243277373513760),(1768,515044718053547161499015979150),(1769,990910679573217428),(1770,77379554490087314904653984),(1771,66800826099900788803485832),(1772,1035950524204638342),(1773,113643491687329514750935113),(1774,13872496543862660702281),(1775,9408924972108614082722),(1776,9445818460806795862192),(1777,127558852092039),(1778,972894631594852500),(1779,12618036868861905264713),(1780,13023932792477925957714),(1781,292183169190877665041144496160),(1782,15237542081323072151634),(1783,2454463750953809599534918059819040),(1784,77380144799411771899830473),(1785,1153060607593250989),(1786,20106967047813608239390048746373120029),(1787,309514329740854972839673200669),(1788,1148557006153728160),(1789,1148557009173881022),(1790,113643491687329515422023753),(1791,314466089676631058707153944607),(1792,314466089898014509989328732192),(1793,108203214796074095909396553),(1794,2292184663456931934276724996833312),(1795,990909030104375444),(1796,1035937876733272169),(1797,20771581045703950444968155034079952928),(1798,9002916439259650269332),(1799,896311993962717318),(1800,846828367532301131100445139029),(1801,2454458795566616722231602266636319),(1802,1071984270166704294),(1803,57126431012802431585845336),(1804,626471412470925673997687627924),(1805,1099008067021627556),(1806,14093884498192559169598),(1807,1153060609606779068),(1808,8117540287063193264261),(1809,117110136520837),(1810,9408884439714182586569),(1811,12618036868861905264725),(1812,103366241099924),(1813,7416248718502241697832),(1814,9445881521099398504670),(1815,1080995317645303982),(1816,1153060609606951132),(1817,9445818464103182475345),(1818,1148557007496159389),(1819,1139516820744937641),(1820,1035932379846656168),(1821,10330573038178879569937),(1822,9445881514501254799550),(1823,9445881516150522241214),(1824,8560239617486827618436),(1825,1139543210366369956),(1826,77380587633871626241056925),(1827,9445872513898734166173),(1828,77380661434357068881797282),(1829,9445881514501254660255),(1830,9445881516149314142367),(1831,1148557009375109277),(1832,1787953244006555652),(1833,9002984002601856114836),(1834,12986944728738600517663),(1835,108207678930658481849253958),(1836,1153027619291398207),(1837,999917878962176135),(1838,9335151512112833773732),(1839,604184865207686419244234604676),(1840,1098977826827477140),(1841,12987016787982040104977),(1842,72846340893922941463986312),(1843,9445872513898734117019),(1844,1130525566757953671),(1845,68010268698602297154412704),(1846,17114341539),(1847,77077323026172059369865375),(1848,77380144848956864553558185),(1849,9003002018649833898131),(1850,77380144857966262831538351),(1851,1085485721992159433),(1852,972894630990479507),(1853,1099005315826131108),(1854,1139534415481462938),(1855,1153061706366836926),(1856,549710667370013849059780083844),(1857,103366643851433),(1858,9445872510601273245907),(1859,1148557009174143198),(1860,1135039063399170237),(1861,999919528296767623),(1862,314470019017617729175188652064),(1863,1153061709319905468),(1864,5192923329947888899567644306800796),(1865,77380661380308926490812592),(1866,9445818463007429746864),(1867,77380144848956864486310063),(1868,12986944727638820446239),(1869,1099008067021463748),(1870,1148557008301646017),(1871,72846340934460285912645768),(1872,1044962118485704840),(1873,13503584177088541343783),(1874,9335065929974743187652),(1875,1148557009039925461),(1876,5192923331761462132455273691259042),(1877,12148048020),(1878,98967322140813),(1879,12148088980),(1880,65289853509024612403519621),(1881,981901280825409620),(1882,1144046262788145329),(1883,77379554481080115246923921),(1884,591805464962424588981524570308),(1885,887308094182588581),(1886,1157564208629153856),(1887,140204712902849),(1888,15503769769),(1889,2576175540340953888138649525747744),(1890,2576175540340953888138649257287712),(1891,1032479775975951629076266516540),(1892,1080990362527146057),(1893,9445881522748464136354),(1894,633901773896676362166604251298),(1895,792726454291046533),(1896,106389051217824415410806801),(1897,9003029034199143522468),(1898,131957436235919),(1899,2535603292888472296341775363342365),(1900,106114818891945),(1901,1139534415213011140),(1902,574474002033391393987513073798),(1903,1044931881915711621),(1904,12752216230),(1905,1062977068562980997),(1906,8560158537849188262024),(1907,1139548160853287132),(1908,1040449175089913990),(1909,1148557009979580604),(1910,1153027620231053373),(1911,106389051208817216625811473),(1912,9445746396616225054880),(1913,77380144799410671918325920),(1914,117661570236615),(1915,140204713033921),(1916,954875284611965093),(1917,77380587593332632860598448),(1918,1540287703248609299),(1919,633898146196781235403344216224),(1920,1153061709118423199),(1921,15436013655),(1922,886400735498763035597200875593),(1923,9408979022453182972082),(1924,9408979018054733668509),(1925,9335065929974877429893),(1926,77380144799411770892746909),(1927,1157564200911634496),(1928,1148544911525953705),(1929,61147003104704681136571173945312116802),(1930,8523409192380991725769),(1931,14093884494345342246999),(1932,115465033918161135239618591),(1933,2576128491667288936085707345477676),(1934,1013429776952729733),(1935,1556643),(1936,1022438075987951764),(1937,12986944728738331992096),(1938,1044931881915711623),(1939,9371954918371362455710),(1940,7896107245602079424593),(1941,15973802153),(1942,8892402627796626940069),(1943,2352999701897524548000900513529876),(1944,14093884489946423287870),(1945,1008926177124515936),(1946,981897982155915292),(1947,262470492037476332790507159556),(1948,132504305901737),(1949,77380587521253594587480221),(1950,1044931881915957381),(1951,1474728),(1952,14227808329),(1953,139653412757623),(1954,8744747577974843482260),(1955,1540295950055694421),(1956,9408965508355497230498),(1957,17614096571487847391846150224063021060),(1958,65289669010057028514783365),(1959,66498890031625530464845957),(1960,1022421581635739802),(1961,12618144951954360123423),(1962,8117414157133615939717),(1963,1062977070576607396),(1964,8892235959972979155080),(1965,20106967047813608239363025499005886481),(1966,2454463750953809599533818548191249),(1967,963883583378350217),(1968,1153061709118423233),(1969,8264880003536931782708),(1970,9335052399378812108852),(1971,1130537662728175812),(1972,1099010816069132484),(1973,812120101642945084477869203524),(1974,14020088509751603454037),(1975,9335119953376042066052),(1976,20771479616327491572077834781940203566),(1977,14020097521899197530172),(1978,1153061708313116795),(1979,38387564200849228427763744),(1980,314473646385412920766404100127),(1981,76471790025018299609038900),(1982,2150158270771006118244577354039340),(1983,106390158035981836896362576),(1984,106390158108042179981795401),(1985,2576168111189339567431426643779657),(1986,991273),(1987,89618654298214),(1988,73752740007131645353918492),(1989,869299194304921649),(1990,5192893616968946841751801333088320),(1991,8191165085937522180148),(1992,1135026966690889852),(1993,13872496543862660726869),(1994,1157565304919687264),(1995,633901771793499811744717209759),(1996,77380661380303426583543872),(1997,105565196853312),(1998,139650057355385),(1999,71637415024765417651994760),(2000,77077322904560024413290656),(2001,3914970570949589667402261145559195),(2002,9408699767386824523935),(2003,810746348211044404),(2004,77380144857960215047700649),(2005,9445602263832808669344),(2006,59243416400319521383055493),(2007,114852565071885135562416181),(2008,864778549428518976),(2010,127006747828393),(2011,77078356138432821441503394),(2012,1139543210030604452),(2014,134152566628500),(2015,8560077473055761301639),(2016,77380144848953015792959657),(2017,9408852893622512984224),(2018,869299743121309858),(2019,4464589504579327680597),(2020,127006345150633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612792,get4 s2612792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae43668eb91f51 0x1cfe4ca8ad487bb 0x245c58a80cb1625 0xb14546833d03be) (w 0x29cc7b1810706d6 0x271a065c9b1130a 0x30324abc1cb1a7a 0x2c540f98ecf0192)) (q (w 0x309468a832d03ca 0xba439f80cb12ae 0x3f1c08885fb046e 0x40445e40cb9752) (w 0x300a0f2ca23020e 0x26b43db89191566 0x2e3c0f980c901f6 0x13bc28381af1a2a))) (q (q (w 0x3e142a187ab0f22 0x17ec4bd81e5133e 0x32445e42e98222 0x1cfe1628bc1020e) (w 0x45c0a180b715e1 0x248442d8863121e 0x66408c87b7124a 0x285c4a681850e06)) (q (w 0xa2c15182a104f6 0x284406480fb1d9e 0x2e3c1ba81f31b5a 0xc4c46e8349068e) (w 0xb140f282e90e7e 0x267c50d897b0f3e 0x141c19f80cb141e 0x2ea42a187ab0f22)))) (q (q (q (w 0x4442fd85dd1f8e 0x3e5c7d540cb846e 0x25e413dc81f036a 0x266c4fa89e91402) (w 0x17ec7e38ba90196 0x32e65382370222 0x3cea088c3110481 0x2c541154237903e)) (q (w 0xba60f08d6d0d96 0x2b5a19fc79f1b0d 0x41c493473f8556 0x26460fc8b62930b) (w 0x3d2a511c3691f89 0x3944194a8d8772 0xe9444f4ad581b6 0x32e17e80ca95e3))) (q (q (w 0x2c4e76088f31e55 0x2b2a065c2f70195 0x20845ad4acb9042 0x19340ea4b5b86d6) (w 0x208415c8bce83ab 0x1bb43cd8f669807 0xe6a606ce310d92 0x103a612c2b9103a)) (q (w 0x36141cf445788ae 0x1f5c1898d14994f 0x346e4fc86d70da2 0x9ec75cc2fd1425) (w 0x29ac4c48d1b150e 0x2b343fc85e70bf6 0x1edc48d8919156e 0x26e42a187ab0f22))))) (q (q (q (q (w 0x3e144ee86d30dae 0x1a3c53b46d78196 0x1b5436981ef03f6 0x1b546578eb88dab) (w 0x1e443db8919169e 0x3e144ee85430f56 0x27e416286d71516 0x1932065c2f70196)) (q (w 0x1b567d58873053e 0x24bc2d4832718f1 0x29ae0808b3e8daf 0x365c34f4a77820e) (w 0x31e6479869c950f 0x259268dc0e112dd 0x3441884d9781c2 0x76475ccb3f0482))) (q (q (w 0x2cec16f8aa70eee 0xbbc0f981f90666 0x28961628a97144a 0x1a0479dc673007d) (w 0x3e164f680b89e97 0x27fa7cbcbf70e79 0x213253cc0cb14f2 0x3ece13a884d849a)) (q (w 0x263a7ddced91875 0x3f1e2fd8fc594ee 0x12342bc845d0b5d 0x5dc0ba85130ffe) (w 0x6444338af7127e 0x233c46a8c4306b6 0x19147a3898f11ae 0x1ebc51884ef14ee)))) (q (q (q (w 0x4e406586311f8e 0x144c2068cac8af3 0x216c57b84a7022e 0x263c46b88cf1bfe) (w 0x29dc02680591e8e 0x69c2f387af09de 0x2cfc2bc8a710ada 0x141c75780eb01e2)) (q (w 0x10360658a790a56 0x15e63dd832118b9 0x254c10886cb148d 0xa2c1be82a1151e) (w 0x36b44d68ecf14fa 0x2f045c7833503e6 0x2b4c4e182c514ee 0x32c2778579152a))) (q (q (w 0x3cda2bcc0cb12de 0x8c08d848d0086 0x5d40bb85130ffe 0x219c57b893f022e) (w 0x235c46788d510b6 0x19147a385a70b2e 0x15e44c785fb06b6 0x10344b78eaf0336)) (q (w 0x28c453c84ef0f5e 0x27041bb40438196 0x3c459f81f905de 0x270c1628a2501d6) (w 0x10360658043152e 0x17745a789331b79 0x312c32288c1168a 0xc4c5c78a950b52)))))) (q (q (q (q (q (w 0x345406589c309de 0x7cc0fd8f0314fa 0x31ac1bf82ef03de 0x14ac28380c901f6) (w 0x3abc065896f058a 0x32c0218a97081a 0x3ec7de404394f2 0x2862206c017001a)) (q (w 0x123602180cb1a66 0x7cc3dd8caf152d 0xb141898c3b0fb2 0x7e475c45799386) (w 0x77c51182ef03e6 0x2cec16f877703b2 0x312c5a289330af2 0xb1469c8a950b52))) (q (q (w 0x15e468a45af9386 0x16a46258b451266 0x141c0648a61152a 0x32c50c896f0b5e) (w 0xb147dd457989de 0x10c24685788b5f 0x166c322404394f2 0x2aac5758bd0891b)) (q (w 0x289676a81848af3 0x235447c893f0db5 0x3d7c11448f991a6 0xe6c5f1874e94f3) (w 0x32c02189fe95a7 0x8444a940438a8a 0xa2c1508a7d151e 0x26b47678dad0d92)))) (q (q (q (w 0x32410680fb021e 0x7cc75782c50a56 0x270c68a8b8f0692 0x89c0648e2a8543) (w 0x3abc10386cb135a 0x2a5a4d6c1f303c2 0x26b452382a11b66 0x2a5468a8b8f03e6)) (q (w 0x3452150c2c51386 0x141c1504aeb8b5e 0x2e3a150c7950196 0x2a545238d15135a) (w 0xa842a089ad9386 0x2fca150c7950196 0xa844ff454183ba 0x3d62021c0cb0086))) (q (q (w 0x1c6434e42a180fe 0x310e2da89a297c7 0x317626484d51345 0x1d4a656c6131345) (w 0x1fa41518d338e3e 0x186c4d14db3971e 0x37fe6dd8a469b7b 0x3ae60aa83d71291)) (q (w 0x19fa56fc70315bd 0x9027acc6ed0d92 0x2fcc1204f5f8df6 0x9dc5c78e83198a) (w 0x3efa7ddc2270456 0xec1d682411c56 0xb843418bf30592 0x81c74182df198a))))) (q (q (q (q (w 0x2fce36581e11386 0x19fa741c1b70731 0x3eea7dfc6831442 0x28827ddc1e11692) (w 0x2886341867f0076 0x179425683e11845 0x3f360c98dea9f97 0xeb27b8c6e31ee1)) (q (w 0x38367de8e0d13a2 0x6d410482590745 0x16d42e280189f7b 0x3f362f48fcc9f9f) (w 0x3f464ad834313d1 0x268a7e9c4bd12a5 0x1c9c4064fd58e36 0x3f660f183d29faf))) (q (q (w 0x2cfa36ac1bb0da9 0x131c6d94fdb83f2 0x3f764ab899e9b67 0x19d47efc6bf1441) (w 0x3f8652383db14fa 0x1a02621c5c51885 0x268a7f1c6ef0782 0x3d627f2c6070c22)) (q (w 0x188c6de4fe78cea 0x3fa62bf85d29b7b 0x3fae7148cc51441 0x140e2da8fcf0a05) (w 0x3fb62d985c31a61 0x10d421c849107fd 0x3fc617880429fdf 0x1a027f9c72107f1)))) (q (q (q (w 0x3fd636581e30792 0x3fd27fbc4cd1345 0x3cee0f183c91e76 0xeba7fcc7851715) (w 0x7ec70a4ffb80b2 0x28540c081629c2b 0x58c1ca822082c7 0x84c643858d03de)) (q (w 0x1afc750416389de 0x78c0b18a7d0303 0x311c4b789c30f32 0x32c53b80430f76) (w 0x129c145873c82c7 0x7bc48586671d9e 0x321c05c85dd0b1a 0x1c0c7c183db0426))) (q (q (w 0xb2c58a490b89de 0x29f40fd82ef1d9e 0x242e06589c31216 0x1c0c1ed80b91291) (w 0x25247748a7c9293 0x17403c89530976 0xdac53b890b02c6 0x2a3c3cc852b020e)) (q (w 0x25bc0dd84011042 0x206454b87bb188e 0x15bc07380cb0086 0x10c283852b0802) (w 0xd7c38481c282c7 0x30dc63487f91a1a 0x16942ca8ab7127e 0x3d1c32288cf11aa))))))) (q (q (q (q (q (q (w 0x1eec07387990bf6 0x29dc03e8f3a8e13 0xe547d181649217 0x7cc32641658556) (w 0x10c250acecf0732 0x195c6218185093a 0x5947d186470cb6 0xcc50a82ab072a)) (q (w 0x1f448580fd0076 0xb44283836b14ee 0x58c52388211386 0x2a5c384898f15c2) (w 0x208440c8a8f166e 0x10c0658a311432 0x16540e141639fe2 0x1b847fa41658b4a))) (q (q (w 0x32c0b18a70872b 0x327a0b1c0cb152a 0x1f6455486578626 0x233c46a8ab7127e) (w 0x37ac55582b9030e 0x1ebc3dd85e71046 0x18c43cc84ef0fee 0x1c2654a859b1432)) (q (w 0x32c1098ec114f9 0xc9c655896e9217 0x285654a89c30626 0x291c50a83950fbd) (w 0x24cc29a83d51216 0x23045a28a771566 0x39c7e68511131e 0x166c318879909de)))) (q (q (q (w 0x2a5c40b80cb152a 0x286402181630e12 0x263a1cac0cb1fe2 0x24cc74c87d9142a) (w 0x144457b8b4511ca 0x205c1ca876101ce 0x1e642778709152e 0x3fc450c86310086)) (q (w 0x58c0658a950b36 0xe561668b3e82c7 0x1eec3148733177d 0x239431c859b09de) (w 0x14444608af7159a 0x5ba384c59b09de 0xf6c54e816f8ed2 0x242e38185e71f06))) (q (q (w 0x190a384c5e70e11 0x227a50ac1a5097a 0x6745de489f895a 0x3b8254ecbb50b3a) (w 0x58a1c8cb150722 0xbc450c41638a8a 0x311e02180cb177b 0x9842d486c9089d)) (q (w 0x300c1048fbd12de 0xae41d189c30f32 0x3a42d48488889f 0x270c3cc8acb12de) (w 0x2a5c227898f0bf6 0x1ca2601c0cb09de 0x3d844038f110c22 0x3f0c1a98bc90596))))) (q (q (q (q (w 0x3a462f8a9706da 0x3eac4b78a330626 0x2a544e182d10daa 0x31a6269866e81d3) (w 0x300a227c1b5089d 0x12242d4896f0376 0x2a5c227898f0bf6 0x39c3cc80cb09de)) (q (w 0x300e03688cc889f 0x6f44b789530b52 0x113c64081870376 0x39c3cc80cb09de) (w 0x18e43808e32889f 0x1eec2f386290faa 0x6c471d8952990f 0x232c42d8cf9030e))) (q (q (w 0x166c27780e70a22 0x10c3cc844f14e2 0x102c31d4c9f8196 0x17a40c987f1119a) (w 0x2acc4728c9f131e 0x166c28888c115ee 0x32c277844f14e2 0x102e02180e70f32)) (q (w 0x182430986ef1345 0x3bfc2c68bbe889f 0x39c2958507089e 0x1eec36b896f0376) (w 0x13bc3cc86e1152e 0x24fc72c8802889f 0x263c2fd8f4711aa 0x1b5c4b781bb089e)))) (q (q (q (w 0x13bc59b8a970f76 0x113e37082b90f32 0x19143dc85dd1ec1 0x6ec4b785a90dae) (w 0x113c38a8f031902 0x3ea459987010dc2 0xae4073879909de 0x17747cc444f8d9a)) (q (w 0x2dc115863b04b2 0x133c3ab480380ba 0xe6c4018116993f 0x25bc4a9832716be) (w 0x33e40c381ad0362 0x216c1c189c306e6 0x321c54b88cb10c6 0x2bdc4728b451266))) (q (q (w 0x39c28888c1159a 0x113c538859b09de 0x1b3415c8799152a 0xf5402e8d5e9007) (w 0x64c3f888cd0c76 0x2394401898f0bd2 0x14444608af71566 0x113c538856d0b36)) (q (w 0x141c2058a470d9a 0x58c3cc84ef0a56 0x39c62380cb152a 0x6d4074440b8086) (w 0x311c0b1804309de 0x3a2227c0cb0816 0x74c75040e989de 0x1d9c78182d90d8a)))))) (q (q (q (q (q (w 0x47c21e85f90c8a 0x51c52388330112 0x1b402f80650292 0x218c0638ab300ba) (w 0x232c46088cd107a 0x254c49785a9064e 0x61c0dd81bd12de 0x13bc227898f01d2)) (q (w 0x2a5451881630f32 0x10c0738c470196 0x6c44b540e98816 0x28544c78953056e) (w 0x144457b88e51d32 0x2a3c0748a710b36 0x13bc62380e70816 0x2a540b180430f32))) (q (q (w 0x1d5a074c5450196 0x7cc71741638de2 0x1ddc6578f6119a2 0x734111440b8efa) (w 0xf8479b444f8396 0x8420945f987c6 0x200e37c89a28ecf 0x902497c0ab0185)) (q (w 0x179c538496b8152 0x1f4c50c8af3103e 0x32c07482f1188f 0x207c5de4c878086) (w 0x10c06580e914e2 0x33e615b8c049957 0x6940c98953131e 0x12dc44f4d5f830e)))) (q (q (q (w 0x357c08b86410046 0x216c57b88e30a26 0x163c46b88cf1566 0x12245478f470b32) (w 0x2bcc40e83430f5e 0x1f4c3cc82f11432 0x2a744b780e71462 0x321c655889f89de)) (q (w 0x321e06580e90086 0x32ae2d985c31345 0x3d626afc4951345 0x38be3cd8ee70efe) (w 0x1fac30886071005 0x4f60a0813c9007 0x179c4c78d2b152d 0x1faa0a0c5dd0bd2))) (q (q (w 0x1e6c37c83c11ece 0x38ee75f8a969c67 0xeea72cc5dd0bf6 0x144c02f806500da) (w 0x216c0638af7022e 0x3d1c2d388d7119e 0x1e6427787af0912 0x200c75f40c781ce)) (q (w 0x1e6c0638a970f8a 0x8dc4b78a310086 0x28bc0c38a3512a6 0x9ec4c78e59190e) (w 0x3a47f88a191386 0x122471d42378196 0x396411b858d0c92 0x1e6413d8a2f131e))))) (q (q (q (q (w 0x39c64389c301d2 0x32c7f88a190086 0xe6a11bc0cb14e2 0x169e15c86f51446) (w 0x7222bcc7af0af1 0x14da0e4ca2f0f8a 0x15e42c68a8f0b4e 0x72459b8a970c8a)) (q (w 0x14ac1a181b712a6 0x5044e18a2f030e 0x72465988c48af3 0x12243228a971e06) (w 0x5042bc896f0b3a 0x14ac07389c30f32 0x3fc450c82370283 0x3a402180cb190e))) (q (q (w 0x8de03f822a81d3 0xf6c5bd816f0a5d 0x19020b7c7af0e06 0x26fa2bcc73717ee) (w 0xe72401c1cb1eb2 0x1cfe0da83a30e7e 0x37b25fbcb451769 0x26641b34c878f5e)) (q (w 0x2b7277fc8091dd3 0x127c6134f3b8686 0x1fba7b3c7c5100e 0x23542c6893f150a) (w 0x2a163d78aab0912 0x28b41d0833118fd 0x2a32555c36b0362 0x20e471c4a8d874a)))) (q (q (q (w 0x1ec4782483985de 0x3e8e38b86a09e0b 0x268a7d5c25903d9 0x2b742398fbd8afe) (w 0x3d9c39188c5161e 0x26641b38c271bf6 0x11b27e1c79b1386 0xf475d83d30682)) (q (w 0x1bb435d867d0cfe 0x25ba75dc6750f36 0x9dc3504ffd8b3a 0x400625686389fff) (w 0x1e6c33e8f6f0d05 0x3f0e7e18a969edf 0x1a0a801ca2f13c5 0xf4a802c3c903d6))) (q (q (w 0x40260f5900788da 0x19d4376867f0cfa 0x100435286b7151e 0x38a40f08a20a017) (w 0x1a9435b89e30cea 0xa7c1cd4e298802 0x403e16682eea01b 0x130c3ab50119446)) (q (w 0x1f1c6c283c11af6 0x2d4a6bdc67f0cfa 0x36125a9c8c50e32 0x1e6c72e50139aea) (w 0x1a940e581d11cbb 0x2d2458a8228a02b 0x35d43bf8d7a9693 0x35ee376879b1976)))))))) (q (q (q (q (q (q (q (w 0x405e3528ebb202a 0x40664f386b51525 0x406e4cb86b51f0d 0x6400783ad1edd) (w 0x309c7b3857f002a 0x2c3c239901b1dd2 0x1e6c33a901915ba 0x2d4a7b7c6a5202e)) (q (w 0xcc435290151b0a 0x23143918dfa96a7 0x406480d90159dd2 0x1a725a9cf6f16a6) (w 0x36145974f6f8e46 0x1bb465d8331118a 0x26d435286b514f6 0x1ad44e64b2f8f8a))) (q (q (w 0x35c69c501793fa 0x1e8c0f08fe6a033 0x406e14f8b129fcf 0x150458a8be10445) (w 0x407633a8d6d03c2 0x2cbe53f8b2f13b5 0x19fc33e833d2011 0x1e6c33a86ed1d76)) (q (w 0x38263528e0913c2 0x1bb40f190070cf9 0x3aee3cd86751eb2 0x276e4ed86b514f5) (w 0x401e1e481e31cf5 0x1ca2804c8e50c71 0x2b3436d501f84fa 0x35ec4f046db969e)))) (q (q (q (w 0x25fa810c9d3132e 0x7cc5a4497f9af6 0x5240448ccea047 0x408e81188c4999f) (w 0x1a7a812c27d03ad 0x31c4a94c7998f2 0x6ec0de85fb12de 0x28bc538818715c2)) (q (w 0x270c51880c78282 0xbcc4f18fc3204f 0x15c4384fc394fa 0x34f40f38a2305de) (w 0x27fc59289c3058a 0x288c1774fc39f86 0xb140fd8e372053 0x40b619e8c8ea057))) (q (q (w 0x4044715502f9f86 0x2f8458a8b491e7a 0xcc481789e30d8a 0x291c4e18fc30682) (w 0x1af421b4fc394fa 0x2cfc02e84a707e6 0x238c5a181170c82 0x235c559896f10b6)) (q (w 0x3f340c985330b3a 0x34f401c8a77131e 0x13bc64790191a72 0x29c46238a7d148e) (w 0x14ac283881f0ada 0x1f4c7e18af30f5e 0x207c44f8a70886f 0x27fa5a1c9e31506))))) (q (q (q (q (w 0x278c3628b43203a 0x3f0c21b8c471386 0x2c3a21bca4714fa 0x1b1c6bd4b438df2) (w 0x79c51188389af7 0x1a244e182c51a7a 0x288a7e1cc8f040e 0x2fcc4ff4e379c6e)) (q (w 0x3f0c4f19027164a 0x2c940e48a96964b 0x270c2958fc313c6 0x45c0c9898e964b) (w 0x389c47c820b14ee 0x1aac64388510f62 0x1e7c1628bc109de 0x1f4c5798c8f2032))) (q (q (w 0x29c440e8a8f188e 0x227c4ff4fc3903e 0x3f0c4f1879b17e6 0x2c9440f8c4714e2) (w 0x2c9621b8a471506 0x2b147134bf3a05a 0x2b841148e5900ba 0x50451781f3030e)) (q (w 0x278c0748b150d4a 0xcc421b8a8317e6 0xd0c5e989c3118a 0x506592833d13fe) (w 0x207c6238a9d14e1 0xcf44b789ff0282 0x5062778b250686 0x10de5378d7b147d)))) (q (q (q (w 0x2a764f78d7b13f9 0x2cba592cad7194d 0xbdc54e4b2f96a6 0x32c3529020953b) (w 0x2fce026808296a7 0x6400780151171 0xae471b839a994f 0x34544f04b5396a6)) (q (w 0x2a7617f8a9d16a6 0x26fc227c2b9089d 0x32c3528a9d132e 0xda48064a9d85fe) (w 0x2d4e07389f71626 0x1e6c79587011509 0x2d4c3c882f713ee 0x1a9c39787f7010a))) (q (q (w 0x288c4a74a858196 0x34e41629005133a 0x1a944e989db0cea 0x276e68a894f8f3e) (w 0x32c353872f150a 0x265c58989b4950b 0x1cbc3538a850472 0xbfc06587f7153a)) (q (w 0x29266bd8a488473 0x3a3c4e54a859d1e 0x7245494a85950a 0x14ac54289e1137e) (w 0x2cbc0e48f9c950b 0x2a14353852b0a0e 0x407453f4a9d8196 0x253c0e48b2f8d4a)))))) (q (q (q (q (q (w 0x1a9c397852b153a 0x1412542c0cb150a 0x1e6c3f7878b0b02 0x73c0e889cb0f8a) (w 0x141c11c8a85002e 0x1cb211cc2ff0a56 0x131c26c874f1d76 0x2b5c1b78b5d0dea)) (q (w 0x25fc15c81b5073e 0x1a942839021086e 0x17ec3fb82ff0196 0x26321b7c2390bce) (w 0xdbc4f08a6f0e7e 0x8e42f385fb05fe 0x25e40da89f486df 0xbfc0428a2f05ee))) (q (q (w 0x276c11c85e70bf6 0x32c1b7872f0d4e 0xdac78f436f85fe 0x25fe17b899a886f) (w 0x279a19fc36f067e 0x177417f87d313ca 0xdbe0a0833f0472 0x72453f901b0735)) (q (w 0x2924549498d9616 0x2c4c53f49db8392 0x1a9c4c681c906d2 0x32c29589db0e5e) (w 0x25fc1b78141067e 0x1f1477f436f8282 0x3564524498d93ce 0x2a4c3538b2e93b7)))) (q (q (q (w 0x14ac4c689db0392 0x1e7c6c385dd0196 0xbfc11c833f06de 0x167457c42398282) (w 0x1347d382ee867f 0x288c0f98f3d0452 0x2c5406586a505ee 0xcc41a088c5010a)) (q (w 0xcf417f897f067a 0x272a11cc1410472 0x403c1d7436f995e 0x3b040fd836907e6) (w 0x1e6c4fb90071626 0xbdc4f789fd0d4e 0x5044bf8ba90196 0x263611c8813103a))) (q (q (w 0x265c4f086a7129d 0x32c4c682ff1a2a 0xcf411c881d0282 0x31c4f14141931a) (w 0x28c44e189ff191e 0x1d3c38c88c4818f 0x27dc56882b91d76 0x1a943e9899b13fa)) (q (w 0x8e63568e0905ee 0x31c06586b90d66 0x31e0a084010a0e 0x29c4647889f13c5) (w 0x207c54189ff188e 0x1c9453c489f818e 0x2c4c79581fb204a 0x1a944f086751602))))) (q (q (q (q (w 0x32c35c86b31d92 0x14ac063881d113e 0x31e3fb81410802 0x1e7c358900b14f9) (w 0xbbc1018870913f 0x404c547890b14fa 0x288c1cd89b714e2 0xcf43cf87af03ce)) (q (w 0x34f416282071386 0x5042778507113e 0x3faa44fc0c7067a 0x3a4352890b83c2) (w 0x1004283889f13c6 0x31c19e879f0282 0x2b1428a489f9506 0x2f0453b898f0326))) (q (q (w 0x1ebc03782c52032 0x29f228ac33d0f3e 0x278c0748e290d52 0x311c5478a710a2a) (w 0x2a0c44f881d103e 0xcf43cf81410a0e 0x242c7044515818e 0xcf43cf84010a0e)) (q (w 0x32c35286b30d72 0x207448589e0913f 0x1ae435986a5113e 0x1e7c19e85150196) (w 0x5042008507018e 0x29f43548a8e818f 0x7241b69015019e 0x14ac64789e301d2)))) (q (q (q (w 0x21c2074c9c31506 0x270c69c8df91b16 0x3a4574833d0f3e 0x1f4c2838af3152e) (w 0x8e2074c0c70282 0x1ae43e980c71a86 0x32c0a084010d66 0x242a11cc50701d2)) (q (w 0x382411c879f067a 0x1ae435986a51a86 0x100406380e90196 0x31e3e985070282) (w 0x2862074c3eb1f45 0x3dba0a0c0c71f36 0x2e8211cc24117c2 0x130c3a645158782))) (q (q (w 0x1f1c1208cff0e32 0x1bb44cf8cbb1aea 0x1d3c20c8ffe913f 0x227c5c787190e9a) (w 0x19d44ce867d0782 0x1ae43578a091422 0x1bb43cf86a5133e 0x34b421289fa8833)) (q (w 0xa8c504874f0eae 0x28445c783350d5a 0x19fc3bf86751976 0x10644e781e11f72) (w 0x32c352899f0dda 0x5043cf80c71432 0x2f84392869c8833 0x1f1c3e48cff0482))))))) (q (q (q (q (q (q (w 0x40941114425933e 0x78468a8b8f03ee 0x1ad435389cf1422 0x267c0a08419142e) (w 0x31c50c80cb0d4a 0x10660638ce283ef 0x237406b8c01067d 0x7845ee8eaf0692)) (q (w 0x1e7c50c879109de 0x31c20c89cf0282 0x1cbc6a18ebd0bce 0x345219fc7d303ee) (w 0x78433a867f0fca 0xcfc50b86a71422 0x5043cf8419139e 0x286406586a503ee))) (q (q (w 0x1bd412040c7818e 0x1f246b085370283 0x291a0fbc7ef0efe 0x1c7c3a6433f8d82) (w 0x1c6c7de88088833 0x1bd43798ecb06ee 0x1f144e18b0f0fde 0xde47d246b5901e)) (q (w 0x1f246b0824086f3 0x1aec70d489f8efe 0x253e26280bc9217 0x3d7a4c6c729182d) (w 0x1b8439d49978f92 0x1be42e787ea8e77 0x279617c80c693b7 0xcdc3f789970a6d)))) (q (q (q (w 0x26367b3898c932f 0x36d24fdc7b118c1 0x1c144644a499e3a 0x134404984789193) (w 0x29e637c83c10b9e 0x35606a85890a09 0x162616588350622 0x26a2542c5691e29)) (q (w 0x15947854a93858a 0x2b163638fe2953b 0x3c5a074c6c101d1 0x206c77d4b2f8f5e) (w 0x2d763d38da696a7 0x321241fc78f107d 0x1e6c7ac4ba18376 0x200e0e88802982f))) (q (q (w 0x276a623c7a32009 0xea45c349db8f36 0xe261c48880970f 0x17ca440c54b1d31) (w 0x1a9c66c45f389ea 0xe961d283ba98c3 0x2afa1ddc78f1bf9 0x1f4c7bd4abf8f5a)) (q (w 0x2e6e1d38b9a990b 0x1b6261bc797186d 0x6ec56546d98f5a 0x320640b8c809597) (w 0x368266cc7971f5d 0x1e6c4cb4ce38bde 0x34b63ca8ec6932f 0xf9a20dc7a50835))))) (q (q (q (q (w 0x34e40f243e7874e 0x1b5e3cb86d683cb 0x3dc26a1c7a31c19 0xe9c2fc4d598da2) (w 0x169e40e85a68bf3 0x1b6a47cc7ad11f1 0x1b4c46446db8f5a 0x32763d58c9c9193)) (q (w 0x2f7a6bac4f51e5d 0x1aa47c14bdf86e6 0x8462a782109b17 0x5ba0eac1ad03a9) (w 0x12ac75c416f8d52 0x72640981c88957 0x3f326d9c81b1b65 0x1dfc2124dfd8a96))) (q (q (w 0x1e7c2e68e18884b 0x38261a480f505be 0x2e6a401c79b1005 0x14fc6ba4045808a) (w 0x2f7e40b8bde9737 0x5026bac4ef15f1 0x5063f785370f92 0x1c7c3aa4337866e)) (q (w 0xbc40634e0d8986 0x32b270cc9ff0a8a 0x126c77a4cad8c12 0xffa70dcf2b1d82) (w 0x10044d64e2980b2 0xd247fe8b989d1f 0x7847578d151fc2 0x2a5c3cf84ef0a0e)))) (q (q (q (w 0x3a3c70c80c7034e 0x1f4c53889e513c6 0x27964db83499c32 0x34547178db31955) (w 0x38644f289c303c2 0x26b44db49e58692 0xd2470c87d30802 0x7847ef8eae9733)) (q (w 0x5bc53e8675136e 0x291c54b84ef0a0e 0x2e3c6d68a7c9957 0x26dc7f88d150d52) (w 0x2a0c65585fb131e 0x2a5c3cf80c71386 0x2a3c1a48e19058a 0xd265cc8a4713ca))) (q (q (w 0x3ed47dd8915112d 0x3b2a44bc67503c2 0x1e7c4e186b51f6e 0x26b235acd63101e) (w 0xbe44f149158fa6 0x2a3a4f2c0c7135b 0x245470c4b998d6a 0x225c53e491593ca)) (q (w 0x2e6420086a50d52 0xd244f28ff1122a 0x2a0c28380c71c32 0xe047eb43498a8a) (w 0x15fc40543818c46 0x3aa43a785d304f2 0x393c71886ed0d8e 0x1f1465d8b8f0e3a)))))) (q (q (q (q (q (w 0x2ac4a74897901e 0x27643578a68922b 0x279c3578a7e929f 0x2e3c38e874c93cb) (w 0x203c44b8cbb09b2 0x8e23a6c6ed0f8a 0x37b244bc37d1786 0xbf40634b998bce)) (q (w 0x14ba1a4c3490a86 0x33cc1204cab8d16 0xeca65dc79f171e 0x33ce00a8019001e) (w 0x1de63bf87790fdd 0xbbc3c382cb0471 0x2c4a6b1c1fb06ee 0x1a9c4fb4db3850a))) (q (q (w 0x71c1774ded93fa 0x1f943f48cbb03e6 0x1e6c341868103a2 0x34541a382c503c2) (w 0x29143538a40838f 0x29063e387ea8fcb 0x199a65dc4fb1345 0x3e5c3204e198992)) (q (w 0x3b427e8b389c5f 0x3a3e1b68f669c9f 0x1d5274cd01515b9 0xe42904ea98e32) (w 0x3aee1e88bff1d73 0x7dc46283931d51 0x16fc26c8ef30d82 0x32b433441f7903e)))) (q (q (q (w 0x207c570898f1776 0x254a5ddca1914e2 0x2eec337818f09b6 0x29c440f85bf0ad6) (w 0x9025ddc1871432 0x15ac75b4ea98402 0x23407981689d6f 0x5fc78e80bc9d7b)) (q (w 0x1af45b9417f824e 0xf2c3424ec78cea 0x288a765c79d0df2 0x17244d14ef38df6) (w 0x9e41204efb8b6e 0x2b3438082dc84f3 0xf5447186a11566 0x3c2e2f38c230c82))) (q (q (w 0x3c5650c82f113fd 0x3b7278bc4cd0871 0x3c7633a8edd83f6 0x14940188d4f0441) (w 0x3cf476786c50ae2 0x29dc3c482cb162a 0x41c1b582ef0202 0x1d5a797c9c303f6)) (q (w 0x3b922d3c2b90b4e 0x12f452389531b76 0x129c2d38a8f096e 0x14ac0e48a971e16) (w 0x169e4e181fb040e 0x2d2403f80731e39 0x169c1a183310382 0x29c44e181fb145e))))) (q (q (q (q (w 0xd2458e8a551e5e 0x12f46ff45a78a56 0x2a3c7858229096e 0x169c40e8af30722) (w 0x7ec1c182070fa6 0x64c35f8a711386 0x29c42a58f2f131e 0xd2458e8a550a56)) (q (w 0x7de0fb8e1a8b4f 0x1a745808cd511e5 0x7ec3f787790f06 0x3cf402683948ef3) (w 0xe2c1c98b4905de 0x7ec0fb87790662 0x207c51785bf1d32 0x29542d386bf1386))) (q (q (w 0x3c541a48b1d0a56 0xbf47cd41f79e7e 0x19d40f18bfe872b 0x1de61ca81f68b4f) (w 0x1fe438089130d41 0x2acc2f38b990ed6 0xebc5804913959a 0x36cc7954b998766)) (q (w 0x2340d7817e9b67 0x13d43e0857c82ff 0xc8c43e457d8be2 0x10dc6264315862a) (w 0xbbc02c8fa68647 0x3b042a085a71446 0xbdc4f881fb0cea 0x14ac3bc83230d7e)))) (q (q (q (w 0x7de0fb8f3f0692 0x1c041ab8cbf0d45 0x14c416e8aaf07aa 0x10de5598acd0a66) (w 0x1e0427e8e4501f1 0x15ac2df8b190a42 0x249a3bcc3c5103e 0x2abe703887d81da)) (q (w 0x2cfa60fc0ed183d 0x21240514c4d81da 0x212603f892e8147 0xeb208ac5510229) (w 0xf2c22880150032 0xbdc5de492f87a2 0x1ebc0fd8912977b 0x37fe0c98978997f))) (q (q (w 0x3072722c2f714e1 0x17246984ee58e02 0x13d42994f0b8b6e 0x36cc1774f158be2) (w 0x3d6605280bc9e5f 0x14dc3e486f51649 0x1e6c4854b258fde 0x1b1c74d8b689217)) (q (w 0x3a6e3ce86ed078a 0x1e742db84fb0a3d 0x3dbe7748f669ebf 0x3dc6517817d1d7d) (w 0x2c927bdc2d11e7d 0x2c963ce85cd035a 0xb827c1c78905dd 0x1b45234f9783b2))))))))) (q (q (q (q (q (q (q (q (w 0xd9c0674f9d92a6 0x3e429340cf8682 0x6400780150762 0x1e7437c892f08a2) (w 0x30343e3892e9f47 0x1f1c7184fa59c62 0x3ebe3c0851e9f4f 0xcc44628d851a65)) (q (w 0x50646281409a67 0x902726c3731c99 0x1f242a0837d1d2e 0x3a5e36486ed0efe) (w 0xb8271ec3711c79 0x3ede0e581cf067a 0x200c7188e971f49 0x1c9c71e4e978b7e))) (q (q (w 0x38f617b8f648e4f 0x3afa3f2cec90fc9 0x38d45748fa30c0e 0xb82753c5bf1d4e) (w 0xcf459881e10f06 0x1c9c4bf88c49d93 0x16fc3ce8b1115d2 0x25fe26086648e4f)) (q (w 0x1ca44054b118ad6 0x3f0e06480f89f7b 0x2c4658c8b111975 0x3a9265dc1f31189) (w 0x1e744978fa31d0a 0x11441d84e858b7e 0x1e044ed80151f9b 0x3a147528e4f05ea)))) (q (q (q (w 0x2c924edc5bf125e 0x97c6e84b258686 0xcf447b4e4f8182 0x38c458d877f0682) (w 0x2b46e848f78dda 0xd0419888c518fe 0xe9c1d4852e9d0b 0xea646e8fd0874f)) (q (w 0x321e14e876b190d 0x5be6c5876b02dd 0x37a26c5c8eb17a1 0x12dc6e786410ebe) (w 0xbba752c5490f56 0x3ebc3f74fd18406 0x361c4cd4faf8f3a 0x1fe413a87109b0f))) (q (q (w 0x3f5e3c286848e23 0x190431e85931951 0x39c640e8e709fbf 0x17243b187931a61) (w 0x12547d2858d0b6e 0xae4738874f094e 0x3e9637686c9103a 0x105420780230779)) (q (w 0x3f8e75f897a9fc3 0x236e7f0889d11b5 0x10ca7f0c0f91c0d 0xf547f5c6cb078a) (w 0x3eee3658fba9fe3 0xb141a38ae7171d 0x30627fecd1515cf 0x1edc3ad875f11a2))))) (q (q (q (q (w 0x306603f8fba91a3 0x1a32797c1fb1e5d 0x27ba296c76f0a5a 0x3a9463582cd1fc2) (w 0x27f45908cd509f6 0x37ec7b8898d0c4e 0x38d41b68e8f1c92 0x27a47b2899b1026)) (q (w 0x18c429587f705ee 0x3e92313c1f71752 0x37ee5d485490f56 0x2dea643cacd190d) (w 0x1d6c3af807f1fe2 0x2f443db84a71296 0x321c47189190c82 0x37ec4fe8f7713de))) (q (q (w 0x189c17b8a0313d2 0x189e5d485490f56 0x189c5bdc2f713ed 0x1fc7f5462783ee) (w 0x189e17e862697a3 0x189c2f385dd1c79 0x14b475186908c4f 0x189e17e86268a5b)) (q (w 0x37ee3e98fdd1ff9 0x72271ec99f1ff9 0x2ea42958e6d067a 0xbf471e4e498c4e) (w 0x38f63138ba91c92 0x309619e8e371849 0xdf40f981e11a6d 0x1f4c7ee8335171e)))) (q (q (q (w 0xdf65d486271a2a 0x2ea41be8995142d 0x2654313437d8c4e 0x30644a64d379752) (w 0x12dc25e8d371412 0x2ea41be85490c82 0x265450e4c198c4e 0xdf460c88e3190e)) (q (w 0x38f43138ba90a92 0x3bc7d8437d85fa 0x3f8c6768a9303ca 0x41c07788e09833) (w 0x30644c18a9303ca 0x1b2c5b941e58bba 0x17a417e81e49833 0x189c1be81e58bce))) (q (q (w 0x29ea1bec52b1752 0x1f4c7ee8a11184a 0x10dc48c88d094f7 0x40ac1778a1d06ae) (w 0x1eac6fd8a7b03f6 0xb145d4837d0a92 0x234631387d31fba 0x30cc0ec8d6905dd)) (q (w 0x2b9c0e48bdd1422 0x1f4c7ee82c5040e 0xdf44ca8a108393 0x7247978ba90c4e) (w 0x1e7429588d10e5e 0x189c1628ba906fa 0x2ea429581e505fa 0x2b5c1cc41c98c4e)))))) (q (q (q (q (q (w 0xdf6643891883cb 0x252a313c2f70751 0x189c17b897919f2 0x69c0c38ba9072a) (w 0x7240d28193033a 0x25540838d8c8c4f 0x189c46e8e091676 0x7240d3819d0326)) (q (w 0xbdc6f641c98f3a 0x28443568a088c4f 0x541d9867c91a3 0x125400c892f001e) (w 0x39c43a78ac3167a 0x1bb43ce82b9103a 0x1a942b888d111bb 0xbbc65d8d7a94f7))) (q (q (w 0x1cbc401881d1446 0x13d46558b2e9007 0x1e1c4018f9a95cf 0xf1479c81c70cfa) (w 0x1e7429586ed14f6 0x7243528ba90c62 0x200c7f381f69007 0x1ab44f748039752)) (q (w 0xbf44014a7b93ee 0x30960f982229007 0x321e50b86a71421 0x1f941e281c70c4d) (w 0x200c0e486a51752 0x2d241b18ee0838f 0x3b1c0f081f68393 0x3cac760849b1dea)))) (q (q (q (w 0x71e2958ba9038e 0x10ba313c4fb17f5 0x36da028c43900a2 0x200e3c488c50716) (w 0x3a5fdcfb71335 0x14c2655c4c3099e 0x13dc2994cbb87c6 0xf6c77e886e99db)) (q (w 0x33e61f180b890df 0x3a9a69bc72f1d2d 0x1c0c05c47278e4e 0x1eac1be87b69b6f) (w 0x37ee40d8d3686fb 0x38de38183db0171 0x306271ec81f1d91 0x3d8a724cb190f0a))) (q (q (w 0x1f4c17b89f503c2 0x3922738c2fd038e 0x280a74bc77903c6 0x16fc3ce87271c7a) (w 0x27a47fe8a1c8e4f 0x71c7878727133e 0x1c9e5d482f71ce2 0x27f40b7827b1259)) (q (w 0x25ea496cbfb1c7a 0x2a4c2fd80ef1f62 0x285c4f4816f1d5e 0x16fc2a8879d125a) (w 0x24b617b8e711bf6 0x27a450481e11c91 0x38f474b89ee9527 0xbdc393892d1526))))) (q (q (q (q (w 0x2ea473885bf0f3a 0x38f45bd472785fa 0x1c9c53485bf0f3a 0x28420e3cba9038e) (w 0x71e39381c705fa 0x304a393c3631829 0x3edc4cf492d856e 0x2dee0fd8c669527)) (q (w 0x1a125fdce711751 0x71a609c1eb07a2 0x9f41124dfb83ee 0x2f841208cbd157a) (w 0xb1e16482c7117a 0xb1c730851b0f15 0x15042d38a93084a 0x3b2c2df8e3d1f6a))) (q (q (w 0x1afc3ce867503c2 0x71c5fd8ba91bf6 0x207450c41c785fa 0x2acc5a7886e858f) (w 0x18342b4853a884b 0x1a6c5e182408a37 0x1dfc3e587cd1ac2 0x205c38a8ddf100e)) (q (w 0x1e0428d486f86da 0x19341cd451b98f6 0xfbc362869e9527 0x2f0e3c787b6957b) (w 0xbf44ee85af1425 0xb143d18bc105fe 0x22cc4dc82f713f2 0x2a0c52f8105021a)))) (q (q (q (w 0x13e42b2853a9167 0x277638b8c0e9373 0xe6a52fc77b0a75 0x24bc28f4bfb842a) (w 0x168c1938b929bf7 0xae45494e3d833a 0x184c70c4a9383e6 0x118e231808a9c33)) (q (w 0x344185814d0261 0x387e70f814d82f2 0x110c2248ac309c9 0x39f2724c5b31632) (w 0x16cc33487c71c3e 0x392627d8e489cc3 0x3b9c2724e7194aa 0xd247308a649d2f))) (q (q (w 0x6cc3328e711d47 0x3a5a0d9c5b30cd2 0x1f1c2d984430892 0x3a9617e8a0a9d2f) (w 0x2832753c349038e 0x5e43344ee785fa 0x39f477341798b66 0x6d40d98ea702f2)) (q (w 0x27ca0bcc5b30cd2 0x283459881b385ee 0x3a9e1a485b30f8e 0x3a9c73e8e1f0cd1) (w 0x387e2d987c705fa 0x3a8a753ce5b07f5 0x71c5064e1f9c3e 0x6f417e8ea39416))))))) (q (q (q (q (q (q (w 0x16cc33486651d2e 0x52a730ce1f1cc2 0x13ec432858b0616 0x1fbc52a85b30f8e) (w 0x19a43e38e61163a 0x52e70f81790b66 0x2cc4730c2f713e1 0x2cd41ca4e97837e)) (q (w 0x1f1c7388e970376 0x136c72481790cd2 0x387c2d986650296 0x5e671887e48297) (w 0x2cd60e781d10f15 0x251270fcf3d136d 0x4c24a2c1a30322 0xd0429b4e499cce))) (q (q (w 0x41472445378dea 0x207c2d98e7d0f8e 0x207c3e3810b1c8e 0x1e742b74e478b66) (w 0x161c0a5814d0fde 0x391c2d987c7103e 0x1dec40187ee8b0f 0x27c41a489f29c93)) (q (w 0x39c617b8a649ccf 0x39c41a482f714a9 0x194c73ec79d1cce 0x39242c58e471662) (w 0x16cc3e3881f136e 0x19e411045878b0e 0x1fac5f986538452 0x23140f98c6b18e2)))) (q (q (q (w 0x16cc2c3838b0726 0x6d4723881f0f8e 0x43a2c3c9b7037a 0xbbc166865300ee) (w 0xe2c1c988c503e6 0x161c73e87ef0fd6 0x16cc59889b70646 0x6d4723881f0f8e)) (q (w 0x161e3038f608647 0x26bc33cca2f136d 0x31ae1918e47103e 0x16cc40f8b311919) (w 0x270c8014b318f8e 0x2cc61918b31103e 0x2cc40e389ab0cf1 0x207c1918c6b0692))) (q (q (w 0x27c40e389fe8647 0x19e640f86789663 0x31ae4d581c71385 0x2a3c0fb816f14f9) (w 0x71c40f8d371d92 0x32364db879d0b7e 0x15ac75f8a47152e 0x2b8472c853d0c9e)) (q (w 0x34de0e386310706 0xcf457a867b1f5d 0x19ee2df881f1a7a 0x1de426084991e9d) (w 0x1e742df881f1622 0x32345234779887e 0x3a3c54b8779022a 0xc8c40f867b13b6))))) (q (q (q (q (w 0x2c541cd467b838e 0x396469b867a8ef3 0xe0c31881c715c2 0x2cc233ccc6b0cf2) (w 0x19e452a899505ee 0xfa429d4679936e 0x2a7407c88648cf7 0x1142432c4f90aca)) (q (w 0xd0c0dd846d1de2 0x159476d88650b7e 0x207c00b89af1356 0x2196305897e88db) (w 0x25fe5328a9d18b1 0x182c4dc81051d01 0x13e42b28a9d13b6 0x276c4ca81b293b7))) (q (q (w 0x207c4ca897f08da 0x6ce4db86790646 0x2982236ce6114a9 0x1b54236897f820a) (w 0x26dc0d98a4b1356 0x291a0d9c81f0cf2 0x1de2236c55b1e82 0x2c52175c2cb05d6)) (q (w 0x1fb4779839b0622 0xc8c13d86d50266 0x992099c81f05d6 0x14ec1d781db0056) (w 0x1e0432486590fc2 0x268c17b8d3084f7 0xbb413d8df285d7 0x1f2458a839b1446)))) (q (q (q (w 0x43440f8a2f0266 0xa22099c1050f36 0xebc007849d0936 0x170c32486590a76) (w 0x1244234800e84f7 0x11b2144c53b0cca 0xbdc4a5446d8a0e 0x1b417b89ee893b)) (q (w 0x3a24ecf9d093a 0xa26144860b0df2 0xa24223844105d5 0x5e459f428984f6) (w 0x5e63528b011e7a 0xbae79e80830451 0x377232cc0830ca5 0xbdc50189ef0f4e))) (q (q (w 0x142406e8a8c8cf3 0x2ff466783df0b2e 0x3c25d8cc908f6 0x29f436486f9151e) (w 0x25bc4a98a471d82 0x19e451889ff15c2 0x22b449182eb0cb2 0x214442b885910be)) (q (w 0x5e424e811710a6 0xa2429e85690a72 0x1e0c3c3827b16b2 0x200c13381f305de) (w 0xc4c1c58393118a 0x2f4c082810d0266 0x28bc51a818712fe 0x207c1c186310daa)))))) (q (q (q (q (q (w 0xd2445985070646 0x270a099ce9d0366 0x4cc7ee899b05ee 0x27ca099c3830fa6) (w 0x6cc1a48e71132a 0xd0c74241338266 0x182c2b4867a82f3 0x4146cc83b084f7)) (q (w 0x13041f4827b021a 0x73475442898ad2 0x3752191c6750d46 0x26da24ec5690c16) (w 0x541fd45098266 0x18140a545978922 0x1e443c989f08297 0x19e636589b68cb3))) (q (q (w 0x19ee3ed875b0fbd 0x1a02313c5b90c4d 0x3daa3bcc3c50d96 0xfd434d47db8d52) (w 0x4141d647e18e42 0x158451c47ed821a 0x21660de80c29007 0x4b63e483310259)) (q (w 0x217e6ab805b1a05 0x25fe49785bd0a3d 0x26560f58ccb17fd 0xa36146828f097d) (w 0xa3e1d783b10a75 0x283249bc9370ff5 0x240437549db8196 0x179c0b746eb90fe)))) (q (q (q (w 0x24061658d8490ff 0x28be3df87bd1ab1 0x43a43fc54710fd 0x17c44fd4a358192) (w 0x6d45ad49fb89ea 0x29860188b8c9473 0x2a760e681d10d3d 0x2bd630e86171a61)) (q (w 0x71e4f981c71ccd 0xf6c25b85471845 0x242e376890a9623 0x7440e68013150d) (w 0x115e22e8456950f 0x3d5a2ffcae50bfd 0x301a572c1d10396 0x1a12598c7910aa6))) (q (q (w 0x1f147754b5b8df2 0x31ae2e28e6a980f 0x7440e586c716e5 0x12ec45788fa991b) (w 0x340e24883fa9993 0x144269bc7a31b0d 0x1e7c6c3491d923a 0xd526ccc99b067a)) (q (w 0x1bfc1aac1d10396 0x36341724dd58cfe 0x37ce0e58013039e 0x373a723c2fd1385) (w 0x249c3c98e498326 0x1acc3d3891f1fba 0x35a44e585ef06ae 0x3c7c1b5897d0466))))) (q (q (q (q (w 0x5c0098e47133e 0x37523c9c9c3001a 0x35a60e881cb0466 0x37564cd8d8d05cd) (w 0x2ab61db86e31559 0x37023c9c55f0f25 0x18f457688e70eb6 0xf943464dc18f4e)) (q (w 0x36644cf43e58d1e 0x396659f82fd05ee 0x39860098017001a 0x1b2c733c2ff116d) (w 0x269c39787a31ad2 0x3459f8e610f26 0x249a3c9c013002e 0x2cfc3c98e6b85ee))) (q (q (w 0x1e4e0098017001a 0x375273ec4670cd1 0x73c189831d0642 0x35a26eac1cb0026) (w 0x1e8c2064e818d4a 0x73c3d3836e881b 0x16c43344e85839a 0xe2c74ec6051d2f)) (q (w 0x2cd478f87d1071a 0x13e42b2823f1cda 0x1e4c4d8840d0f4a 0x8cc11f8e6106a2) (w 0x241c71b89ca871b 0x22e44db86bf1cda 0x1b846b48685078a 0x26c40e881cb0fae)))) (q (q (q (w 0x2adc48c83130f26 0x26bc2a887b71236 0x3a044e3878f071a 0xd44742872f0f4a) (w 0x2cfc119823f1cc2 0x7460098017001a 0x73c0e887bb06dd 0x39841a889c7039a)) (q (w 0x3a020e8c233047e 0x7446c342338f46 0xb4406588bb0f4a 0x3459f8e610466) (w 0x7463978013002e 0xe34119c2d11a6d 0x5c00681d111e2 0xbf459f41d18026))) (q (q (w 0xdbe3c8891c86a3 0x267c0e8833b0465 0x1e946f941d19c8e 0x2cfc0e88e6a8467) (w 0x7460098017001a 0xe362de85b108a1 0xfec24d836d1015 0x1f62206c8190c1a)) (q (w 0x33946c944518b2a 0x247637187d48f27 0x1a59ac5a51559 0x3792003c0db01ca) (w 0x399c59f4ce58aca 0x1caa6b4c6bf1a6f 0x1cae34f869b0506 0xebc1d9872f1ad2)))))))) (q (q (q (q (q (q (q (w 0x35a63fb81d1088e 0x15944dc86470a3d 0x1a1474483988c8f 0x198c6b681e1162a) (w 0x2b345ae85dd051e 0x22ec2ad87b71232 0xeb41d9872f0c8e 0x1c0c1ab83b1075e)) (q (w 0x35a448386a70f5a 0x2cfc40f88d90f1e 0x111c1a88cff136e 0x1e8c0e88441089a) (w 0xbbc5fd8bdc8c8f 0x1e8c331c2c50b5e 0xd4467f89b70c8e 0x744220844d088e))) (q (q (w 0x1a9c7c9464786ae 0x329c2b38b3f1176 0x3de449e84b71696 0xa3c3dc853d053a) (w 0x25f4315878b0bde 0xec41d9810b058a 0x35a448387ad0fee 0x110422386471e66)) (q (w 0x18ae3d181d1089a 0x191e45a88a107c9 0x249c483c2f7167d 0x2a4326462b8c56) (w 0xb8c19d8f3497f7 0x147a653c0d701c2 0x1e9428f4d698aca 0x364e2f78e489b0f)))) (q (q (q (w 0xbdc45b8aeb124d 0x33fc4d18df385fe 0x1104226844706a2 0x2064205435183a2) (w 0x10d403f84e68817 0x36342934e47885e 0x39263d2858d0b46 0x23ba191ccd50645)) (q (w 0x9645f84e6190d2 0x3c125f8cf450d0a 0x181472d4e678e06 0x1f3444b869a9cd7) (w 0x1c54361877f0f96 0x14d244bc8151c5a 0x1a12736c7610ed6 0x1e5454a4c1b9836))) (q (q (w 0x7e41104e818692 0x3b2626884329d53 0x2dbe2178b6f1715 0x11a40f6802f0865) (w 0x3b6e5c5867d04ba 0x32ba773c5611429 0x3d62775c2c500ae 0x1dcc62d4ef180ea)) (q (w 0x1e5441782d90eda 0x18c3d88424905f 0x167c321442580d2 0x27761fa89dc98b7) (w 0x390275cc03d1d71 0x125c05d4ef3878a 0x3cbe0db8f0f818a 0x2da279ac2a50c99))))) (q (q (q (q (w 0x17a45884ef39de6 0x17942548c229e8b 0x3d160c98f449eaf 0xbfc50181e113cd) (w 0x127c29d49e785ee 0x4146884f598d36 0x172c2dc800e9a23 0x16f42d8800e9ec7)) (q (w 0x1e946cd4eb99d72 0x31a62de8c689b37 0x7ec5a482cb1f91 0x279e4f38a969ed7) (w 0x19ea6cdc4fd1b35 0x199a7b8c3290dca 0x168c6ca4f778ad6 0x3da26cac19f0f1e))) (q (q (w 0x3e4e3cd890b1fb2 0x2a5a7d2c2b90445 0x16e42914faf8ac2 0x3eb61e88fac9f63) (w 0x148a7bbc5c11eed 0x3ed63d284fd01de 0x3ede01c80cd075d 0x3f0a69dc8151a75)) (q (w 0x16c42b2852318da 0x327a7ecc4ff0f42 0x1b243ab4c9f8dee 0x11242eb4fdd8dde) (w 0x179c6bb4fe1887e 0x344e2aa8d129aef 0x356e6ad83e9001d 0x2af4493850117c1)))) (q (q (q (w 0x19d480381fd0a82 0x1a9480b8ded0f36 0x124c2338d308a03 0x3244d945418afe) (w 0x2f862d88d30957b 0x3f8e26a84c91a61 0x201a059c2870165 0xa14120428798e6)) (q (w 0x35f43e0829c98e7 0x35f645188a110ee 0x191e6858d350c8d 0x17bc69ac10b12f1) (w 0x3ff608589f29fcf 0x3a327ffc4cb1a61 0x42c1ab89790bde 0x1a843c387011f92))) (q (q (w 0x280c0fd85391602 0x424081828e8a73 0x400e1da8c848d43 0x2407c50059a4e) (w 0x402e2f78978a00f 0x131e26384d31a61 0x434806c105124d 0x3c342818668a01f)) (q (w 0x181426345039916 0x1052786c6690cde 0x40464918bcd00da 0x27b44a5854d0f6e) (w 0x129c26c84df13de 0x28043c789f70f5a 0x31ca2a6c52b038e 0xc1c3ab875504c2)))))) (q (q (q (q (q (w 0x136453d854c98e7 0xae41d083a318e6 0x15364db89ff1336 0x24f45a585510f6d) (w 0x1e3c4fb87ad157e 0x405629581c71402 0x61402984970161 0x2ad42ee85fb12f2)) (q (w 0xa7c15b8b150616 0x266c1d0839d0516 0x14f44de40b1894e 0x2d52185c66d0cd6) (w 0x2adc4f787d90ad6 0x2d7455a893b0976 0xc4c4a5830b0bba 0xe74058828b056e))) (q (q (w 0x27c480a83570742 0x27f450f8ded0086 0x27dc3d689f90a9a 0x71c500878f0f76) (w 0x2c64db89ff0a56 0x27dc4fe8ded06f9 0x14ac0e38a010f1e 0x4f2185c5fb0aa2)) (q (w 0x1f5c3ea83131ae2 0x250449d8867156e 0x3ea4370870116ba 0x27bc18582b91f82) (w 0x256c4bc85fb128e 0x26dc05881bb036a 0x28043c787bb13ee 0x2c64ff852b038e)))) (q (q (q (w 0x27b433883c516dd 0x7c4349868f07aa 0x199c253873d1a46 0x177450f87bb0f5a) (w 0x27f450089f70dba 0x27b46db413d8f42 0x2d942c6813d0ad6 0x243c5a780cb13e2)) (q (w 0x17dc45a886d1242 0x2b3459789f90dba 0x1edc54089eb1232 0x287c4fe89f70f5a) (w 0x28043dd878f1bda 0x19f209ec52b038e 0x1b7c1e287a10ce2 0x8443708d5913de))) (q (q (w 0x24b4145894b0e72 0x4f418983030732 0x17dc4bc81b519f2 0x1fec36e83570bf6) (w 0x2d3c566890f165e 0x15443db89191242 0x27dc3d689eb040e 0x71c500878f0f76)) (q (w 0x27c450f89fd0a56 0x2c44108ded0196 0x2f82058c9b713fe 0x15947868c8b18d2) (w 0x2b541ef8412827b 0x2194698430b8a16 0x5961ae816486fb 0x2982209c2b71739))))) (q (q (q (q (w 0x78c33f868308de 0x219606485268a9b 0x26f632682011929 0x179c3ca853f0911) (w 0x166c3ca8d748913 0x201c80f839a94c3 0x1f7c51787d895ab 0x1f7e189864d04ce)) (q (w 0x34c438e8c9f1791 0x1f2c6c28e930eaa 0xe6a5aac99b0f9a 0x1dac57c49019202) (w 0x168c5e985551576 0xf925b7c79512b6 0xa9c3264b9d9afa 0x2bfe5e781ad15fe))) (q (q (w 0x2f3e4398f351459 0x1b1c5f0c4cf1bc1 0xa9c4629012993f 0x1e844bf8d3099f3) (w 0x148c2c18c2c92ff 0x19d43d084f90192 0x35c63778f68985b 0x27746988d75925e)) (q (w 0x7f42d38927185a 0x1acc33a89cd13fa 0x1a944f78a7b0d72 0x15042174d7d8f42) (w 0x302a6f0c8bf07de 0x302e21a807d00ee 0x3fd4786c74b0455 0x34c4082844d03c6)))) (q (q (q (w 0x39dc4cd84cf083e 0xf144d98c0b07e2 0x10e403e900c883f 0x26cc60583f1083e) (w 0x37b435789cd078a 0xf1421d8de113ee 0x113220fc6a51afa 0xae40fd81051e7a)) (q (w 0x40326bec99b072a 0x1a946f0c1fd0b4e 0x19d44f786b9139a 0x107e20f856714f6) (w 0x273211cc2cf0471 0xe473d82cf85fe 0x43449383d10a4a 0x30b63d084f9185a))) (q (q (w 0x11cc33e86bf059d 0x30b4698892f0a3e 0x30b633a87a109f2 0x3d6473dc6bf1e7d) (w 0x19d427c8c2d07ea 0x24bc3e58c2e985b 0x1e8411c81dd0d06 0x14e211cc6bf0cea)) (q (w 0x64c4fe84b70a7a 0x13e43f082388a73 0x25e211cc6bf0cea 0x249c11c85390206) (w 0x3cfc35f81fd0b4e 0x159c2b289ef13ea 0x8e633a899b185a 0x19d411c86bb1bc1))))))) (q (q (q (w 0xe42934239859e 0x1bc441f81ed0b1a 0x3da43418a010dc2 0x19d434487a1190a) (w 0xfea167c6bb0e5e 0x2ca293cdb91d16 0x18c41640b38946 0x13646f6453980d2)) (q (w 0x1acc4fe4c2d94f6 0x136c26f8c8593de 0x3a2e0d489e89bc3 0x302a79ac1e31831) (w 0xf1436589b30ace 0x3d943d387630cb2 0x71c2c682fd1e7e 0x14044a581a50ac2))) (q (q (w 0x130426184c513ea 0x12440e38541094e 0x1a946078a7a9817 0x3d661b5892c981f) (w 0x24927b4c10b038d 0x62c434c06d10d2 0x2f4c4a587a71bba 0x132450189f112b6)) (w 0x158c74385bf0b8e 0x302c607854113de 0x2e3c4950922 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1824004582758588422),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,792726454290980997),(33,6235476935654773530676),(34,342312608973602825),(40,8560262142083443753095),(42,113260906135695),(66,1376296),(80,1843241),(81,14942214005765513011206),(87,4686035992510107975709),(88,574473699764948415592690016308),(89,131402243891334),(92,124825649627337670391423046),(99,1139459090075525184),(101,66527433515093),(103,9408979020801700765858),(106,117661972979867),(110,15237379929192672763923),(116,1085494517682479270),(126,116560313417877),(127,1144037465621446814),(136,619027450555899340452879679642),(138,13422501975),(149,9224371956933029240979),(150,76471679389624492671361171),(153,139103321989289),(155,544759509646406076895413289100),(158,633898146196749706355379798068),(159,1153027620096704561),(160,633901773675301922483341738146),(162,633902378470266619079974944941),(165,9445872500154771898583),(166,12684894363),(170,124826276857160326758129737),(177,9445818460806795624621),(178,172884213733436579276844224388776767881247),(183,38387564200847579227545673),(188,5131964675349653641390788703420561),(189,67405731857672160349945996),(191,68007944125088694094856325),(192,127004935749768),(213,515043811359123902082040602744),(217,139103321989204),(225,262470492037476332793191841836),(226,1315075283132653572),(227,1139528365549494324),(228,1044941227764793480),(232,1335409),(234,477902285560816616055923515547),(235,130857454854319),(242,58337607564905675761123487),(246,810742502202318980),(248,1324083581899038726),(251,139103724535895),(254,8560329705974398263431),(258,1035923583082487942),(260,77379554359460933129224351),(262,116558702747783),(263,1035932380047982760),(264,38387564200843729929895953),(265,35062649212482430412857364),(267,12618577314011329257554),(268,1062957276078612647),(279,1769972931565568044),(281,117110136397852),(283,8560194570494699405457),(284,8523364153083766448180),(286,1139540463197888669),(288,102266259734690),(291,963874785808597141),(312,13577312602188096593959),(316,860289795288826018),(317,1013428127752904905),(319,103366241173637),(323,5192928283521582204839591849230480),(324,8560302678328783478946),(326,17614096561584327188257083269163917359),(327,67103352950414751847989380),(330,1248986025796747394734326425294449235749904430),(333,111225344864159680946511889),(334,14093884496544566927454),(336,1085478022457639057),(340,72845455265533977341075596),(346,77380587593332631719485585),(353,77380587377136757714043042),(355,1157564208629350464),(359,517269245398963529431109534598126944329780),(366,115465033918161135642280023),(367,103366241058964),(372,7416460411876467294344),(373,70125077028004430244610182),(378,990910679572783237),(386,1099010815397568681),(389,556756452740108150315508742118193764671496),(394,14905446626656480772125),(401,8523287577046560399532),(405,14130714927699797540944),(409,851279847053607069),(411,633901773675301922482066571421),(415,1085495618804056136),(418,9408852893622244491421),(420,16979255381),(423,1135012671898681500),(424,80273342496881),(426,134155989524643),(428,14093884494345342033979),(435,1148524020670759074),(439,6896328786825232669700204274352148),(442,105014904504479),(443,140200551743650),(444,1148522919883980959),(446,42539859952037641271465358232233869364),(448,1148555357825917087),(450,38388006895679902000398401),(452,1098984424769757361),(454,1013431426489106595),(456,9482495745932913852578),(458,12886376569),(466,2804229396311381688324),(467,12618104422856315822147),(468,1139514613868953628),(469,26643054691),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,113643639274794003492175945),(478,1459212463857246212),(489,954875284611965060),(494,348489191385925354324619846342153684394153),(498,59489565169092874325779411905010057288),(499,262474119257666047147497807878),(508,963883583378350214),(509,1035941177416278150),(510,1035945575462789254),(511,1035945575865442438),(517,77078060986019097074999465),(518,631418941572174998429800865926),(521,8560158537849054044293),(524,77380144848956864553672879),(525,544758000333999643855835906182),(527,7933059317379904643124),(529,1062960026334036105),(530,8376892688969767052955846304923657),(539,1022608294040697906403258073175),(541,120960709206217),(542,15053020595190753755202),(544,923326993851793540),(546,16175145185),(547,932334193106534532),(549,13577312605488242360365),(550,986377388634980484),(551,1085495066498506915),(552,114852565098911131306205244),(554,114860497212358231730036813),(555,99135754550050072937701446),(560,703177750449056501326776868884),(561,9887945740058032709636),(566,13422501973),(574,12027736547755672788998),(580,38388006895682650913808404),(581,53199193144132843315757192),(582,2535593389368158013299577647177748),(583,9445881505702007373986),(590,9445746393866841956512),(592,14966702223),(594,8892371093253319286929),(597,314470925970209835031416348680),(602,99517748977797),(607,2271892346101135253292025345753104),(611,8892344073304956895284),(628,1080987069898621072),(629,11275280449),(640,626470203360584571033815425076),(641,42540184482971909016865545569529208884),(642,981902380739747986),(644,16980385985),(647,12544200349672429617172),(650,9335151507164628623561),(651,2352999702199755993894608833871892),(653,9408852905719020175553),(656,990910679573102740),(659,631418941461512557183219908808),(660,9261364524272049627284),(662,33435841958856862548429836807236202815307750424646),(664,1540282755513507910),(667,9445872508950931841197),(668,1787969188669833225),(672,1004424226965717044),(678,76171329727821077353406597),(700,2292184664666116030829683314130976),(702,15495837029652341907482),(707,9445881521098324664513),(708,619043772456578838027178574011),(715,8486484173537817460935),(723,1044962121438535813),(726,2150173130585465956269840052797468),(727,869298644079419554),(739,5132006769542414243457518709145631),(746,1135030266232471708),(748,77380144857966263972266129),(749,108203399286036679835312166),(761,12618104421207048380447),(764,262474421489161483201370275844),(767,2150173131189928875084353894891550),(768,2555846082366163931527589801771038),(769,2555846082063747991168796903096350),(787,1148538315798208669),(788,14093884498193632993367),(789,64985149857110767688359999),(790,1044928033423687813),(799,14056855885013754445856),(802,292188911588520834529724375060),(803,147290334922157251642335499006334135338505112328957381198192590880),(806,869298643609600157),(809,1067449880052809864),(811,869291495843684413),(812,116560313131125),(817,77380255335743431277617314),(825,138554573168781),(828,15638208713),(829,1711436585126035516),(832,129757942939812),(835,131401304367238),(842,108205022599515166208704582),(844,9408924951217087725728),(848,8191327264454925869188),(858,1148557009375109240),(874,9445746381769663594653),(875,309521886043736398337828888605),(876,14093884496543895789647),(877,124826276857169123925016614),(878,14093884498193834369118),(879,108203214755541699262930991),(884,292183169190877666690479087648),(885,37480722275684918933962796),(895,1135039063399170220),(900,2576175539736601658792478325252116),(902,9335043411426850447508),(903,21104030009139818081447655068085469228),(904,63478060475118316012452848471684792383),(905,13503584177088541343790),(915,1126006022332702874),(916,1080995317645164718),(917,76775645027646455489872070),(918,1144045712428351662),(920,1144006670839177256),(922,1098984424098644141),(925,13577871053491706396720),(927,77379554359467529997664415),(934,631425893486010160697130262690),(942,36573843412016810471006228),(945,2454463750953809599533818548191264),(947,812120101089475198925517660165),(954,124826092412252981700476978),(956,1062966623538061476),(969,555399311138960866491448108291436992266271),(999,9003029041897000100018),(1000,1144052860663316666),(1005,812122821726039217393512292420),(1007,517261269179001330677608009349022605754434),(1008,9408884439714182652111),(1010,1080990367828877417),(1014,118210721759364),(1016,1540284404713701407),(1018,9408812373322977894598),(1023,1720444884026638398),(1024,9408924967160811716770),(1025,14227873881),(1044,869299192425062449),(1045,178283314408939000453610389508),(1046,1787965337157812228),(1047,309512818362206001125912772628),(1048,12101532540045925842961),(1049,1842008532686258180),(1050,1126034062429536443),(1051,126035128795223068785541180),(1052,77379738826909367880007848),(1053,14020376745076497219676),(1054,3547445),(1055,14020097521899533074524),(1056,32038674249289998237229062),(1057,3252489),(1059,81304430810679363213336642),(1060,515045625670267095502954946705),(1061,58337681405932862709162129),(1062,269902967459890680502558244892),(1063,1062977068563013765),(1066,3449191),(1068,68009752068149049088393352),(1069,3547417),(1070,3350811),(1071,140203907670151),(1072,12544348986602209058845),(1073,3547421),(1074,9003002017000365523091),(1075,3547423),(1076,13909241388478532583441),(1077,3252517),(1078,3252519),(1079,9408924972660920164514),(1080,1098981675319214200),(1081,9445602257235269124253),(1082,1013430327178879174),(1083,14499618272979467206722),(1084,315820256148460409418912161102249963167880),(1085,111225344864159682557190192),(1086,64381941429492603098791988),(1087,4685981958111478079561),(1088,1585320401323089951),(1090,3416373),(1091,8892402627796626964589),(1092,114852565098911131373248581),(1093,62871263824369476659413128),(1094,1035925232349929606),(1099,77077913371531361771659426),(1101,2695489),(1102,3252549),(1103,76473819441645366543745186),(1104,3252551),(1106,14942340130748496445506),(1109,1153059506269577376),(1110,3481929),(1111,129661131472797063147208712),(1112,1098994319703179412),(1113,876630),(1114,14610298737421724516418),(1115,756685010740740136),(1116,900800198816596040),(1117,954843394345042004),(1118,864771401797632064),(1119,1040453574143418569),(1121,9408852905718483009695),(1122,1139516821281816738),(1124,279808000370424893023302664236),(1126,287229897655069168270947024904),(1128,8486403099393105141824),(1130,3514711),(1132,1134987379439861884),(1133,29961965646352615401808149460533954774023312818242),(1134,76473450466222698405568681),(1135,7859209291242790887558),(1136,1143994578694602878),(1141,3514721),(1142,1080944183911415920),(1144,963850593599782998),(1145,1144046262788087982),(1147,633901773675301929082223599784),(1148,103670075013913113367658534),(1150,2576168112700828883343039884091474),(1151,37480722203628425615786028),(1152,77380144655278989490151586),(1155,80273342496821),(1157,139104396042404),(1158,129757941899301),(1159,3481969),(1160,5760439563852157033776580529463316),(1161,8377209640307959275337104757555287),(1162,62569327476838052316414088),(1163,1008886589873487968),(1166,114852565098911132782657613),(1167,38388007003775639510253630),(1171,810728206269186100),(1172,657604719426961424),(1174,7121298999746523029649),(1175,119861063303365),(1179,11400659861783307993150),(1180,314473646569853334957396074527),(1185,725166955476254736),(1186,86871082803233),(1187,4464634540025644245065),(1188,2576145825548512375407572159111176),(1191,8486511172590022500448),(1192,67797767502730360792979215978949263392),(1195,106115020120188),(1199,309519165997544756919897989124),(1205,6862963503626974273679),(1214,711649014467035166),(1215,557138912105542943020330418228),(1217,1144031963700273247),(1218,810735353900073012),(1221,8892402629995650220201),(1222,77380661434356521609183406),(1224,8892235973167319941255),(1225,2454463750954141640924395534024735),(1226,1044952223686230149),(1227,9445872497402972487837),(1228,140204712665261),(1230,1139538264241643693),(1232,1085491219550249096),(1233,119860593524856),(1234,968391031363379333),(1236,959366238378991749),(1238,11275272257),(1241,118211795820692),(1243,1843368),(1244,1013431976379195590),(1245,8892344072204908036229),(1246,4827785472304891864974774622199953),(1248,12148121757),(1250,130857387614409),(1252,812121612837113087063264665670),(1256,99517144924307),(1261,7896071221203576725568),(1262,1085495069049020623),(1263,14020088509751603191861),(1266,9371981909726180876393),(1267,17047003262),(1270,8486403092793753395252),(1277,103367843513966311968006217),(1283,8052963399303364421297108674953220),(1290,12987016787981905887249),(1295,8855473082259450224692),(1296,73753035303672658330419349),(1297,106115691282594),(1298,594283460661206683532781674650),(1299,810733703222796349),(1300,77380144799411771899838671),(1301,12987070831177568550941),(1302,9445602263832338890897),(1303,37783470270965980770877486),(1305,1135011022027219100),(1306,117658348593286),(1308,1085491218207809695),(1312,9445872510601273245915),(1313,7748727257969816292311925057536079),(1316,68010120926460533521105029),(1320,105565196853300),(1327,1103503968993730758),(1328,309514329740854973941332312084),(1333,87420168077432),(1334,1134994527070748796),(1339,10671390840),(1340,1139523419156750481),(1341,8486403092796035375156),(1344,933444573054567718107344601165),(1346,1040455223679312073),(1347,1044962121505898659),(1348,9408911458013143376062),(1350,262470492295739760873408970758),(1353,633898145016045471457156022429),(1357,954873080286290009),(1358,127558852591779),(1359,103366958043227526810714191),(1360,1008923978503233625),(1361,2892057),(1362,99517413433477),(1363,846776247090651269),(1364,14093884498194169839678),(1365,9445872482558760181905),(1366,63145226128568818370367410607894405193),(1367,4462657538736124996885418804805684),(1368,77077323026176458423279776),(1369,3383639),(1370,2576175540341064627155384631164976),(1371,3416445),(1372,3121505),(1373,2535603292888878138225496202870816),(1374,118211795820691),(1375,14093884498193834369086),(1376,1153061708313116883),(1377,1153060609002791125),(1378,132504910110884),(1379,9445881522748330311893),(1380,841834288957420180642357387284),(1381,1085491218207752349),(1382,3383679),(1383,7969952822025367494789),(1384,1067452076055724084),(1385,519993996839704181783383421277150257299574),(1386,5192928283521582371481575832928444),(1387,869299742987010207),(1388,2892061),(1389,3137913),(1390,9408979022452780179644),(1391,886403456061535570322036416582),(1392,725145517147291678),(1393,19275672069133640936976286897315938316),(1394,129757943079075),(1395,63477573697286618966887176397136789591),(1396,1148557007965921461),(1397,106115020169378),(1398,2576168112700718175857000131002400),(1399,2576168111189302646921681460396064),(1400,32039854985043498058162180),(1401,1157494381789249600),(1402,9408843898519966613556),(1403,3416405),(1404,2352999702804366491168061698342932),(1405,1049444271125954600),(1406,2494976570029928184136791969284128),(1407,9445818439363231735965),(1408,1044962122311188649),(1409,127008023060649),(1410,3449173),(1411,19275672131039408277628379748389519372),(1412,4464535454786058362900),(1413,9445818439365111021737),(1414,73752777004220180550230217),(1415,9445881522748867313852),(1416,34155954870293305093595168),(1417,1144046262251012265),(1418,869296994543542434),(1419,7969952819276588228756),(1420,1013430876733325513),(1421,1153060609002799292),(1422,139104663568468),(1423,139104663273524),(1424,8265145769249180598430),(1425,9408924976506190790818),(1426,633901773564495342406030581917),(1427,1098995419684708499),(1428,114852565098911130903347229),(1429,7933005284632488460420),(1430,7379508370331318935604),(1431,1720444884026613847),(1432,102763159216205216163799060),(1433,77380144848956865694474416),(1434,7708157486397560836224291328073801),(1435,17046626391),(1436,9335025395928627650708),(1437,134153036538004),(1438,9445872495206566863053),(1439,80273342496888),(1440,9003002016999425859732),(1441,9445881522748867059900),(1442,3514709),(1443,12618036865563303231561),(1444,8560158547195238596744),(1445,3449209),(1446,9445602264933595349041),(1447,3383655),(1448,9335052421375286984858),(1449,9335137996365679403184),(1450,42540468501084985170998721322782457908),(1451,108203214755541698256355366),(1452,1153060608667254963),(1453,9335151503864684380324),(1454,14093884498194371297374),(1455,703187724824897537175839735820),(1456,12618117935304868028486),(1457,8892235973167320187016),(1458,38388007003775639376035900),(1459,14020097521897922011165),(1460,972894631594893460),(1461,53198639728292136364343429),(1462,103065538353158300222816316),(1463,3651220003732474511534203337080864),(1464,1099005867595538637),(1465,1044959372659728548),(1466,2271904730338006202848682145497134),(1467,3449175),(1468,3137879),(1469,127006345175209),(1470,3449161),(1471,2892105),(1472,2109610786955935926285395525107720),(1473,1153061709319880926),(1474,12987016787981905764384),(1475,32039670540121858879045636),(1476,1860038329056813126),(1477,76171329727821077353693380),(1478,76171182140357687318487176),(1479,1139514621721690274),(1480,314474553264218049226603929629),(1481,2535603292888472296343975930331168),(1482,2535603292888472287334577115463712),(1483,1153061708312854707),(1484,70126220694607953212260484),(1485,35062427847049946270531604),(1486,19185017531999678667649133965369652763422021286116640177061954),(1487,1139531116677685405),(1488,1148541612990996637),(1489,7084401004151520624668),(1490,1098977826827509908),(1491,37783285731457754704044064),(1492,1376377),(1493,2576168112700238546999185020272672),(1494,12987016787981905764417),(1495,4259615217133407037068699517697311712884391967),(1496,102762974757773327792111636),(1497,9335151503865624019122),(1498,102762273731957281459183645),(1499,14020097521899197399100),(1500,2535588435190149223542019976560672),(1501,76472417308890197811265569),(1502,1572917),(1503,309521886043754414385807376404),(1504,1098981675319574661),(1505,13872514559911377305688),(1506,841837009926003066741935742996),(1507,12654903335411828588576),(1508,1148555905367113890),(1509,114852565098911132782436397),(1510,3514697),(1511,9445602249538553487505),(1512,7859249834636969582737),(1513,98966516178965),(1514,3121493),(1515,7708157486397560741648699153154068),(1516,277331515939624790701357154348),(1517,12544457057050414456900),(1518,134153036538020),(1519,77077913330981368912666781),(1520,9445818460806594502832),(1521,8892375605650314879142),(1522,12101573072442572193833),(1523,66497856896837421320347788),(1524,14020592917858611003484),(1525,134153036538029),(1526,37783322674486047780020244),(1527,14020088509751603462227),(1528,604183051597523993776805355668),(1529,109960827576452),(1530,14020088509750529646652),(1531,129660873218382780596396061),(1532,77379554490085665703985309),(1533,58337644395336281235792015),(1534,257518127491198472072242298888),(1535,1044959372659425413),(1536,105563586043937),(1537,2352987321590326626498138821787665),(1538,869298093987987615),(1539,140204713058492),(1540,106389936675054051691593757),(1541,626464460741607505807316820020),(1542,9445872508950931865769),(1543,71938465856511610102554676),(1544,1148548761561579679),(1545,9003074081741430235269),(1546,1126004373065261210),(1547,1139543212043870372),(1548,1017930627264356516),(1549,621519652535068522788500570268),(1550,1148555359906676895),(1551,66498779238544706425299091),(1552,7674638256168252850185),(1553,29319919509905216216023072),(1554,1044931882318635172),(1555,1153061709319749822),(1556,99136086640982995342229521),(1557,309520072839514945129158246432),(1558,69521536604025633131798580),(1559,1126034062429560979),(1560,1148548761762881695),(1561,1040437078246555688),(1562,38388006895680449608409117),(1563,14020088513050473570349),(1564,96718234826099057001496593),(1565,869298644079460514),(1566,623995531359238162279860240532),(1567,99517748904069),(1568,9002984003701568995476),(1569,1013431426018943096),(1570,12581242475301330190396),(1571,1044959371854258309),(1572,9445818464106941358256),(1573,102763306749625409193877524),(1574,7859020122464376094840),(1575,12618144960200697258015),(1576,108203214782563847118676038),(1577,77380144799411771564171424),(1578,5192774758099788792620176973725712),(1579,812122821762932697843678453768),(1580,14429487224),(1581,106390084249003342497947680),(1582,1013429776952729720),(1583,314474552157359355011298205716),(1584,111225861422538290866479152),(1585,127558852591782),(1586,1126034062765080754),(1587,12752167078),(1588,77380144799408472895103136),(1589,68010268680581851062206621),(1590,9003002018649834406021),(1591,103366241173651),(1592,16443228326),(1593,633898146454972586095898132642),(1594,623995531359238162279457529989),(1595,77380661380303427791585442),(1596,76775645027646455489609894),(1597,1148555359034204353),(1598,77379554463065167451390111),(1599,869296994543485073),(1600,1148550409084018848),(1601,13245293718063838543942),(1602,8855337974270226407476),(1603,8855473088856117289024),(1604,77379554359460933263442077),(1605,77380144799408473029337248),(1606,132505446981795),(1607,1474601),(1608,77379554476576516559077533),(1609,972894623742074901),(1610,8781442908838572581009),(1611,1139543209829220512),(1612,127006345150639),(1613,12986944727638820388893),(1614,36574286156395327020261458),(1615,1153054009516957872),(1616,9445818464105330712752),(1617,77380661380305077797257391),(1618,1130537662727880868),(1619,4949447747415342860272707157270549),(1620,123314603042287727034376258),(1621,1085487370991116421),(1622,1013432525396369528),(1623,140200686010534),(1624,103366240837765),(1625,1153061707843117231),(1626,1035937873579024425),(1627,138552693170293),(1628,7121294492298605027490),(1629,12618036868861905264647),(1630,1044962122310688903),(1631,1022608598670418695775146672215),(1632,9003056067339632058501),(1633,702630269400358997),(1634,124807187701924),(1635,106390084249003342497579037),(1636,888875104198626274887424155656),(1637,124806717800596),(1638,1067447680156934276),(1639,3166850113202627106908418604445470220431294481),(1640,1153061708783009985),(1641,14020376746176210174044),(1642,16040476847),(1643,9445881522745175875746),(1644,14020088505352482988085),(1645,9003029036947452944562),(1646,34897455272798138047227799558209602813957587583056),(1647,77380661294708645384437919),(1648,9408924975956904779938),(1649,106390158108042179712901137),(1650,8302003224201265709204),(1651,869296994543140880),(1652,14429388830),(1653,106390158035981287140532256),(1654,12618104422856315822099),(1655,9408843898520101027960),(1656,77380661434342775969005688),(1657,124809201172684),(1658,62871780364728738858016908),(1659,1148557007630377119),(1660,9445872508949119770786),(1661,9408812373322977894601),(1662,1139528917520589001),(1663,981897982156210240),(1664,62871559003799854209179781),(1665,1035942826683719814),(1666,1148557007965921437),(1667,77077913200374231879385247),(1668,539803519761609985081052635269),(1669,106389641527145573804253216),(1670,14093884494344268242975),(1671,118210385412126),(1672,139652406214782),(1673,12987070831176964505632),(1674,12617949353),(1675,76171182081789450612244640),(1676,1044962122311188615),(1677,85769960726549),(1678,14093884494344268259387),(1679,14020088509750529450013),(1680,118208171376760),(1681,14093884496544902029359),(1682,14093884494344268161071),(1683,1531277205324726301),(1684,1148557009375576286),(1685,1153061709319749791),(1686,126035128817741066922393660),(1687,9408924967160811790498),(1688,981897982156111924),(1689,5192923329041194462796328870584482),(1690,118209580007454),(1691,92368775725188),(1692,139101174407316),(1693,77077913376038260135559344),(1694,139101174407332),(1695,1153061705292939440),(1696,1720444884563615838),(1697,7416406362082459566212),(1698,9445881516150925017278),(1699,972894630990749843),(1700,9003002018100078477460),(1701,99135754527527676485877801),(1702,7748752016770491319457928652120096),(1703,108312969494662),(1704,1585320401457192977),(1705,631425591586592153365460287678),(1706,95507501216557454743404572),(1707,140203907670214),(1708,309519165997544756919495245870),(1709,8043748802220925706402),(1710,9445881522748464136256),(1711,1076480171736399992),(1712,1085495069049110703),(1713,9408884439710558396578),(1714,981902380337037398),(1715,1153027620096835759),(1716,73752777022235678772707524),(1717,1148548762098712766),(1718,106115422920873),(1719,117110941851805),(1720,1099010815733375172),(1721,1085487370991116408),(1722,73753367367587282646843597),(1723,2576175539736011340464121482543136),(1724,2576175539736011340464119670374431),(1725,77380587593315588282744994),(1726,40047699464043132630145823949714300980),(1727,8855446076609772716231),(1728,12987070831177568526368),(1729,106390084249006641569603613),(1730,1085473625552068770),(1731,8117540287063797563573),(1732,1130537659036631188),(1733,129661463554730484153188369),(1734,959366236432547868),(1735,1098984424098521116),(1736,72845455265533976401526924),(1737,314473344338484013438058700831),(1738,2535600817613114903316371505127441),(1739,1008892084881104917),(1740,139101174259764),(1741,972894630655205523),(1742,77380661420845722727334094),(1743,77380661434356521609445582),(1744,106389641527148872540086289),(1745,7969916788280344584325),(1746,2576168111189302646921681728897056),(1747,14093884498194169970782),(1748,9445881521099398168751),(1749,9445881522748665798861),(1750,127005539819679),(1751,12544348968460132958237),(1752,13422567513),(1753,1144046262251151529),(1754,7674638256168252850309),(1755,1022576860013929463193333850182),(1756,1148538315999994054),(1757,905298849701363728),(1758,1148540514217484408),(1759,347124904190207610425597335876238062354470),(1760,2576165634402566604938307468722208),(1761,119688268305299409180672066),(1762,1076486768202145926),(1763,20771580998661322183954002371116531743),(1764,119861130461395),(1765,106389641527148872808988745),(1766,2454463750953809599534918328320032),(1767,299617157098894243277373513760),(1768,515044718053547161499015979150),(1769,990910679573217428),(1770,9002970464309477908541),(1771,66800826099900788803485832),(1772,1035950524204638342),(1773,113643491687329514750935113),(1774,13872496543862660702281),(1775,9408924972108614082722),(1776,68009788903073357310533684),(1777,127558852092039),(1778,972894631594852500),(1779,12618036868861905264713),(1780,13023932792477925957714),(1781,292183169190877665041144496160),(1782,8855473082259047522356),(1783,2454463750953809599534918059819040),(1784,77380144799411771899830473),(1785,7121172875864863441017),(1786,20106967047813608239390048746373120029),(1787,309514329740854972839673200669),(1788,1148557006153728160),(1789,73752592545788292178264270),(1790,4353868501142683140127),(1791,810734800855269409),(1792,314466089898014509989328732192),(1793,108203214796074095909396553),(1794,2292184663456931934276724996833312),(1795,990909030104375444),(1796,139102516584605),(1797,20771581045703950444968155034079952928),(1798,77380144830928721678827695),(1799,896311993962717318),(1800,846828367532301131100445139029),(1801,2454458795566616722231602266636319),(1802,1071984270166704297),(1803,57126431012802431585845336),(1804,68010194893606652984156305),(1805,127007955943593),(1806,14093884498192559169598),(1807,1044958820420599941),(1808,8117540287063193264261),(1809,117110136520837),(1810,9408884439714182586569),(1811,12618036868861905264725),(1812,126458200178887),(1813,7416248718502241697832),(1814,9445881521099398504670),(1815,2292184663456931943283924251574304),(1816,1153060609606951132),(1817,9445872504003129614537),(1818,1148557007496159389),(1819,1022576860013929463193333850185),(1820,1035932379846656168),(1821,1139532764468461688),(1822,309521886338924840862033027101),(1823,9445881516150522241214),(1824,8560239617486827618436),(1825,1139543210366369956),(1826,15033172021),(1827,39881545947237950569739523907477078185),(1828,527425932573040667241065750621),(1829,9445881514501254660255),(1830,9445881516149314166943),(1831,515044718533180521813973803150),(1832,1787953244006555652),(1833,9002984002601856114836),(1834,12986944728738600517663),(1835,108207678930658481849253958),(1836,1139500325721391236),(1837,999917878962176135),(1838,1139543212446990500),(1839,604184865207686419244234604676),(1840,1589819049121054728),(1841,12987016787982040104977),(1842,72846340893922941463986312),(1843,886403455692537632955101274185),(1844,1130525566757953671),(1845,8302021240249378291847),(1846,1540298698432110662),(1847,77077323026172059369865375),(1848,14362001461),(1849,9003002018649833898131),(1850,77380144857966262831538351),(1851,1085485721992159433),(1852,972894630990479507),(1853,15638257844),(1854,77379554490087315038904480),(1855,1153061706366836926),(1856,65978550116437),(1857,7121298999746992775313),(1858,106113811816567),(1860,1135039063399170237),(1861,7084360425567198388241),(1862,314470019017617729175188652064),(1863,1153061709319626945),(1864,5192923329947888899567644306800796),(1865,77380661380308926490812592),(1866,9445818463007429746864),(1867,77379554490088964776173728),(1868,77078356151939224357576866),(1869,9335137987568781041812),(1870,77379554476576516559511712),(1871,72846340934460285912645768),(1872,1044962118485704840),(1873,9335016377178527531072),(1874,116561118437460),(1875,569519521424225367597751271623),(1876,792726454156722311),(1877,12148048020),(1878,98967322140813),(1879,12148088980),(1880,65289853509024612403519621),(1881,981901280825409620),(1882,1144046262788145329),(1883,77379554481078465979482257),(1884,8302007727800624390277),(1885,8560307184677793996933),(1886,66498779238544706290983045),(1887,140204712902849),(1888,15503769769),(1889,2576175540340953888138649525747744),(1890,2576175540340953888138649257287712),(1891,127007888842916),(1892,70125261608051102956265608),(1893,1139534964834541732),(1894,633901773896676362166604251298),(1895,792726454291046533),(1896,106389051217824415410806801),(1897,9003029034199143522468),(1898,131957436235919),(1899,2535603292888472296341775363342365),(1900,106114818891945),(1901,343045172178530188471559779766124460441765),(1902,70126220951341722898866310),(1903,1044931881915711621),(1904,12752216230),(1905,1062977068562980997),(1906,1148555358832418927),(1907,12987052825575353450513),(1908,1148557006153965730),(1909,140200686035079),(1910,1153027620231053373),(1911,106389051208817216625811473),(1912,62871558931741709610090631),(1913,574469468081893935421320233092),(1914,117661570236615),(1915,140204713033921),(1916,954875284611965093),(1917,1139532216055480440),(1918,1540287703248609299),(1919,77380661434362018630475938),(1920,1153061709118423199),(1921,15436013655),(1922,108202919607636519910301769),(1923,9408979022453182972082),(1924,9408979018054733668509),(1925,9335047913926496256052),(1926,72846525433422369961312392),(1927,7637744768020833730696),(1928,1148544911525953705),(1929,61147003104704681136571173945312116802),(1930,12618144968447303024727),(1931,70125999545371894375547016),(1932,115465033918161135239618591),(1933,2576128491667288936085707345477676),(1934,8560329699376321863814),(1935,1556643),(1936,1022438075987951764),(1937,12986944728738331992096),(1938,1044931881915711623),(1939,9371954918371362455710),(1940,7896107245602079424593),(1941,15973802153),(1942,8892402627796626940069),(1943,62569032400989367489888392),(1944,14093884489946423287870),(1945,1008926177124515936),(1946,1017930627264356485),(1947,262470492037476332790507159556),(1948,132504305901737),(1949,9408979022452780179613),(1950,1044931881915957381),(1951,1474728),(1952,14227808329),(1953,139653412757623),(1954,4169428084752130842655),(1955,1540295950055694421),(1956,9408965508355497230498),(1957,623994323909180582197724250245),(1958,65289669010057028514783365),(1959,66498890031625530464845957),(1960,1022421581635739802),(1961,12618144951954360123423),(1962,8117414157133615939717),(1963,29319698144468333557760032),(1964,869298093518217361),(1965,20106967047813608239363025499005886481),(1966,2454463750953809599533818548191249),(1967,1139531116745236676),(1968,1153061709118423233),(1969,995412629462950021),(1970,9335052399378812108852),(1971,1153061709319626942),(1972,1139509672442535988),(1973,8560329687830778683528),(1974,14020088509751603454037),(1975,9445881522746383933602),(1976,14020088508101261893661),(1977,14020097521899197530172),(1978,1153061708313116795),(1979,68010268667072701447536797),(1980,314473646385412920766404100127),(1981,1376309),(1982,2150158270771006118244577354039340),(1983,106390158035981836896362576),(1984,106390158108042179981795401),(1985,14161526950),(1986,68626060731835543257643442835383050292),(1987,89618654298214),(1988,73752740007131645353918492),(1989,869299194304921649),(1990,5192893616968946841751801333088320),(1991,8191165085937522180148),(1992,1135026966690889852),(1993,626470506366937851373488242857),(1994,1157565304919687264),(1995,9002857884217955950761),(1996,77380661380303426583543872),(1997,105565196853312),(1998,109960827437065),(1999,71637415024765417651994760),(2000,77077322904560024413290656),(2001,626469296850763880140341936284),(2002,8892375584755768672420),(2003,1153060609002799323),(2005,851279296895164548),(2006,64381351133681695375556741),(2007,139646433239129),(2008,73752555643291296035217556),(2009,2251617368972795316747496375877660),(2010,990910679572979859),(2011,7342610376390283010182),(2012,1139543210030604452),(2013,1139521218791415944),(2014,633902377990588238712735776942),(2015,73753035303672658330419332),(2016,77380144848953015792959657),(2017,98966516703364),(2018,8859353118),(2019,594544977855111255),(2020,127006345150633),(2021,34155954870290006558760992),(2022,65894242622850078675615876),(2023,1013431426018943123),(2024,127006345150599),(2025,648584324623114321),(2026,9408924976508338536568),(2027,1099008065612054692),(2028,8302021239699488014492),(2029,761200156045508728),(2030,9445818447612454764713),(2031,67797767473017683897890856354648948765),(2032,1135030266232430748),(2033,8302016732799110881332),(2034,1148541615004549240),(2035,7932910669453532586036),(2036,8265145769249046364316),(2037,7859249834636969582728),(2038,9335065932723052249140),(2039,574473699433001609407595872390),(2040,7859249834635023155271),(2041,77077839584549018143350918),(2042,129755862343813),(2043,8302016732800856170616),(2044,76171329727821076347060420),(2045,109412279795844),(2046,98966717513780),(2047,72845824353562029527801908),(2048,106389641527148872808988751),(2049,9334863210809456631860),(2050,6896645717307240759312482205859869),(2051,810733704834072711),(2052,15348127970173423124560),(2053,6641539505102061822004),(2055,118209580662836),(2056,113945095817806883876028433),(2059,8855247895680609230900),(2065,626467784697234562638473871496),(2066,127558852419759),(2068,869292596161462434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c26581c1192d 0x24e43fc823913d2 0x1edc4f8875b0b9a 0x239c5668b4b1bba) (w 0x266c2f7863911c6 0x27bc2b1858d094e 0x5ac2488c0b181e 0x71c24a85c713ea)) (q (w 0x2e0c4098a508b8f 0x150424a85c71406 0x1e9c17e8f648b8f 0x171e2a085c71273) (w 0x171e2e38f6912f1 0x103c39786892005 0x129c4f784e11a06 0x3e4c4e64c0b87aa))) (q (q (w 0x27bc53d86b90dda 0x231c4568c0a981f 0x1a24802853b1cb6 0x3c2c4f885810a82) (w 0x34c42dd895b13ea 0x3fb423384e10e5e 0x27dc3d48762918f 0x13842b98c0f118e)) (q (w 0x19640e3858d094e 0x67478589f10aa6 0x16ec4ad8fed13ea 0x231e23385c71a62) (w 0x24e60ce89390ec5 0xe5464b810b0381 0x231c49c850109ba 0x19644fa895b0aa6)))) (q (q (q (w 0x3c2c7f685bb13e2 0x266c0e385c71a62 0x119c2a0858d094e 0xae403e822a8b8f) (w 0x78c20984e709c6 0x266c082810d089a 0x119c2e884490d4a 0x104e1ca8f3f0b8e)) (q (w 0x280c4f78bdf1c8d 0xf542028979076a 0x14d46fe850d0bce 0x27cc2b684ef1e8e) (w 0x2acc79f83950826 0x190c47288e315ee 0x15042c684a71336 0x28042ea86a50f1e))) (q (q (w 0x11244f889f50aa6 0x10162e384670ba2 0x104e1cc8bfb0309 0x266c79f82b706d6) (w 0x27a40c9897909c7 0x61c0d2894b034e 0x119c2e88585080a 0x27d42e385410baa)) (q (w 0x217c1fc44058f66 0x138453d885f9aae 0x2f4c0cc8c02918f 0x27f426385b512b6) (w 0x1e3c2c689ef0d66 0x37844a585c71402 0x27cc2778543080a 0x3ad41d04bfb93e2))))) (q (q (q (q (w 0x160c2c38db31e56 0x130426c8d31202e 0x119c17e89e917f6 0x1014616865d0cb6) (w 0x13045428d3097f7 0x7f46be84c69807 0x1acc33a89cd13fa 0x2fec60189ef0d72)) (q (w 0x1a942338405185a 0x131c2608c84880b 0x101423385b11a62 0x34c424a8f2a97f7) (w 0x27bc35c89cd08ce 0x32fc4714c0b94f6 0x231c50185e70c72 0x1ae44e68c0b0892))) (q (q (w 0x163425389ef14f6 0x27d42a486a508ce 0x101420f89f317f6 0x1e8433a8b8a8d73) (w 0x3caa463c6a5078a 0x1e8433a867d0e82 0x119c46386a5078a 0x302e20285c70d72)) (q (w 0x27a443782cf1405 0x2adc60584eb078a 0x252c0cf864311ca 0x129c4cd88c709ba) (w 0x171c35284670b1a 0x27cc5fd89f50a92 0x256c27d86b9083e 0x308a167c4050b72)))) (q (q (q (w 0x280c2f386290d16 0x273479c899b1002 0x190c4718acd0d5e 0x27cc4fa83c50a92) (w 0x252c0cf8a51083e 0xb3c4fb8ded09ba 0x163425385b912b6 0x27d42e38a010a82)) (q (w 0x67e35c840517f6 0x34c426188c71bd9 0x119c20286b9033e 0x15247ae419f8b8e) (w 0x130426289f51296 0x119c2c684a71a62 0x67c2e38a010f1e 0x150445f89f30f56))) (q (q (w 0x10160ce8762859f 0x16e44fa895b0a92 0x27cc3d582cf0b62 0x15042c684a7117e) (w 0x171c500819f0f1e 0x1ae633a872a859f 0x3cfa271c58509c5 0x27c406589f31606)) (q (w 0x1742167c19f059e 0x39ec34d48c78472 0x7ec63885250f0a 0x26dc1ca80d706d6) (w 0x1b461483b5022e 0x1254248894b0332 0x16c44ad8d311fc6 0x27c423386550b82)))))) (q (q (q (q (q (w 0x2f34492885b0196 0x27cc3d587b71246 0x1e3c4fe819f0216 0x27bc2b185c71402) (w 0x30c44254bfb859e 0x27a450187df06e6 0x3e0423d84951fc2 0x27d427084e9175a)) (q (w 0x248c55b88eb17f6 0x27cc3d587b71236 0x16344cd89eb0216 0x67c3c784670a82) (w 0x158c2e38a0113fa 0x27ca274c2cf13de 0x13847098449118e 0x119c2c684a713ea))) (q (q (w 0x171c500819f0f1e 0x25e416789ef0ac6 0x3cac4db44e989d2 0x280a463c4e9092a) (w 0xe8c63d831316ca 0x27cc4e68395056e 0x160c4f880cb05fe 0x231c69884e50b62)) (q (w 0x158c274865b0cba 0x28040cf84670b1a 0xb3e16789ef0b8e 0x14ec3db83d52021) (w 0x155c50189f30f4e 0x16044f88e2d0196 0x27bc4a585b10b06 0x195426c84df098e)))) (q (q (q (w 0x1e3c2a084a70cb6 0xb3c0cf85c71402 0x13a640b8e2c8747 0xed44e686bb1dc5) (w 0x103c6a586a10dc2 0x2adc5e68979107e 0x1d8c48d89230326 0x13a450187a70f6e)) (q (w 0x266c29d83d5072a 0x129c2b989ef0f1e 0x67c50085410b1a 0x16042c189f5059e) (w 0x171c23383a30ba2 0x1e9c2748a028b03 0x252c0d28763072a 0x17442c1858109ba))) (q (q (w 0x119c2a0858d094e 0x27d4167819f0f1e 0x16062e38a010746 0x16e4350c19d12b5) (w 0x12940d2894a918f 0x17bc4bc88c71a62 0x1d8c49188eb0c72 0x163425387a70f6e)) (q (w 0xb3c0cf878f08ce 0x171c50083a313ea 0x1b0c34d44a58b02 0xe54274877f1e7e) (w 0x280c38a85410922 0x29422c0c2cf094a 0x1604698858309d2 0x119c2a084a51406))))) (q (q (q (q (w 0x6844f444a5859e 0x16e42c1895b09d2 0x2f7c745894a8b03 0x160469885d70996) (w 0x23ac31c85e71406 0x1edc3b189791246 0x32c3d58e1313e2 0x129c4cd84a513e6)) (q (w 0x1e3c23385410b1a 0xe8c4fa82cf033e 0x27c2167c5c71402 0x154c4f989ef117e) (w 0x27d416785490aba 0x27ba167c5410746 0x16c469884c10ac6 0xe8e2b089f508ce))) (q (q (w 0xe8e1d1855b13e1 0x34d2252ca251019 0x129c2c0c7630326 0x1e3c1d1819f0b1a) (w 0x27dc3d485c71402 0x4fc39e48c7859e 0x1f544f486e31192 0xdbc3b58313144e)) (q (w 0x2f4c68f8f710a22 0x16c42da89f112b6 0x19742608d310aea 0x243c46389f50cb6) (w 0x246c4908af7156e 0x129c4f589fd0f6e 0x28043c784670b1a 0x27dc3d4819f0b8e)))) (q (q (q (w 0x27d209fc3a3059e 0x137426c894b1eba 0x1e3c2c684a7027e 0x1ea40cf85c71402) (w 0x4fe1d182cf13ee 0x25e426584e31a61 0x6940c9895b1296 0x119c2a08395033a)) (q (w 0x27dc3d48763030e 0x28043c7819f059e 0xe8c2c684a70b8e 0xf7c1ec8a8c89c7) (w 0x143c20a84f3118f 0x27c45e9806d0a22 0x4f4281894b0aea 0x195432e84df098e))) (q (q (w 0x2f3427189f50cb6 0x1edc48d892315ee 0x15042c684a713f2 0x67c2e38a010f1e) (w 0xe8c16789f70f52 0x1d7209ec13f13de 0x1ea41ea868d17a6 0xd5c1cf89e889c7)) (q (w 0x2d9455f8313144e 0xa2c2718db91406 0x347c7b888c90e7a 0x16d44f8895b155a) (w 0x129c4f585750b62 0x2bdc0cf878f0b1a 0x2b345a7891b156e 0xeec490890f1232))))))) (q (q (q (q (q (q (w 0x27bc1d1813d13fa 0xb3c4fb87a9027e 0x197432d85c71402 0x140e56087f489c7) (w 0x1cf41ab8b4d13d1 0x287c55f83130536 0x252c2818a0316ca 0x34c47f18597092a)) (q (w 0x129c32d865d09c6 0x67c23385410b1a 0x24844878919159a 0xe8c09e89fd0776) (w 0x27dc3d4813f13de 0xa6e2e38a01059e 0x11242e884f90a75 0x150414d84e11afe))) (q (q (w 0x171c09f813d08ce 0x19542c089f4827b 0x1e3c2c684a7027a 0x1ea40cf85c71402) (w 0x4f61d182cf13ee 0x4940d2884b1295 0x25e43ef8373030a 0x384c23d8497030e)) (q (w 0x16e44fa8d310ec6 0x129c4cd89eb0b82 0x27c423385410b1a 0x2adc09e89f30196) (w 0xe8c0cf87b71236 0x1ea42e38a010f1e 0x4fe4f482cf13ee 0x1ea43c7858d0809)))) (q (q (q (w 0xa6e4ad8a0113ee 0x16c424bce7f1a61 0xdb414d89f50cb6 0xb3c2e38467094e) (w 0x27cc06589f10746 0x4fc4f4819f027a 0x1f6424a8f74827f 0x17042d88a271a62)) (q (w 0x119c2a0858d0cb6 0x4f44f980cb13e2 0x67c3db891b156e 0x171c500878f0746) (w 0x4fc16789f70f52 0x16e41bf849689c7 0x209c709829b12f2 0x4fc1c184e313ea))) (q (q (w 0x119c2c684a70e5e 0xb3c2e38a010f1e 0x27cc06589f10746 0x3ffa09fc19f027a) (w 0x25e44a5895b0c4e 0x1d8c70981a90342 0x1e3c233858d094e 0xe8c16789f70f52)) (q (w 0x4f44f980cb13e2 0x280409f89fd033e 0x16c426341a98b8e 0x202c3a383a08537) (w 0x25e44f48373102e 0x1d8c70981a9030e 0x4fc4fe829b13ea 0x1e3c2a0858d094e))))) (q (q (q (q (w 0x27dc3d485c71402 0x32c4f883a3059e 0x4fe0cf813d13e6 0x1b8c39e82911e35) (w 0x287c68f894b053a 0xa6c4ad8fe313fa 0x3dfc4fa85c10b62 0x23ac487883f049a)) (q (w 0x248c4908ab7159a 0x2d943db891b1232 0x27c409f8a030f76 0xe8c09e89f30196) (w 0x67c16789f70f52 0x27ac2e38a010f1e 0x4f62c684a713f2 0x9446b1413f93fe))) (q (q (w 0x7ec7508a030452 0x27d20cfc99b197e 0x2db41b741a99632 0xa6e464868c8523) (w 0xb3e40e88c51af5 0x383409f8fa71a61 0x33e41678be10eae 0x1bb4352899b103a)) (q (w 0x29444ff81c70a02 0x187c698436f93fe 0x40c49343a38c32 0x138e40e8cf8892f) (w 0x14064ff899b14a2 0x2bc22a0c2fd13fd 0x4fc5204581804e 0x2f843ab8e0d1a62)))) (q (q (q (w 0x15044f4881d059e 0x266c37686c70a02 0x1e9c20242cf8f36 0x27d450185530b3a) (w 0x1fac1d4881f1026 0x27a44ff87c70fe6 0x280a280c13f094e 0x3c242cbcf13143e)) (q (w 0x1674490895b121e 0x1d8c3db85990b1e 0x27dc2a981a50f52 0x13044e2894b13ea) (w 0x34c423d8495098a 0xb3c4fe836f13d6 0x10ec32c89f1094e 0x1f4c4ff81c7027e))) (q (q (w 0x3d0c7ad83a88b8f 0x252c40987f30aa6 0x38cc3bf867513ea 0x171c28a84cd09a2) (w 0x27a43cd836f0a02 0x10ec32c89f1094e 0x14064ff81c7027e 0x256c4878f3b0b2d)) (q (w 0x16642c7859d1242 0x6943d487630f6e 0x252c4fa89f70aa6 0x125426284c1138a) (w 0xdbc4f58d3108f6 0x129c16789fd0f36 0x4fc21d865913e2 0x163e3e989ff038e)))))) (q (q (q (q (q (w 0x165e38089c5143d 0x2484566890f19ba 0x1e9c2f787b71232 0x3cec5cf8a0312f2) (w 0x1e6c1b7895b0752 0x27c42a9865913d2 0xb3c4fe81c70876 0xdbc20245c793fe)) (q (w 0x3a644fb440593fe 0x266c3d387a91406 0x167420245d193fe 0x19644f885530b8e) (w 0x17444ff81c70876 0x52a202c79b13d2 0x10144fa8569103e 0x4fc28084690b1e))) (q (q (w 0x27a44ff81c7094e 0x52c719837c8a03 0x27fc0e38569103e 0xe7c0d889788297) (w 0x1fec63f85ef06ae 0x1fbc3dc87c90ff2 0x18f21bec5d11336 0x16740ce81b12016)) (q (w 0x266c1be83a902f2 0xdf64ff855313d2 0x342c675829711fd 0x12f40d2873d0e6e) (w 0x165c1be894b052f 0x266c4f58f6f1406 0x23ac48c8acd0a02 0x1edc490890f1246)))) (q (q (q (w 0x27d42a982cf13fa 0x19641b789f10296 0x1f4c4ff81c70876 0x11ec3cd89e90ba2) (w 0xdbc4f5829686fb 0xb3c2cb89fd0aa6 0xa5e3e989ff038e 0x19fc08181091a9d)) (q (w 0x1e6c3f9877f0cfa 0x1ce456b8f8a8b1f 0x5e42c786e10df6 0x243c0e3899b0362) (w 0x17444ff87b71242 0xa4c4e646198f36 0x1b844fb87391606 0xea43f986470386))) (q (q (w 0x30243dc876906be 0x17bc68687f90ffe 0x342c675861912f2 0x100429589f913d6) (w 0x165c48c8acd169e 0x204c50182971296 0x2484487847b06fa 0x27f43db892311d6)) (q (w 0x19641b78553059e 0x52c4fa879b0ba2 0x71c21d89f113d2 0x18aa30cc50113fe) (w 0x1ffc6da81030212 0x1cdc39c86370516 0x25e4055858f0dc2 0x18640c3819302f2))))) (q (q (q (q (w 0x280c2cb82971296 0x34c423d837d1026 0x246456685011336 0x2484487892311d6) (w 0x154c16789fd0f6e 0xdbc4f8814b13ea 0x27fc0e3843b0cb2 0x5e63cd89e90ba2)) (q (w 0x26c0f7807f1691 0xd0c19887030d1e 0x27dc7d581dd1406 0x1a0440980350fe6) (w 0x11e43bf86710cea 0x1be428a83c11c66 0x27f43db8919169e 0x52c4fa8553059e))) (q (q (w 0x10ec32c836f13e2 0x1e6c2e889ff038e 0x17bc0c68dc086fb 0x165c05489790b1f) (w 0x204c1cb8a031c9e 0x27fc167836f038e 0x266c46282a50686 0x6c40548e4e8c33)) (q (w 0x3a646cf461f854a 0x30242ee85ef1406 0x186430f8979031a 0xd0c46283a90b3a) (w 0x1edc49188eb1336 0xdbc4f88553059e 0x27fc0e3843b0cb2 0xea63cd89e90ba2)))) (q (q (q (w 0xa4c4fb8b031399 0x34943b481c307ca 0x14ac2f787f91a1a 0x27e443b88a30802) (w 0x4bc4b5429393d6 0x2e7c0d88b511ba2 0xa2c14989790746 0x101439c84b3095a)) (q (w 0x280c37086fb0b2e 0x266c1d48add0fe6 0x243c48c8acd169e 0xb3c4fe87b71242) (w 0x19641b789f10aa6 0x1e6c4f485d10876 0x71c27f85750892 0x171a097c7c713fe))) (q (q (w 0x4bc4a584bd1eb6 0x27d42a9837d02f2 0x17444f886590296 0xdbc4ff81c70876) (w 0x27a416789fd0f36 0xdbc49c412f8a02 0x16ec4ad857f0b1a 0x16dc4f885530cb2)) (q (w 0x1a820a5c9ff025e 0x14320bcc12f0b76 0xa4e2a98b310b02 0xf944fb83ef0d71) (w 0x5ac67b86030b2e 0x10044ff81c70a56 0x228c22482cf06de 0x27ac4fc857510ee)))))))) (q (q (q (q (q (q (q (w 0xea64098efe86fb 0x5e43b7837d1811 0x2bdc5a788eb0526 0x246449184b3095a) (w 0x1edc0a589791236 0x280c3d385970b1e 0x27c432c85530752 0x16ec2db857f12b6)) (q (w 0x266c4fc85750f8e 0x27a41b78401038e 0xb3c4fe812f0b1a 0x2e744fb414b93fe) (w 0x19c433a8b4f159a 0x174c3db85151232 0x27ac28387910aa6 0xdbc200852b13f2))) (q (q (w 0x165c3d386310f36 0x12b425989ff038e 0x10ba0bcc2cf13fa 0x159c67e83c51ab6) (w 0x4e40bc89388527 0x154c32c858d06de 0x266c0e3829313e2 0x40c1a8417993fe)) (q (w 0x612081c07b00ea 0x2f40a8809115ae 0x40e0db80ab0206 0x25e42f781931b81) (w 0x11ec14b894b0206 0x5e44ad85cf1a62 0x248c47585970b1a 0x154c3db8921121e)))) (q (q (q (w 0x19641b787a713e2 0x27f44cd81c70526 0x1442081c9ff059e 0x1dac3e0850d0b02) (w 0x18e43fc84b3095a 0x2b3447581030bba 0x246c48c892315ee 0x27e43d385970f6e)) (q (w 0x27f42c6836f0802 0x27c42a98659059e 0x27fc4cd81c70526 0x6343d48df48207) (w 0x173c33a895b13ee 0x25e42ee8af50a2a 0x280c3e28cf70752 0x27c432c85530206))) (q (q (w 0x71c4cd814b0526 0x27a43cd836f13fe 0x27d2081c12f0a02 0x40e4f481030a12) (w 0x40e08186cb1e7d 0x1902097c8131edd 0x40a0a5c5ef0326 0x2f4c59841038a82)) (q (w 0xf1c218415192b6 0x1c6c30e8d2882f3 0xa5e35d89dc8527 0x18e2167c7110ff9) (w 0x2d721b7c5eb0952 0x2adc56687d51f66 0x2d9448d89190606 0x1e9c3dd87b7123e))))) (q (q (q (q (w 0x1c041ab8e1486fb 0x238c5668b5d1552 0x1afc0fe44058f4e 0x365450041fd8cea) (w 0x15744f981c70f56 0x19b409f8668895b 0x3945c3850c8a03 0x1d5c40b872c8a1b)) (q (w 0xd5c48f45158ea2 0x64c08489788aeb 0xbf446e89e88b03 0x2e142c7c9fd0d92) (w 0x16746a489f08b2f 0x6dc511895b18e2 0x88406281db1a9e 0x249c03c8ecf0056))) (q (q (w 0xae2c6899b020a 0x280440e8b1f0281 0x16344cd859d0b46 0xe642ba8a008b77) (w 0x256c0db864d192e 0x3cfc01581f30b76 0xae15e85611336 0x2aba2bac0ed1c0d)) (q (w 0x7ec4fb85f9003a 0x27e402189f103f2 0x16ee4f7858d0a62 0x2d8c79e8077155d) (w 0x16344f786cd0b76 0x23ac31e8f231da2 0x27c427684f71566 0x10c64e89191246)))) (q (q (q (w 0x1eac15c89f90f6e 0x266c56589f513fe 0x15d627e85748087 0x249c2ddc07d0c59) (w 0x29ea2e3c6a50aea 0x107c35285c71e3a 0x67e6f1819e8b8f 0x37b403b8b6314a1)) (q (w 0x27cc352819f14f6 0x3faa0cfc5c7083e 0x280a2e3c07707da 0xae43a88f190e36) (w 0x27dc6f686e10d16 0xf543b58c631576 0x25e43f885e91bfa 0x61c3c78395035a))) (q (q (w 0x107c4f987ab0d4a 0x4f42e585b91a62 0x2acc566819f0b1a 0x220427789f111c6) (w 0x27c209ec5611bfa 0x4f42c6859b0aea 0x16ec493810513e6 0x4f60818a010d4a)) (q (w 0x2d8c1c78f6b1bd9 0x27d409e80770452 0x1a940d689790376 0x166c2778dfc827b) (w 0x16343708aba833f 0x27c41e28e070cfa 0x41406489f3033e 0x1ddc3c087b90bde)))))) (q (q (q (q (q (w 0x205c1888f511406 0x9041668a930252 0x78c0ee89271446 0x19340fc81031402) (w 0x442094c99b03e6 0x3ce40a7877f1446 0x13f40768e071832 0x53e166864d078a)) (q (w 0x27c40cf810513e5 0x8ac03e8927029e 0x7ec6f682b90252 0x280409e81f903e6) (w 0x25e40c3899b0206 0x6ec4fa8561035a 0x7f417541298d4a 0x7ec4fe82b91c36))) (q (q (w 0x4a44f78a7b0d66 0x2d435287b50f66 0x27f209ec3951e7e 0x1edc02189231b16) (w 0x17a4500878f174e 0x15844f981c70f56 0x17742f78f8e8087 0xaf441085d8829f)) (q (w 0x183440c850085d7 0xe3e079887c8623 0x27fa2ddc19d1b99 0x16ec4ad45cf8472) (w 0x163472985cb0f1a 0x2b444c545bb8ac2 0x3cfc1ca878f0572 0x1c0c4738b4b0f6e)))) (q (q (q (w 0x64c6e0863d143e 0xe8c6988979093e 0x107c27c85610b76 0x16342ee89ff0f4e) (w 0x173c4fb857f027e 0x127e2de8d308747 0x15fc1d189f50c16 0x42608484968747)) (q (w 0xe8e27c83a31ba5 0x149424bc3d10fd9 0x13e44cd87b70f1a 0x165c4e645bb883e) (w 0x27bc4ad82ff033a 0x1e3c50083c50b9a 0x163a2cbc58d13fe 0x17344ad8939096e))) (q (q (w 0x16342b0841f1402 0x25e22c7c3c513de 0x1c045ae85ef0212 0x27fc15d86c90ea2) (w 0x9ac7be45cf93ea 0x21ec55f86e30bc2 0x173c4fe8a1f0dba 0x2d9441f86e1049a)) (q (w 0xdbc4e6894b0b1e 0x27dc4f782ff1062 0x27ac11c83c507a2 0x27fc2b0841f13f2) (w 0x165c09f858d076a 0x2b3448d8ab713ea 0x248c4758bcd1232 0x15842dd8921121e))))) (q (q (q (q (w 0x27fc3d383a313ea 0xdf2135c4f91ba6 0x17bc72a436f833a 0x13e41358de48747) (w 0x266c24b8ce484d7 0x34d2135c26b09f2 0x1edc49188eb0746 0x28042b087a70f1e)) (q (w 0x16342de85c913ea 0xdba24bc9ff083e 0x248c475863d034e 0x1e9c2b0878f0f6e) (w 0x70c18f836086df 0x1ff46d382751a3a 0xc7e45288950f76 0x25fa2c7c1bd1115))) (q (q (w 0x165e221843f09f2 0x28042ddc5a306dd 0x249c4ad8c6d0f3a 0x27d47f3810d071e) (w 0x27e424b80c90b2e 0x9ac4ff841f09f2 0x165e7dc8a1e892f 0x147c2c68dc10472)) (q (w 0x13e47e1803b0072 0x4e479f856104d6 0x16ec500879d033a 0x27e44ff841f1fce) (w 0x256c086838e8b77 0x401a2ddc26b0b76 0x182c69845cf8022 0x21a44a545d18c0a)))) (q (q (q (w 0x27bc3c7858f0f6e 0x2804019802d0922 0x414147853b04f6 0x62479f83950366) (w 0x107c27c85071336 0x4e42e780d713fe 0xec7a641b39a6a 0x27bc6ad84c11f86)) (q (w 0x266c69881b30ac6 0x174413589ff0f4e 0x4e424b85bb13ea 0x16ec4fa81391fb2) (w 0x256c72d838e8367 0x16ec4fa85d10366 0x6ce27c826b092e 0x8e41e881e30b2d))) (q (q (w 0x2d2c3db875b0ff2 0x14f447188e7159a 0x6cc4ff87a7083e 0x12dc01589fc84d7) (w 0xe540a583a3094e 0x2f0c500402b8bde 0x9ae473826b1696 0x41408689270056)) (q (w 0x107c2b389ef0a7a 0x17bc4ff8f3f0f4e 0x25e40d9856513ea 0x252c1358d508057) (w 0x249c4bc802b0bde 0x3cfc082810d0216 0x107c2b389ef0a7a 0x27fc2b289f50f4e))))))) (q (q (q (q (q (q (w 0x1e846a4402b8366 0x9ae32683988367 0x24c0bd82a90c99 0x5ee0d8899b071e) (w 0x2f9a147c78f1ee5 0xaa61528c7f0c9a 0x249c05d80310365 0x58432681230152)) (q (w 0x6ce1c7899b02d2 0xac50185650621 0x266c15481b28623 0x27d40c989790b02) (w 0x4220d9c1870622 0x64c4bc81b3011a 0x256c0c3831113ea 0x27d40d2894b033a))) (q (q (w 0x3e8a0d9c1870622 0xd9c6138f670c2e 0x2b7440987eb0682 0x168c500879d0f8a) (w 0x16340158a031336 0x1194272431192b6 0x35c79f8521112e 0x340c2b1806d17fa)) (q (w 0x12441ea899b13de 0x3672232c94b094e 0x136469884978f96 0x6f423284cd1806) (w 0x140472d86650922 0x159430688191372 0x107c0158a0309f2 0x3522232c1b313fe)))) (q (q (q (w 0x249c2c0c7a107a2 0x163e086838f020a 0xc422cbc8171a89 0x163423289f50b1e) (w 0x163e4078daa8623 0x202476682851705 0xa163ce880f0f8a 0x22d22ddcb231e91)) (q (w 0x16c424f45d98a72 0xdc23883d2893f 0x3184414828e806f 0x8ac3a1868088e3) (w 0x3abc364802d0076 0x13445d45e183be 0xbba2f5c0c9005a 0x9e230cc80d0f06))) (q (q (w 0x3bc213cc30704a6 0x68476b462b89a2 0x6e42e08eb68343 0x19561f98d188c5b) (w 0x79c33f826105c1 0x1e8c16286750cb7 0x19d40f38fbf0d7a 0x32459d465d8f46)) (q (w 0x19d4069878b061a 0x90235cc7a3058a 0xb1433a82010cb6 0x196e35c80170f46) (w 0x79c33f826105cd 0x335412047118f46 0x196c34e80c90e22 0xb1433a80170d72))))) (q (q (q (q (w 0x311c5108c3e8cb7 0x111a35cc7a303d6 0x3fec34f872b0406 0x196c16286750d72) (w 0x23841c289168e57 0x22ec47888bd11b2 0x9042828cda870b 0x2884378844905ce)) (q (w 0x7ac623867f07f2 0xe1239bc7a30012 0xe123a3c00d0026 0x19d435c8ffb1a32) (w 0xe1632d8747058a 0x1d1e10180590d3d 0x242c4df478d8cea 0x19f23d9c1cb03a2))) (q (q (w 0x1cac3c686ed075a 0xb1433a87b30d72 0xe143dac65b0f46 0x22dc17d8b3e8f83) (w 0x80c35c82fb917a 0x1f041ea869f1d82 0x1f0632d82c50cea 0x197446c8a231fa1)) (q (w 0xb1435c865b12ae 0x166c584465d8cea 0x245c4be80d70bf6 0x22ec4788b3f11c2) (w 0x1a7c61d82031676 0x1e8c3958ffb1ac2 0x19d416286b90cb6 0x3b123efc7b50cba)))) (q (q (q (w 0x26c42fd8aa1031a 0x270c6c78e851356 0x1f7c4e58975135e 0x1e8c3da87c10cba) (w 0x166c6538b08831b 0x15140638f910bce 0x113459f88e1122e 0x111c45d844111e2)) (q (w 0xdac7e88f1f0d72 0x1e8c16286750706 0x80c17d40c78cb6 0x1ae47fd869f1d82) (w 0x31c32d82c50cea 0xf5454e42fb831a 0x31c3e9838505f6 0x1ecc4e340c7831a))) (q (q (w 0x90444f858885f7 0xb146d6872b171e 0x19d44ce83750f46 0xe1435c8a6c870b) (w 0x19d40c680c705f6 0x902063c65b058a 0x1c4417386ff066a 0x1a0c33f8a21079e)) (q (w 0xebc0f58c470e6e 0x1a6c0eb81cd0406 0x1e8c16286750d3a 0x2e3c088418d8cb6) (w 0x1f14391837701aa 0x19d44ce87b51e0e 0x3560c687a3058a 0x7ac6a7865507a5)))))) (q (q (q (q (q (w 0x110c37f8b8b0cfe 0x19d45e4878b0a0a 0x35432d87a3058a 0xeb206ac18d0e2a) (w 0x1a0c01d8a210caa 0xb1433a81e70e22 0x31a088c65b0f46 0x1e345cc80c7936e)) (q (w 0x3540c687010cb6 0xb1433a86b90222 0xebc62383f881ab 0x804392869f00b2) (w 0x63432d867501aa 0x107411280c681ab 0x1a0c33f87150e86 0x7444df8a9d150e))) (q (q (w 0x1c0406a81cb039a 0x31e3d18675031a 0x7444df8c8d150d 0x63638b8ef481ab) (w 0x75e3418bff0759 0x75c0f58ec11a6d 0x196c0c6869f0406 0x31c06a86750f46)) (q (w 0xebc0f581d6831b 0x19d434e869b0406 0x31c06a865b0f46 0xe161a888ec85f7) (w 0xf4e3d181d703d6 0x35432d86750e8e 0x2e6469b4505818e 0x14140c68655188e)))) (q (q (q (w 0x19d406380d505f6 0x7ac69b40c78cb6 0x196c0eb81e101ab 0x22da0c6c7a30cea) (w 0x1d0c4e182ff0446 0x7444df8ae50d3a 0x63400681cb039a 0x34620c6c6750cb6)) (q (w 0x1c5c37f41d787ee 0xb9c33f800f066a 0xeb401d8d4f079e 0x1a0a17dc7a30cea) (w 0x9043e782fb01aa 0x1a6c54e82010222 0x1e8c162869f1d82 0x31c0eb818d0cb6))) (q (q (w 0x1f8c37f40d58cea 0x9043c5820117c6 0xb9c00787cf09fe 0x1a0c33f8a21079e) (w 0xb1408883af03d6 0x75c0c6865b0f46 0x3541fa83ef0cea 0xd5472f4111818e)) (q (w 0xfbc088800d0396 0x31c0eb818d01aa 0x26fa063c7a30cea 0x4141d740d583a2) (w 0x278417f8a8e8223 0x31c35f86bb031b 0xbee27f8bb28403 0x7ac00783cf16b5))))) (q (q (q (q (w 0x4141a843558f46 0xb1433a82fb06aa 0x8041fa83f70f46 0x41425a8ffa8403) (w 0x31c35d80d5058a 0x31c34b8c6685f7 0x7ac1e7868486ab 0x25c13243cf8f46)) (q (w 0x3fec61d81e70dfa 0xda45118389020a 0x98463a40978f46 0x3fec61e8bc1079e) (w 0xbec1aa8097020a 0x3543d182c50cea 0x25e10080c70d76 0x2f0401d8e890d09))) (q (q (w 0x4147fd81eb187e 0x3543d182c50cea 0x80404b80c70d76 0x1641b5810e812f) (w 0x2952100c2c505de 0x1afc4ea82fb85fe 0xbfc5324355818e 0xddc3e8834913ae)) (q (w 0xc3c06a82c5174a 0x2f0401d8c1a861f 0x8041d781eb01e2 0x37243c5830f0192) (w 0xbbc02c83f90892 0x1af43d182c50cea 0x1aec06a86970d7e 0x25e1aa8097018e)))) (q (q (q (w 0x2c9c17783691875 0x26b2100c2c50402 0xc3e06386bf09d6 0xc3c50c82ff139d) (w 0x1afc3d18201061f 0x31c35d80d50d2e 0x11cc0074201812e 0x1e8c2c08c130b06)) (q (w 0x13e446f878b0222 0x25c10083f707ea 0x3543d182c50cea 0x28f204bc0c70d76) (w 0x45453285510ac6 0xcb41918c3a8403 0x1e8c1628b3b174a 0x25c06386bb01aa))) (q (q (w 0x1e8c0f38ed286ab 0x288c61d8bea8713 0xbe450c43cf8f46 0x3f4466a83ce87ef) (w 0x31c35d80d5058a 0x25c33a82030d46 0x30ec19c83228407 0x3241c28bc1065a)) (q (w 0x1e8c16283550406 0x25c06386bb01aa 0x3ac0788384812f 0x31c35f830e8407) (w 0xddc7704097812e 0xc3e497867c818f 0x27c44ff80cb13e5 0xc3e3d0830e8647))))))))) (q (q (q (q (q (q (q (q (w 0xd5652a834914c9 0x28044f8886112b5 0x13ae02c838487f3 0x149428f85b90b9d) (w 0x8ec3e8450589f6 0xc0c426458991e6 0x10fc22186248607 0x74464689be8c4b)) (q (w 0xc743d2899a8cb7 0x1ab47c3431d9baa 0xbf44cf465d83a2 0x1a6e3d08c648d2f) (w 0x3c4440c860d1f79 0x1f52351ced906da 0x10f408b8d590616 0x17d40b6835f06ba))) (q (q (w 0x1b7455f8a810bfa 0x2b3448d8ab70f76 0xc2e4918bcd1232 0x143a388c7a71b25) (w 0x1744335450d8a1a 0x280440f823d0df2 0x36c072882d1b86 0x16344f589f917a6)) (q (w 0x414086835081cb 0x144c5c3801d047b 0x141c19181bd01ca 0x27e43c8850d13ea) (w 0x28041dd891b15ee 0x323c4e683950266 0xf7c3d485570d66 0x100c25884a707b2)))) (q (q (q (w 0x12ec4a584b713ea 0xe542848a0081cb 0x2e1a201c5570776 0x44c289850f0b4a) (w 0x246c57b841700d2 0x17fa089c923179a 0x280c38186dd0616 0x14444ad8595068a)) (q (w 0x27ac4fc899b1896 0x2bdc492885b13ea 0xc2e48c8acd1236 0x2afc5b286e51aa9) (w 0x2a344478a031eda 0x36c2858007068a 0x2e1c1858bd301c2 0x44c20383b70772))) (q (q (w 0x266c1ef83d901ca 0x155c3c889eb13f2 0x2adc1c186b30196 0x100c48c8acd1236) (w 0x26dc0998a010f52 0x395c406400793ea 0x272206dc7b90ed2 0x2adc22b883f08b2)) (q (w 0x1edc4918bcd1236 0x369a072c78f0f4e 0x268a089ce1d04ea 0x612099c5b10b7a) (w 0x7447c3430b824a 0x100e3c88e8083a3 0x3932203c8131d1d 0x1afc2d34417902e))))) (q (q (q (q (w 0x93e12784628a17 0x2c9a227c44f01a9 0x72c7db44638f4a 0xe3e07a838e8397) (w 0x2652286c3391f2d 0x15ac586451381ee 0x161e3e585868b4f 0x4b22e8c79713bd)) (q (w 0x13fc735412d86ca 0xf3e1b483ce86cb 0x50238bc81d1af5 0x20745924141903a) (w 0x1bae36886ea8e57 0x399a39bc0f31f59 0x9e463947438d52 0x140e30e85028e8f))) (q (q (w 0x1d32181c6d10605 0x2074699474d8d8e 0x1ece40e88f68f1b 0x3d5a3dac53f14c1) (w 0x6dc15443d787ae 0xe9e1d38a068553 0x38f23e0c6a91291 0x8b414647cf8f2e)) (q (w 0xa363d78912845b 0x10923efc7b115cd 0x62c667442580de 0x10de3d784368317) (w 0xff2116c22d0529 0x350418f4295881a 0x32c40668df2863f 0x32e43d182df05c2)))) (q (q (q (w 0x2c54111822b009e 0x26dc0f086a51ada 0x16a46228860819b 0xa8c61242e18806) (w 0x321c18982e11746 0x286c3dd80971a2a 0x78406586a50692 0xff422780cc87fb)) (q (w 0xbf44db80cb0d4a 0xb863dd82e0819b 0x17843bf8f391e91 0x321c61f86b90076) (w 0x4040838b7b117a 0x267c352861506fe 0x28d475743fd858a 0x103616282ef03f2))) (q (q (w 0x3e322f0c2531a29 0x284440a86ad0de2 0x17841118c33190e 0xff4206837703b2) (w 0x284352899f143a 0x113c57543fd936e 0x141c29580cd07fa 0xbf44db80cb0d4a)) (q (w 0x3a4c7ee8d30819b 0x29ec6f68c2d0572 0x3f221fec8190d4a 0x2acc1fe836d1c22) (w 0x20641fc85871182 0x1eac17b8a031742 0x150c1a480cb0a0e 0x2c21fec0cd136e)))))) (q (q (q (q (q (w 0x32c35280cd05ee 0x3c644bc440d87fa 0xc4c5598acd0e7e 0x256c1fc82e11182) (w 0x141c36a82f71402 0x113c06685430692 0xff44db80cb0d4a 0x150e1668fc887f3)) (q (w 0x387c6d9804d075e 0xfe41c888210452 0x7ec5808f2b0e02 0x1a94227840d0cea) (w 0xff43fb89b70196 0x33617e80cd1f36 0x35c21c8ca231f91 0xddc63b43f98782))) (q (q (w 0x10362f887de87fb 0x2cca2f0c2bb1091 0xdda35cc6f1055e 0x34ea34bc36d0d2e) (w 0x19744d3473f9bbe 0x1f7e00783848cbb 0xa3a3f1c1270246 0x1ebc47e4245848a)) (q (w 0x3d223f7c54b0bce 0x1fd611a823b0e52 0x286450580cd1419 0x18ae049862a8ff3) (w 0x39ca3ffc60d1cb5 0x39f463e481f81da 0x137c6c848298c1e 0x12142438b5c9063)))) (q (q (q (w 0x212e22e891c9093 0x1206240847f16b9 0x78c1e88f210d05 0xc1412043d18f42) (w 0x8da426c7870596 0x17a46f74237856e 0x1eac2a484bd032a 0x21a656686dc90c3)) (q (w 0x21f613782750d25 0x297a304c6091d2d 0x1704710488b9d4e 0x13ec2d88b18911f) (w 0x35b458a8222912b 0x2bac500489783c2 0xbf417b80851436 0x2a5444fc9c705fe))) (q (q (w 0x22de6d98f6a9147 0x129246ec3c11d91 0xafa252c7cb024e 0xe7412982871156) (w 0x2022143c36d0742 0x30215fc7cb0c36 0xf1476d439d88ea 0x22ae3d086751d8e)) (q (w 0x23861e08f9f0cf9 0x22c2476c7771b11 0x13cc54648b18ef6 0x23c6287851109e2) (w 0x1d7c3ac85e70a65 0x23ce4c1863c8eb3 0x7220a2c3410289 0x1ee478041c983f6))))) (q (q (q (q (w 0x10f46548c5a8683 0x152c4a885e50bbe 0x1df63be884c91ef 0x18f45b2813b06f9) (w 0x23ac5a585910afa 0x4ee2f385491246 0x26ca2a4c5e70225 0x15f64f7810d071e)) (q (w 0x4241858c7f1b69 0x18841b98d310156 0x4fc2e585b91296 0x64c0d981a512f2) (w 0xac501899b030e 0x18846ff863c8213 0x4244ad41b38bba 0x2f643ea4109833a))) (q (q (w 0x1ea43db891b156e 0x165c40489f70f72 0x27ac4fc85e306da 0x205c4ff878f0ac2) (w 0x266c4fe88010486 0xdcc0d883a08487 0x205c15e824312f2 0x12bc25c89fd1296)) (q (w 0x280c0d9841f170a 0x190c31e847f0056 0x27fc2b083110212 0x3f0c01c86848b2f) (w 0x15f44d983c50ce2 0x2f6439983e50f42 0x1b8422c88b51142 0x27e43ec87d5049a)))) (q (q (q (w 0x1e3c20f852b13d6 0x36a1f2c7a913de 0x25e42f183e506da 0x246455b8b4f0216) (w 0xf543d487b71236 0x159c45f853b13ee 0x190c23f859713de 0xc442b081b30c7a)) (q (w 0xac501841f09f2 0x4264ff878f0212 0x1edc11c87a913ed 0x1e3c08488e71696) (w 0x4264ff841f0ac2 0x185c7858fa30fd5 0x38d44cd83a91ede 0x204c3e28507163e))) (q (q (w 0x424500802b1406 0x28bc2f690008213 0x2adc47587d90cf6 0x190a0d9c91b1246) (w 0x1eda11cc4bd032a 0xc464fb8ded0f52 0x61461880530d0d 0x280c0928373035a)) (q (w 0x17a42f3895b12f2 0x3b9c32085a30bba 0x15844a584bd034a 0x27fc0e38a0113e6) (w 0x14c15b8f3e80a7 0x3cfa029c92311d6 0x14e4cd8053162a 0xf963d8876f0a59))))))) (q (q (q (q (q (q (w 0x376c48c8ab3168d 0x1e3c20fc7a90ac6 0x14b629581c71402 0x21dc29c84af0829) (w 0x14b41f28903120a 0x27e42f385e50bbe 0x2d3c1ed86ad13d6 0x2acc77e8923179a)) (q (w 0x1ea42b18ddb1232 0x14ac0e38a010f1e 0x376c48c8ab316c2 0x1e3c1ed85630f52) (w 0xf9629581c71402 0x34c2296c7af1485 0x183430883230b4e 0x3344403880b0f02))) (q (q (w 0x15f61b688190b0e 0x38e21e6c3cd0a41 0x1dec445459799aa 0x65c2f78baa8d0f) (w 0xbc5b9419786b6 0x249a3bdc7851c82 0x1ccc147454d8a9a 0x1e9c314831f059e)) (q (w 0x167c2c885e70f76 0x3b7403e8926851f 0x3f2408381c90f0e 0x14ac3db8f3f0d4a) (w 0x27fc0fb8a010f1e 0x2424498828e9117 0x23ac3208d4d114a 0x24644918b4b159a)))) (q (q (q (w 0x27e44bc81011116 0x1eec3d3868913d6 0x167c2c885e713fe 0x11f2147c1f71402) (w 0xb3c0b984b7008e 0x217445089090242 0x52c21e88b5114a 0x23ac67687f11a9a)) (q (w 0x248c4338ab3159a 0x4862f389251232 0x1e1c1668cbd021d 0x3cfc3528fc90392) (w 0x5ac1ae81210f6e 0x1e9c3448357051e 0x1eec3c785510a56 0x27ac4ff82fd13d2))) (q (q (w 0x168c2cf859113f2 0xf9a090c1f71402 0x1fc424180470812 0xdac147404782ee) (w 0x23ac320804712f2 0x24f449f886716ee 0x4843fe891f1282 0x1e9c34485910b3e)) (q (w 0x27a42f387bb0aa2 0x27fc0fb8a0105fa 0x101479f404793f2 0x11c1b7863d0d4a) (w 0x7dc500855113f2 0x3cfa023c5e713fe 0x4861b5888b0a86 0x1e3c41f83030fb1))))) (q (q (q (q (w 0x26f41cf414b8f76 0x266c39780531046 0x1c041b586310a56 0x280448c8acd0c52) (w 0x14c2029ca0303ee 0x167c0298b751092 0x152470e814b0b22 0x2adc5598acd0c52)) (q (w 0x25e4090891b1232 0x6740c9894b12b6 0x27a40238187034a 0x27ac4fc85e705fa) (w 0x28042a887a70d12 0x11e50189ff03ee 0x19d41c88be31099 0xe547d281dd0f42))) (q (q (w 0x7ec36189ff1336 0x27f44ff80cd13e2 0x3b72029c9f5136e 0x19d435f88b7197a) (w 0x70a090c72f0a56 0x99c0728b2f06b2 0x3cac5898b2d0e02 0x27e409089e91796)) (q (w 0x1cbc3dd878f13d6 0x246c55b86b30802 0xeec48c8155159a 0x14c0fb8a010f4e) (w 0x27fc2a88a03008e 0x39602389f5136e 0x10fc2d38eb91c81 0x3b1c1e286bd1716)))) (q (q (q (w 0x15ac39787a10cea 0x162461789268243 0x142c76088950caa 0x1b143d086751e56) (w 0x1cbc07289ef0242 0x27d406689f100a6 0x11e4ff81f7008e 0x1532029cb0313e5)) (q (w 0x27a42848c71020a 0x1afc6d981fd0a82 0x196438889f50cea 0x14c4f789fd03f6) (w 0x280c02389f30056 0x11c4f98d3513fe 0x3cf4086892680a7 0x1b0c0fd82b9020a))) (q (q (w 0x11c4f98053072a 0x213a023cf3f13fe 0x95c21180830062 0x7741118181055a) (w 0x3b0435f80591ac6 0x11e023899b03f6 0x326a029c8190b0d 0x2f2441a40e58b46)) (q (w 0x11c79f41218482 0x19f42398b8a808f 0x5de3e2882682ab 0x7747e0803704c9) (w 0x376a01bc6f11e72 0x6063c887a90aae 0xc420fec0a5124d 0x1e3c2b0862915b6)))))) (q (q (q (q (q (w 0x27ca147ca1f13fe 0xd661ea89ed1372 0x167c31c84590fa9 0xe5627e8e068723) (w 0x2d8c026838f021e 0x288c1cc864d03e6 0x266c15c83c51e72 0x27bc0b5854113d2)) (q (w 0x1e3c02389f7128e 0x27fc29581c71402 0x2e2403f8ff0873f 0xc4443089191296) (w 0x3cfc1cf89fd1bda 0x16343d4819f13e2 0x15840c98641094e 0x11c4fb894713de))) (q (q (w 0x168c4ad878f0bd2 0x14ac0e38a011102 0x4a4021439f93fe 0x256c1cf81b71296) (w 0x22044a385a313de 0x27dc3d48f3f0326 0x17a42a089e9008e 0x14ac0e38a010f1e)) (q (w 0x4f40e0404393fe 0x2f42094c94b13fe 0x3204501413d89ba 0x4f43148129073f) (w 0x1fc44f883d50d16 0x27bc35789cd033e 0x2d2c1888ddb0f6e 0x238c4738ab3159a)))) (q (q (q (w 0x71c500878f0086 0x11c4fb87a90a56 0x1584318854113d2 0x2eaa021c16b13fe) (w 0x1eec2f78d790cae 0xae4640859b1406 0x37b408189cd1402 0x27dc3d48a7b0d5e)) (q (w 0x19644f88561008e 0x27a402189f30212 0x27ba09ec9ff0a82 0x28040a781031da2) (w 0xeee4ff85610a82 0x27f42f7839f1399 0x166c11c863d191e 0x1edc49188eb0776))) (q (q (w 0x27dc3d48195027a 0x19644f88561008e 0x27a402189f30212 0x257a0cac9ff0a82) (w 0x9a4013867b10f6 0xa4455b890f0e0e 0x248441b8dbf0366 0x37b418883131236)) (q (w 0xadc6408d1713fa 0x18c402389f713d6 0x252c4ff86590ac2 0x27c42cd87d3032a) (w 0x177402189f30212 0x280c1b685e30bda 0x3cfc2a089e90bde 0x27fc2b08e54804f))))) (q (q (q (q (w 0x27cc08489f10b36 0x9c2a089e90086 0x1edc0c9813c804f 0x158402389f70f52) (w 0x10c4f981090cb2 0x4f64ff854113d2 0x64c6e78c9713f9 0x28040a7810313de)) (q (w 0x4f449188eb004e 0x11c4fb87a91336 0x10c4f981090cb2 0x9e4ff854113d2) (w 0x27bc4738b4b1bb5 0x28040a781030c7a 0x158402389f70f52 0x10c4f981090cb2))) (q (q (w 0x61c4ff854113d2 0x7cc28a413d804e 0x2f6426e82a108f6 0xaf44f78f3f0d4a) (w 0x1edc126845f0e5e 0x1f6469383111bb6 0x1b8457b8ab71696 0x2394473876b09e2)) (q (w 0x27e431e8af916de 0x11c4fb87a913d6 0x61c4ff86590ac2 0x256c2ce813d17a6) (w 0x4244f88027036e 0x15044f4804313e6 0x13743528162829f 0x1edc15e88171002)))) (q (q (q (w 0x27dc3d4899b0622 0x15044f489ff008e 0x1a9c399864682c7 0x1dbc22a87d5097e) (w 0x23ac0a886430ed6 0x248c57b8ab7169e 0x27bc0b1891b1232 0x27dc3d489eb13f2)) (q (w 0x27fc32c8561008e 0x256c2ce813d030e 0x27c4013894b036e 0x27a402189f30212) (w 0x178c2f685dd0a82 0x90a0a8c5ef1406 0x1ab43b184b7095e 0x17b42f78a0302a2))) (q (q (w 0x11c4fb87a90bba 0x61c4ff86590ac2 0x6dc4ad859d027a 0x4244f880271296) (w 0x15044f4804313e6 0x1eda09ec94b029e 0x11c4fb87a90252 0x19640b585610c62)) (q (w 0x27a402189f30212 0x2d401389ff0a82 0x2d547b040b5827a 0x280c3668129902e) (w 0x17bc4fe89cd13de 0x323c25384b90bba 0x166c321863d0472 0x2d449188eb0776)))))))) (q (q (q (w 0x27c40138187027a 0x27a402189f30212 0x9e4ff85610a82 0x4a450140439a6a) (w 0x177402189f30bce 0x61c32184a70c7a 0x168c77389fd0ac2 0x6b44ad81031402)) (q (w 0x9c4bc81b11296 0x248c475854113d2 0x3b9c4fe86c713fe 0x27fc0818a010b46) (w 0x6c44a5892311d6 0x9c4bc81ad12b6 0x27c205ac54113d2 0x12b432181090b3a))) (q (w 0x2d44f78a7b0972 0x6c40d6894b12b6 0x15044f48047030e 0x9c4bc89ff0ac2) (w 0x5ac92311d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,32071276531655398196408467116807217204),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,98962556485663),(21,968391029953650740),(27,633898146196736181812334010537),(33,118209580376116),(34,342312608973602825),(35,15503622196),(40,8560262142083443753095),(41,140202833830081),(42,113260906135695),(66,1376296),(75,1892533),(80,1843241),(81,14942214005765513011206),(87,4686035992510107975709),(88,574473699764948415592690016308),(89,131402243891334),(90,1697956026370498612),(92,124825649627337670391423046),(99,1148520720860758178),(101,66527433515093),(102,123703179010133),(103,9408979020801700765858),(106,1966243),(109,7261734054629726861080875672330310),(110,15237379929192672763923),(114,12987070831177165832221),(116,1085494517682479270),(126,116560313417877),(127,1144037465621446814),(129,139101711269940),(132,7933059324530689581108),(136,968383332164354180),(137,115457101809206639326847023),(138,13422501975),(144,77078024029469556333707426),(149,9224371956933029240979),(150,9334921798841399500947),(151,1148557007093506210),(153,1013431426489106552),(155,544759509646406076895413289100),(157,4203863354137060191854404140725752395200987188),(159,121510062096436),(160,76473561187221734990135458),(162,77380661434358718149410989),(165,63140905975324750946952262498361131036),(166,12684894363),(170,76171329727821077353832644),(178,172884213733436579276844224388776767881247),(183,38387564200847579227545673),(187,9482775009796506255552),(188,65289853509024612403445893),(189,22016355244870239174985716571228926203603564150836),(191,68007944125088694094856325),(192,1693419987257696329),(197,386578382959305066761281567924922548912145),(198,16107503728),(203,314473646569853337156956200991),(207,4612217496515570737183),(208,309521886338924840862033125405),(212,66498779337646439624605748),(213,515043811359123902082040602744),(225,262470492037476332793191841836),(226,1315075283132653572),(227,1139528365549494324),(228,1044962120096358536),(229,896314743211597958),(232,10939777126),(234,477902285560816616055923515547),(235,1044962122311327879),(242,58337607564905675761123487),(246,810742502202318980),(248,1324083581899038726),(251,139103724535895),(254,54407528604879022285946932),(256,14362935385),(257,1080963426908545158),(258,1035923583082487942),(260,77379554359460933129224351),(262,116558702747783),(263,1035932380047982760),(264,38387564200843729929895953),(265,35062649212482430412857364),(267,12618577314011329257554),(268,1062957276078612647),(278,152464114477142015958780081212701322723377),(279,1769972931565568044),(281,117110136397852),(283,8560194579840548241553),(284,106389641527147773028458513),(286,14429487217),(288,102266259734690),(290,114852638899400974946148397),(291,963874785808597141),(295,1207024624592855044),(309,58337681351883070110957725),(312,13577312602188096593959),(316,105016045478050),(317,1013428127752904905),(319,103366241173637),(322,77078356138423477673304226),(323,77380661375783883769118864),(324,8560302678328783478946),(326,1022608598670405184976264560727),(327,594280738733010265543226875956),(328,309521583664725558138837106708),(329,1148557009375387855),(330,77077507516126396958646406),(331,132506655056079),(333,3991994022591623291395634858234270115495886892),(334,14093884496544566927454),(340,544751954487240799467821211788),(346,77380587593332631719485585),(351,1153061707037786271),(353,77380587377136757714043042),(355,1157564208629350464),(359,7748786679091591310113873104453710),(366,115465033918161135642280023),(367,103366241058964),(368,38388007003766293057208349),(372,7416460411876467294344),(373,8892402629996791210129),(378,990910679572783237),(381,14227767337),(385,32945590051500394952376348),(386,1099010815397568681),(389,67102393593621030745907342),(391,8707908162163903733966),(392,931003453578095832842183049268),(394,14905446626656480772125),(398,959356339216719933),(399,519972560685220440430326427030716512968734),(401,963886880570277940),(405,14130714927699797540944),(409,851279847053607069),(411,633901773675301922482066571421),(415,1085495618804056136),(416,1153061707238858875),(418,9408852893622244491421),(420,16979255381),(423,1135012671898681500),(424,80273342496881),(426,139102583947384),(428,569520428339941994755588153396),(434,1013430327178879111),(435,1148524020670759074),(439,2576175541247500710423878523650100),(442,105014904504479),(443,140200551743650),(444,1148522919883980959),(446,1416267481397081496954849837269010550702374940),(448,1148555357825917087),(450,131951194325124),(452,1017926228882399405),(454,1013431426489106595),(455,959353042293014580),(456,7708187196958725059795520710180941),(458,990909029499961491),(462,66800826302577616448790670),(465,12987079838376689074207),(466,2804229396311381688324),(467,983027758704023977209119711236),(468,9408979025751449280674),(469,26643054691),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(478,1459212463857246212),(486,8117540287063461625989),(487,106115691356322),(488,8560280159228584427653),(489,594281344893407867997734977670),(491,3579064714900919623712),(494,348489191385925354324619846342153684394153),(498,445694988281314838100931321908),(507,12885884969),(508,1099010815733375177),(509,1035941177416278150),(510,9445881516150320627874),(511,1035945575865442438),(513,7852449877),(515,140204712779969),(517,77078060986019097074999465),(518,945889557857553510131424755799),(521,36889991858555333887445759131617804433),(523,1148550410023739551),(524,77380144848956864553672879),(525,544758000333999643855835906182),(527,4464634540025174442057),(529,1062960026334036105),(530,1022569908321504767206524207113),(539,124830114018639879542079575),(541,120960709206217),(542,15053020595190753755202),(544,923326993851793540),(546,16175145185),(547,932334193106534532),(549,13577312605488242360365),(550,986377388634980484),(551,127556302217379),(552,114852565098911131306205244),(555,99135754550050072937701446),(560,703177750449056501326776868884),(561,117110606307475),(562,68010194889106354106433588),(566,13422501973),(568,517290346122608089675902635343712416006247),(576,14093884498194371059791),(580,38388006895682650913808404),(581,53199193144132843315757192),(582,2535593389368158013299577647177748),(583,9445881505702007373986),(587,77380661375804228358594766),(590,9445746393866841956512),(591,8302030245798761365556),(592,14966702223),(594,5172608729671458909241187981582493),(597,314470925970209835031416348680),(602,99517748977797),(607,2271892346101135253292025345753104),(611,8892344073304956895284),(625,1139543209829343394),(628,9408965510005369061569),(629,131954751193220),(640,77379554490087313092378676),(641,77380661366789332052598982),(642,73752555643291295095881863),(644,16980385985),(646,9002880402216092803241),(647,12544200349672429617172),(649,127557644492933),(651,2352999702199755993894608833871892),(653,9408852905719020175553),(656,990910679573102740),(659,631418941461512557183219908808),(660,9261364524272049627284),(662,945889557857643573877366472783),(664,1540282755513507910),(667,9445872508950931841197),(668,1787969188669833225),(672,12080128052),(698,990909029500035219),(700,2292184664666116030829683314130976),(702,631421359423751173443800596532),(704,990910129816895621),(707,1153061707440677057),(711,1148557009375371469),(715,1076486767530885288),(726,2150173130585465956269840052797468),(727,869298644079419554),(733,77078245457959033133957282),(739,7859249837935705792647),(743,98966516703367),(744,1711436585125765173),(746,1135030266232471708),(748,262470492037476336642019180553),(749,108203399286036679835312166),(752,596749970716030616178789703825),(757,116558232887380),(761,12618104421207048380447),(764,262474421489161483201370275844),(767,2150173131189928875084353894891550),(768,2555846082366163931527589801771038),(769,2555846082063747991168796903096350),(772,77379554476576516424859807),(780,1148548761762906278),(783,515044718680813029445344657553),(786,1144037465621446861),(787,1148538315798208669),(788,14093884498193632993367),(789,61964864567030738534408327),(790,9445746392766927315089),(799,14056855885013754445856),(802,292188911588520834529724375060),(806,869298643609600157),(809,1067449880052809864),(810,1044962122311213191),(812,116560313131125),(813,14295834787),(814,900809544128471145),(817,77380255335743431277617314),(825,138554573168781),(828,15638208713),(829,1711436585126035516),(832,129757942939812),(835,74055192953587822306640072),(842,108205022599515166208704582),(843,140200551743609),(844,9408924951217087725728),(845,1126026914731540658),(848,810733701343641633),(849,631421963886724038300869738665),(858,1148557009375109240),(860,77380144830938617283453097),(874,9445746381769663594653),(875,309521886043736398337828888605),(876,14093884496543895789647),(877,124826276857169123925016614),(878,14093884498193834369118),(879,108203214755541699262930991),(884,292183169190877666690479087648),(885,4575283464424686731308),(895,1135039063399170220),(900,2576175539736601658792478325252116),(902,9335043411426850447508),(903,21104030009139818081447655068085469228),(905,13503584177088541343790),(907,9335137979321101549730),(915,1126006022332702874),(916,1080995317645164718),(917,76473450380641657678979229),(918,1144045712428351662),(920,1144006670839177256),(922,1098984424098644141),(923,7859051652060552429701),(925,13577871053491706396720),(927,631422266376505427030502285474),(929,108203546837467422681391177),(931,77380144830929270763659426),(934,77078356138417978839834786),(940,12618144967897949864023),(942,36573843412016810471006228),(945,2454463750953809599533818548191264),(947,812120101089475198925517660165),(954,124826092412252981700476978),(956,1062966623538061476),(957,574468561313742256951499489417),(958,1085465928165302434),(966,626470506366834265832541364386),(969,555399311138960866491448108291436992266271),(985,76473561187228333871997096),(986,37782510954693660795731988),(992,314470925933316346884064354312),(999,37783433305411993647620125),(1000,1144052860663316666),(1005,812122821726039217393512292420),(1007,8855419053362740609158),(1008,9408884439714182652111),(1009,72543150154257864512987270),(1010,1080990367828877417),(1014,118210721759364),(1015,38387896287281850679484498),(1016,1540284404713701407),(1018,631424986754742959876469121186),(1020,1013427578131185728),(1023,9408852906269715611783),(1024,9408924967160811716770),(1025,14227873881),(1039,9003002018649833971859),(1044,77379554463065167250063519),(1045,178283314408939000453610389508),(1046,1787965337157812228),(1047,309512818362206001125912772628),(1048,72846082454832482526281868),(1049,1842008532686258180),(1052,77379738826909367880007848),(1053,14020376745076497219676),(1054,3547445),(1056,32038674249289998237229062),(1057,3252489),(1059,81304430810679363213336642),(1061,114852565098911132782534725),(1063,1062977068563013765),(1066,3449191),(1068,68009752068149049088393352),(1069,3547417),(1071,9408924972110023606472),(1073,3547421),(1074,9003002017000365523091),(1075,3547423),(1076,15237582630763826569310),(1077,3252517),(1078,3252519),(1079,9408924972660920164514),(1080,1098981675319214200),(1081,9445602257235269124253),(1082,1013430327178879174),(1083,14499618272979467206722),(1084,315820256148460409418912161102249963167880),(1086,108203214755541697383882799),(1087,4685981958111478079561),(1088,1585320401323089951),(1090,3416373),(1091,8892402627796626964589),(1092,114852565098911131373248581),(1094,1035925232349929606),(1095,8302007727800288780421),(1098,123709756711113),(1099,8560158544446459527330),(1101,2695489),(1102,3252549),(1103,16912449657),(1105,2064508),(1106,14942340130748496445506),(1109,5111761501465298822154439687045288),(1110,3481929),(1111,129661131472797063147208712),(1112,116010624778388),(1113,876630),(1114,14610298737421724516418),(1116,900800198816596040),(1117,954843394345042004),(1118,864771401797632064),(1121,9408852905718483009695),(1122,1139516821281816738),(1123,262474421489152474352848510994),(1124,279808000370424893023302664236),(1126,287229897655069168270947024904),(1128,8486403099393105141824),(1130,3514711),(1132,1134987379439861884),(1133,29961965646352615401808149460533954774023312818242),(1134,8560212598639050236040),(1135,7859209291242790887558),(1136,73753035303668810107109512),(1141,3514721),(1142,138000857333908),(1144,56494542842844045061542538519756570630),(1145,871586562342371328102878609440),(1147,8276094665860639745236720230613024),(1148,103670075013913113367658534),(1152,77380144655278989490151586),(1155,80273342496821),(1158,129757941899301),(1159,3481969),(1160,5760439563852157033776580529463316),(1162,62569327476838052316414088),(1163,1008886589873487968),(1171,810728206269186100),(1172,657604719426961424),(1174,7121298999746523029649),(1179,11400659861783307993150),(1185,725166955476254736),(1186,86871082803233),(1187,4464634540025644245065),(1191,8486511172590022500448),(1214,711649014467035166),(1217,1144031963700273247),(1218,810735353900073012),(1222,77380661434356521609183406),(1224,8892235973167319941255),(1225,2454463750954141640924395534024735),(1227,9445872497402972487837),(1228,140204712665261),(1232,1085491219550249096),(1233,119860593524856),(1234,968391031363379333),(1236,959366238378991749),(1238,11275272257),(1241,118211795820692),(1243,1843368),(1244,1013431976379195590),(1245,8892344072204908036229),(1248,12148121757),(1256,99517144924307),(1261,7896071221203576725568),(1266,9371981909726180876393),(1267,17047003262),(1270,8486403092793753395252),(1277,103367843513966311968006217),(1290,12987016787981905887249),(1295,8855473082259450224692),(1297,106115691282594),(1300,77380144799411771899838671),(1301,12987070831177568550941),(1302,9445602263832338890897),(1305,1135011022027219100),(1306,117658348593286),(1308,1085491218207809695),(1316,68010120926460533521105029),(1333,87420168077432),(1339,10671390840),(1340,1139523419156750481),(1341,8486403092796035375156),(1344,933444573054567718107344601165),(1346,1040455223679312073),(1348,9408911458013143376062),(1357,954873080286290009),(1359,103366958043227526810714191),(1361,2892057),(1362,99517413433477),(1363,846776247090651269),(1364,14093884498194169839678),(1365,9445872482558760181905),(1368,77077323026176458423279776),(1369,3383639),(1370,2576175540341064627155384631164976),(1371,3416445),(1372,3121505),(1373,2535603292888878138225496202870816),(1374,118211795820691),(1375,14093884498193834369086),(1377,1153060609002791125),(1378,132504910110884),(1379,9445881522748330311893),(1380,841834288957420180642357387284),(1381,1085491218207752349),(1382,3383679),(1383,7969952822025367494789),(1385,519993996839704181783383421277150257299574),(1386,5192928283521582371481575832928444),(1387,869299742987010207),(1388,2892061),(1390,9408979022452780179644),(1391,886403456061535570322036416582),(1392,725145517147291678),(1393,19275672069133640936976286897315938316),(1396,1148557007965921461),(1397,106115020169378),(1398,2576168112700718175857000131002400),(1399,2576168111189302646921681460396064),(1401,1157494381789249600),(1403,3416405),(1404,2352999702804366491168061698342932),(1405,1049444271125954600),(1406,2494976570029928184136791969284128),(1407,9445818439363231735965),(1410,3449173),(1411,19275672131039408277628379748389519372),(1413,9445818439365111021737),(1415,9445881522748867313852),(1416,34155954870293305093595168),(1418,869296994543542434),(1419,7969952819276588228756),(1421,1153060609002799292),(1422,139104663568468),(1424,8265145769249180598430),(1428,114852565098911130903347229),(1429,7933005284632488460420),(1433,77380144848956865694474416),(1434,7708157486397560836224291328073801),(1435,17046626391),(1436,9335025395928627650708),(1437,134153036538004),(1438,9445872495206566863053),(1439,80273342496888),(1440,9003002016999425859732),(1441,9445881522748867059900),(1442,3514709),(1443,12618036865563303231561),(1444,8560158547195238596744),(1447,3383655),(1449,9335137996365679403184),(1451,108203214755541698256355366),(1452,1153060608667254963),(1455,703187724824897537175839735820),(1458,38388007003775639376035900),(1459,14020097521897922011165),(1460,972894631594893460),(1461,53198639728292136364343429),(1464,1099005867595538637),(1465,1044959372659728548),(1467,3449175),(1468,3137879),(1470,3449161),(1471,2892105),(1472,2109610786955935926285395525107720),(1474,12987016787981905764384),(1477,76171329727821077353693380),(1478,76171182140357687318487176),(1479,1139514621721690274),(1480,314474553264218049226603929629),(1481,2535603292888472296343975930331168),(1482,2535603292888472287334577115463712),(1483,1153061708312854707),(1485,35062427847049946270531604),(1489,7084401004151520624668),(1491,37783285731457754704044064),(1492,1376377),(1493,2576168112700238546999185020272672),(1494,12987016787981905764417),(1495,4259615217133407037068699517697311712884391967),(1496,102762974757773327792111636),(1498,102762273731957281459183645),(1499,14020097521899197399100),(1500,2535588435190149223542019976560672),(1501,76472417308890197811265569),(1502,1572917),(1503,309521886043754414385807376404),(1504,1098981675319574661),(1506,841837009926003066741935742996),(1507,12654903335411828588576),(1508,1148555905367113890),(1510,3514697),(1511,9445602249538553487505),(1513,98966516178965),(1514,3121493),(1515,7708157486397560741648699153154068),(1517,12544457057050414456900),(1518,134153036538020),(1519,77077913330981368912666781),(1522,12101573072442572193833),(1524,14020592917858611003484),(1526,37783322674486047780020244),(1527,14020088509751603462227),(1528,604183051597523993776805355668),(1529,109960827576452),(1530,14020088509750529646652),(1531,129660873218382780596396061),(1532,77379554490085665703985309),(1534,257518127491198472072242298888),(1535,1044959372659425413),(1536,105563586043937),(1538,869298093987987615),(1539,140204713058492),(1542,9445872508950931865769),(1544,1148548761561579679),(1546,1126004373065261210),(1547,1139543212043870372),(1550,1148555359906676895),(1551,66498779238544706425299091),(1552,7674638256168252850185),(1553,29319919509905216216023072),(1555,1153061709319749822),(1557,309520072839514945129158246432),(1562,38388006895680449608409117),(1563,14020088513050473570349),(1564,96718234826099057001496593),(1565,869298644079460514),(1567,99517748904069),(1568,9002984003701568995476),(1569,1013431426018943096),(1571,1044959371854258309),(1572,9445818464106941358256),(1573,102763306749625409193877524),(1574,7859020122464376094840),(1575,12618144960200697258015),(1576,108203214782563847118676038),(1577,77380144799411771564171424),(1578,5192774758099788792620176973725712),(1579,812122821762932697843678453768),(1580,14429487224),(1582,1013429776952729720),(1583,314474552157359355011298205716),(1588,77380144799408472895103136),(1589,68010268680581851062206621),(1590,9003002018649834406021),(1591,103366241173651),(1592,16443228326),(1596,76775645027646455489609894),(1597,1148555359034204353),(1599,869296994543485073),(1600,1148550409084018848),(1601,13245293718063838543942),(1603,8855473088856117289024),(1604,77379554359460933263442077),(1605,77380144799408473029337248),(1607,1474601),(1608,77379554476576516559077533),(1609,972894623742074901),(1610,8781442908838572581009),(1611,1139543209829220512),(1612,127006345150639),(1615,1153054009516957872),(1616,9445818464105330712752),(1617,77380661380305077797257391),(1618,1130537662727880868),(1621,1085487370991116421),(1622,1013432525396369528),(1623,140200686010534),(1624,103366240837765),(1625,1153061707843117231),(1626,1035937873579024425),(1627,138552693170293),(1628,7121294492298605027490),(1629,12618036868861905264647),(1632,9003056067339632058501),(1633,702630269400358997),(1634,124807187701924),(1635,106390084249003342497579037),(1636,888875104198626274887424155656),(1637,124806717800596),(1638,1067447680156934276),(1641,14020376746176210174044),(1642,16040476847),(1643,9445881522745175875746),(1644,14020088505352482988085),(1647,77380661294708645384437919),(1648,9408924975956904779938),(1649,106390158108042179712901137),(1651,869296994543140880),(1652,14429388830),(1654,12618104422856315822099),(1655,9408843898520101027960),(1656,77380661434342775969005688),(1657,124809201172684),(1658,62871780364728738858016908),(1659,1148557007630377119),(1661,9408812373322977894601),(1662,1139528917520589001),(1663,981897982156210240),(1664,62871559003799854209179781),(1666,1148557007965921437),(1667,77077913200374231879385247),(1668,539803519761609985081052635269),(1670,14093884494344268242975),(1671,118210385412126),(1672,139652406214782),(1673,12987070831176964505632),(1674,12617949353),(1677,85769960726549),(1679,14020088509750529450013),(1680,118208171376760),(1681,14093884496544902029359),(1685,1153061709319749791),(1686,126035128817741066922393660),(1687,9408924967160811790498),(1688,981897982156111924),(1692,139101174407316),(1694,139101174407332),(1695,1153061705292939440),(1697,7416406362082459566212),(1699,972894630990749843),(1700,9003002018100078477460),(1703,108312969494662),(1704,1585320401457192977),(1705,631425591586592153365460287678),(1707,140203907670214),(1708,309519165997544756919495245870),(1709,8043748802220925706402),(1710,9445881522748464136256),(1711,1076480171736399992),(1714,981902380337037398),(1715,1153027620096835759),(1716,73752777022235678772707524),(1717,1148548762098712766),(1719,117110941851805),(1721,1085487370991116408),(1722,73753367367587282646843597),(1723,2576175539736011340464121482543136),(1724,2576175539736011340464119670374431),(1728,12987070831177568526368),(1729,106390084249006641569603613),(1730,1085473625552068770),(1731,8117540287063797563573),(1734,959366236432547868),(1739,1008892084881104917),(1740,139101174259764),(1741,972894630655205523),(1742,77380661420845722727334094),(1744,106389641527148872540086289),(1745,7969916788280344584325),(1746,2576168111189302646921681728897056),(1747,14093884498194169970782),(1748,9445881521099398168751),(1751,12544348968460132958237),(1752,13422567513),(1754,7674638256168252850309),(1755,1022576860013929463193333850182),(1756,1148538315999994054),(1757,905298849701363728),(1758,1148540514217484408),(1761,119688268305299409180672066),(1762,1076486768202145926),(1763,20771580998661322183954002371116531743),(1765,106389641527148872808988745),(1767,299617157098894243277373513760),(1771,66800826099900788803485832),(1772,1035950524204638342),(1773,113643491687329514750935113),(1775,9408924972108614082722),(1779,12618036868861905264713),(1780,13023932792477925957714),(1781,292183169190877665041144496160),(1782,8855473082259047522356),(1784,77380144799411771899830473),(1787,309514329740854972839673200669),(1788,1148557006153728160),(1789,73752592545788292178264270),(1790,4353868501142683140127),(1792,314466089898014509989328732192),(1793,108203214796074095909396553),(1794,2292184663456931934276724996833312),(1795,990909030104375444),(1796,139102516584605),(1797,20771581045703950444968155034079952928),(1798,77380144830928721678827695),(1799,896311993962717318),(1803,57126431012802431585845336),(1804,68010194893606652984156305),(1806,14093884498192559169598),(1808,8117540287063193264261),(1809,117110136520837),(1810,9408884439714182586569),(1811,12618036868861905264725),(1812,126458200178887),(1813,7416248718502241697832),(1815,2292184663456931943283924251574304),(1816,1153060609606951132),(1818,1148557007496159389),(1819,1022576860013929463193333850185),(1820,1035932379846656168),(1821,1139532764468461688),(1823,9445881516150522241214),(1824,8560239617486827618436),(1825,1139543210366369956),(1826,15033172021),(1828,527425932573040667241065750621),(1829,9445881514501254660255),(1832,1787953244006555652),(1836,1139500325721391236),(1838,1139543212446990500),(1840,1589819049121054728),(1841,12987016787982040104977),(1842,72846340893922941463986312),(1844,1130525566757953671),(1846,1540298698432110662),(1847,77077323026172059369865375),(1848,14362001461),(1850,77380144857966262831538351),(1851,1085485721992159433),(1852,972894630990479507),(1855,1153061706366836926),(1857,7121298999746992775313),(1860,1135039063399170237),(1862,314470019017617729175188652064),(1864,5192923329947888899567644306800796),(1865,77380661380308926490812592),(1866,9445818463007429746864),(1869,9335137987568781041812),(1870,77379554476576516559511712),(1871,72846340934460285912645768),(1873,9335016377178527531072),(1874,116561118437460),(1876,792726454156722311),(1877,12148048020),(1878,98967322140813),(1879,12148088980),(1880,65289853509024612403519621),(1881,981901280825409620),(1882,1144046262788145329),(1885,8560307184677793996933),(1886,66498779238544706290983045),(1887,140204712902849),(1889,2576175540340953888138649525747744),(1891,127007888842916),(1893,1139534964834541732),(1898,131957436235919),(1900,106114818891945),(1903,1044931881915711621),(1906,1148555358832418927),(1908,1148557006153965730),(1909,140200686035079),(1910,1153027620231053373),(1911,106389051208817216625811473),(1913,574469468081893935421320233092),(1914,117661570236615),(1915,140204713033921),(1916,954875284611965093),(1917,1139532216055480440),(1918,1540287703248609299),(1921,15436013655),(1922,108202919607636519910301769),(1926,72846525433422369961312392),(1927,7637744768020833730696),(1928,1148544911525953705),(1930,12618144968447303024727),(1931,70125999545371894375547016),(1932,115465033918161135239618591),(1935,1556643),(1936,1022438075987951764),(1937,12986944728738331992096),(1938,1044931881915711623),(1939,9371954918371362455710),(1940,7896107245602079424593),(1942,8892402627796626940069),(1943,62569032400989367489888392),(1944,14093884489946423287870),(1945,1008926177124515936),(1946,1017930627264356485),(1947,262470492037476332790507159556),(1948,132504305901737),(1949,9408979022452780179613),(1951,1474728),(1952,14227808329),(1953,139653412757623),(1954,4169428084752130842655),(1956,9408965508355497230498),(1957,623994323909180582197724250245),(1959,66498890031625530464845957),(1960,1022421581635739802),(1961,12618144951954360123423),(1962,8117414157133615939717),(1964,869298093518217361),(1967,1139531116745236676),(1968,1153061709118423233),(1969,995412629462950021),(1976,14020088508101261893661),(1979,68010268667072701447536797),(1980,314473646385412920766404100127),(1981,1376309),(1985,14161526950),(1986,68626060731835543257643442835383050292),(1988,73752740007131645353918492),(1994,1157565304919687264),(1996,77380661380303426583543872),(1998,109960827437065),(2000,77077322904560024413290656),(2002,8892375584755768672420),(2005,851279296895164548),(2007,139646433239129),(2008,73752555643291296035217556),(2010,990910679572979859),(2013,1139521218791415944),(2017,98966516703364),(2018,8859353118),(2019,594544977855111255),(2021,34155954870290006558760992),(2022,65894242622850078675615876),(2023,1013431426018943123),(2025,648584324623114321),(2026,9408924976508338536568),(2027,1099008065612054692),(2029,761200156045508728),(2031,67797767473017683897890856354648948765),(2032,1135030266232430748),(2034,1148541615004549240),(2036,8265145769249046364316),(2037,7859249834636969582728),(2039,574473699433001609407595872390),(2041,77077839584549018143350918),(2042,129755862343813),(2043,8302016732800856170616),(2044,76171329727821076347060420),(2045,109412279795844),(2046,98966717513780),(2052,15348127970173423124560),(2055,118209580662836),(2065,626467784697234562638473871496),(2066,127558852419759),(2068,869292596161462434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac4fc863311b5 0x10044f684570196 0x27dc3568923179a 0x4a64ff8561008e) (w 0x1e3c0948dcf07c9 0x1ea44f981c71402 0x10c4ff804713ee 0x27dc1f289fe8253)) (q (w 0x12dc7fe813d808e 0x27fc2b081290c86 0x248c475802712f2 0x11c4a389f68253) (w 0x71c500878f13e6 0x236a0a7c9ff0086 0x103c50180db1096 0x177431b85e7027a))) (q (q (w 0x27b4500878f029e 0x10c4f981c70196 0x15843d489eb13f2 0x27a4013897906d6) (w 0x2d3c48d8ab70a82 0x10044918bcd1232 0x11c4fb89ff0d5a 0x744c240db8252)) (q (w 0x18ac0bd41298202 0x280c6408f3e827b 0x10f4297876b0db2 0x33b409488330bf2) (w 0x1ea44f589f91976 0x15044f4804713ee 0x2b3455989ff0ac2 0x16442cf80b51232)))) (q (q (q (w 0x40c500802712f2 0x280a094c0db13de 0x4a42ee85e717be 0x27a44cd85a312b6) (w 0x280401389790a82 0x4a606d89ef0206 0xacc3dc883b1a0d 0x280c40b88011ec2)) (q (w 0x27a44cd85dd0bce 0x2adc01389790a82 0x28043c780b51236 0x27fc06d89ef0206) (w 0x2f7c350414f8252 0x5462a089e91336 0x1f6418f840d0275 0x27e424087bb0722))) (q (q (w 0x11c4fb87a913d6 0x246c55b80270a82 0x1e3c48c8acd1566 0x36c4f781031402) (w 0x158449188eb0c72 0x172c09e413b93fe 0x6740d2895b1296 0x273469886af0646)) (q (w 0x105c6408151057e 0x129c09d8a03102e 0x4a40a7863d0c72 0x158402389f70a56) (w 0x9c4bc836b13fe 0x248c475854113d2 0x3ff406d89ef016a 0x4a6013897913fa))))) (q (q (q (q (w 0x249c3bf8f351e7d 0x3b5460e8101020e 0x7f209dc72f008e 0x12f400e894b0202) (w 0x32ec67686411066 0x23dc501813b0bba 0x10c4f98323051e 0x15843d489eb13f2)) (q (w 0x2464559802712f2 0x40c500892311d6 0x1a9c39780db13de 0x11c4fb89ff0252) (w 0x24c15480c08087 0x186c311894b1a62 0x280c25384bd12b6 0x1b74320858d0b46))) (q (q (w 0x27dc4cd85dd0c7a 0x15842a089e9008e 0x2b34013897913fe 0x2d449188eb1232) (w 0x36c4f781031402 0x331c4ad413b8252 0x2ec061808d094e 0x38e209ec9ff0ac2)) (q (w 0xa9463f82b70596 0x23ac4cd807b027a 0x40408389271246 0x2d42a089e906d6) (w 0x40c500802712f2 0x4f602380db13de 0x7cc76c8c711681 0x256c1c78f3f03aa)))) (q (q (q (w 0x252c50a858d0b46 0xc8c49383c7027a 0x6140858101020e 0x15844cd80430276) (w 0x27a4013897906d6 0x2d449188eb0a82 0x36c4f781031402 0x27dc4ff81290d4e)) (q (w 0x4fc1544043808e 0x4ee4cd80bb017a 0x2a40c18bc91839 0x280c0f4813b1daa) (w 0xa3c046807b0e6e 0x41c4f98323124e 0x27a44cd810b0202 0x1a9c0818a010a82))) (q (q (w 0x252c02389f713fe 0x10c0ce895b034a 0x2d406d89ef0e5e 0x10e094802712f2) (w 0x196401581c71401 0x27fc39783110f1e 0x4240c089f0816b 0x27fc08181c713de)) (q (w 0x15044f4804713ee 0x1f476f40db8086 0x40c08089268207 0x27bc05a89fd0572) (w 0x273408386a51bb6 0x28043c787b70d5e 0x10c3d4856101b6 0x25e44ff804713ee)))))) (q (q (q (q (q (w 0x2d62a089e9004e 0x105c15f8c9f1a61 0xc4415c8a03102e 0x27bc35789cd016a) (w 0x28043c78ddb0f6e 0x25e41b5804301b6 0x27dc3d48561004e 0x15044f489ff008e)) (q (w 0x27c42b58b68804f 0x27cc08780cd01a6 0xbbc8078fc300ae 0x28cc3be81031472) (w 0x29ec35c8a230736 0x208436a82b90d4a 0x27342a089e90a12 0x27fc02389f70d5e))) (q (q (w 0x1dac10b40439336 0x1b8413087d71002 0xc4c55b8ab30eae 0x34fc48d8919098e) (w 0x154450187b70b0e 0x266c15c86c90162 0x1e3c02389f70f52 0x20844ff85091402)) (q (w 0x27d4021854113d2 0x9c4fa89b7004e 0xc4c3708ad2816b 0x256c2d487d90faa) (w 0x266c4db82b90daa 0x1e3c02389f70f52 0x28043dd882113fe 0x27a401389f50a12)))) (q (q (q (w 0x27cc01589f10a82 0x2b3448d8ab7016a 0x376c36480d39232 0x11c4fb87a90aae) (w 0x28044db89ff0f1e 0x27a401389f50a12 0x27cc01589f10a82 0x156c3db40db816a)) (q (w 0x36c4f786cd01a6 0x1ea401589f1136e 0x28043c7804713ee 0x27fc2a089e90a12) (w 0x27cc01389f50086 0xc144e64043816a 0x1ddc3bf8f99191e 0x10c5018c7b0c1a))) (q (q (w 0x266c41080b513e6 0x15044f4802713ea 0x1a4c0f78cae8087 0x3d841ac87010f06) (w 0x24645a7836d1016 0x37b44f785630f6e 0x11c4fb87a90086 0x27d42848a010f1e)) (q (w 0x27fc2a089e9004e 0x287c7c289f2816b 0x158c3db89190056 0x1ea40218ded13de) (w 0x28043c7804713ee 0x27a401389f50a12 0x14c2015c9ff0a82 0x177430689f313da))))) (q (q (q (q (w 0x34e4ff89ef0ac6 0x280c06988190169 0x1edc48c8ab30056 0x1e3c4fb87a90ac6) (w 0x9c4fa85091402 0x10c6f6854113d2 0xae4f789ff008e 0x1b425d80070829)) (q (w 0x9c4fa81bd1296 0x37b44fe854113d2 0x248c5e685570086 0x27bc01589f10302) (w 0x2d64ff804713ee 0x3dc468f84f10535 0x2f4c2d48c4b0eba 0x2d3c3d489eb12b6))) (q (q (w 0x155c55b8b351232 0x1e3c0c0891b15ee 0x2f3c14340d393fe 0x1b3a06dc819068a) (w 0x42633e868503c6 0x25e40a585fd02c9 0x21f423886e50216 0x280c36e8abf06ae)) (q (w 0x266c069813901b6 0x28043d489eb13f2 0x27a401389f50a12 0x37b419189fd0a82) (w 0x2d3c48d8ab70086 0x24844878919159a 0x27bc01589f10302 0x2d44ff804713ee)))) (q (q (q (w 0x27a401389f7000e 0x11c02189fd0a82 0xac4f889ef13fe 0x127c2668ab0800f) (w 0x206428086111a62 0x91439c402b8ad6 0xd741af8d590386 0x42c4bc85f50bfa)) (q (w 0x1eec50f8abf1502 0x1e3c4fb89eb13f2 0x15044f485091402 0x11c0218ded13fa) (w 0x2adc01389f513fe 0x243c48c8acd1236 0xfa435140b59242 0x34e63d851b0f06))) (q (q (w 0x1edc48c80b510d1 0x26dc0698a030ab6 0x27dc3d485070646 0x27d42848a010f1e) (w 0x27f42a089e9004e 0x27fc02380431bda 0x9ec24f40b5800e 0x15044f484f908ca)) (q (w 0x27c4003802713ea 0x9c0d440d3816a 0x4a605a89f1000e 0x2c650186cb0161) (w 0x27a476c87290afa 0x11c0218ded0a82 0x34c4f9800713fe 0x27d424f81290f12))))))) (q (q (q (q (q (q (w 0x3cfc05a89f1004e 0x280c2ee86dc8277 0x11c4fb802b0cce 0x15044f485091402) (w 0x27c42b5804313fa 0x4ec2608449016a 0x4f601389f5000e 0x17ec33288191405)) (q (w 0x6d44bc85330bba 0x15ac09484ed027a 0x4ec26080b513e2 0x24645668ab3000e) (w 0x34c4f985510f6e 0x27dc3d480431bda 0x1424500878f008e 0x15044f4802713ea))) (q (q (w 0x2c54776412993fe 0x3d843dc87cd0fb2 0x17ec36e413d86da 0x197c4bc813d1406) (w 0x27f44cd81b50c92 0x2464566891b156e 0x34c4f985510f6e 0x27dc3d480431bda)) (q (w 0x1424500878f008e 0x15044f4802713ea 0x10e094858d13fe 0x27d4021802b0161) (w 0x11c2a089e9004e 0x27cc05a89f1000e 0x26dc09d844901a6 0x22aa003c02713ea)))) (q (q (q (w 0x92437540278d7a 0x10e1318ccc8057 0x11e30a81af1eed 0x1a058c449092d) (w 0x30ec00340b58d32 0x1364360873e81a7 0x4ee26c83dc8253 0x222209ec33d000d)) (q (w 0x1c0c717413f88ba 0x53e1e782ee8297 0x295a0a8c5651d39 0xaa424541638b3a) (w 0x1ccc80441658c9a 0x166c2888bbf15ee 0xac456b830a82f7 0x1874677418398fe))) (q (q (w 0x6a604b8006832b 0x2e520d7cadf0539 0x1e541938bb50ed6 0x166c32188e515ee) (w 0x71e2cd85108367 0x75607980ed0709 0x38020f4c5e70f69 0x7f62cd84ef0bce)) (q (w 0x2caa10bc75f1bd5 0x4ae3e586170256 0x90e0dd85c10cd1 0x225a122c3ed085d) (w 0x345436582499972 0x291400380d5031a 0x9361668384831b 0x63654782f70319))))) (q (q (q (q (w 0x592131c2f7000d 0x10c213dc07b011a 0xe1202dc05b009e 0x722143c10d020a) (w 0x18341fe41c98d8a 0xa6e4808838851f 0xa863d587a914b9 0xaa653380cd14b1)) (q (w 0x2582182c6e11219 0x3aca185c963019a 0x1a188cd65019a 0x1b3422782f715d6) (w 0x10ba18fc18d136e 0x43408287ed075e 0x1b3422743238ad2 0x29740668a4e868b))) (q (q (w 0xe3e697800686b3 0x26da1cfc6cd136d 0x288c33143bb9472 0x269c16287a50a1a) (w 0x63441089b704c6 0x16bc13143dd863e 0xe6c01b8a2284c7 0x20844db82b904c6)) (q (w 0xc7c1ee818d134e 0xa6e585829a806f 0xc7e1b688170741 0x1a1eec5d10385) (w 0x2bac4e943e59ade 0x269c17b800705fe 0x1d4426e81c087cf 0x2140b582b90732)))) (q (q (q (w 0x1a9444882ff06c2 0xd5c13a836f045e 0xc4c19483190dc2 0x2aec5d587010da6) (w 0x1e9c1c18aed1726 0x4e43dd878f0ac2 0x92468a4319833a 0xca636683450493)) (q (w 0xca41a2c2ff0e61 0xf9c01b818d0632 0xd1218cc7f7000e 0xcec4b143458fee) (w 0x25f21f6c10b180a 0x43419d8aa7020a 0x258a202c98312aa 0x101408583ed035a))) (q (q (w 0x17bc2f383450572 0x30121a2c7f7031a 0xc0a1f6c33b035a 0x2bb455d8bab04ea) (w 0x9d63dd81931af2 0x261a181c329000d 0x26241b786af012e 0x83a194c00712ee)) (q (w 0xdbe1b583ed054e 0x2564357896906f9 0xe0c04b836f12ce 0xc0c194878f000e) (w 0xe0c18c834504ea 0x1e9c00383e7031a 0x6a13ac78f0ac2 0xfb44b089a90202)))))) (q (q (q (q (q (w 0x6e16282b9020e 0x25c1b782ff12b1 0x9d42cd85a30036 0x275200dc18d000e) (w 0x35bc19d8d1505fe 0x4346c685228607 0xc663d284f90ace 0x3922087c4fd021d)) (q (w 0x168c18c810f078a 0x1dc4c8410f8b1a 0x258408782ff12b2 0x166c2d1801b0606) (w 0x1c1f3818d04ea 0x168c4b0401b9146 0xbfc4ec410f8b36 0x2f044d882758b5e))) (q (q (w 0x2932181c7a3058a 0xb8c18982e11a8e 0xc0c48b80c91f12 0x118a170c7a3058a) (w 0x40a402b891704ea 0x15b471182c51362 0x40a402b852b05c2 0xa4213ac2c51362)) (q (w 0x365c64c85a9129e 0xcec2d78c3b12ca 0x156c4d882c50626 0x245c4d28a4d04fe) (w 0x15c13a8a5b020a 0x26c41628a232052 0xb861628c6e84eb 0xb1448b8057029d)))) (q (q (q (w 0xce4170827f1362 0x29cc00382c504ea 0x6e1f380370036 0xe6c5858ddf1119) (w 0x53e26e8ca080af 0x9d652d80cb1499 0x1c740a7c14f0381 0x15c19d8c3b0726)) (q (w 0x34bc7758caf02fa 0x29d41b68f950d32 0x53a170c2c51362 0x205c34c8d2f02fa) (w 0xa0c1968d850676 0x8ba0a7c1cd1876 0x1c4c48188770dce 0x1ef43478691090e))) (q (q (w 0x19ec3ec8d1f0ed2 0x246c48c8ab7169e 0x3d0c3c787b70b46 0x2a647d7897314fe) (w 0x53c5458a3713ca 0x288c1338c9903e6 0xb140f781cd1876 0xce419d831305c2)) (q (w 0x32bc4e59028829f 0x53e1628339029e 0x29644f387a517b9 0x272c12489e482fb) (w 0x344204bc0970d4a 0x25c0658a6704fe 0xf9c0a782c502fa 0x15a04bc18d006e))))) (q (q (q (q (w 0x3bac0beccaf1e3e 0x53c04b836d102e 0xf9c01b818d0036 0x1c5a00dc007058a) (w 0x1c00d8d99067a 0x111a00dc3e7031a 0x167c3874037805a 0x8bc4488360812f)) (q (w 0x63624a84e0829f 0x152c3cb80e71789 0x9fe5668628845f 0xd42170cbc70a61) (w 0x2aea181cebd183e 0x207c1a8431995fa 0xfd428143299c42 0x6ec06d432d8e42))) (q (q (w 0xcf61b48c9881b7 0x9fa0a2c36d0289 0x8bc07388c102f6 0x179c27787990a7e) (w 0x1e54384417b8f76 0x13bc29f81c684ff 0xd161a488a30f2a 0xd460078f630799)) (q (w 0x3ec21b7cc3707b9 0x1eec0cb437d89f6 0xe4e1898d2c832f 0x3f321e6c321015d) (w 0x95404f43dd801e 0x1f7a04fc0c3017a 0x3f3c2da8255802a 0x6412a43e78b8a)))) (q (q (q (w 0x58404684e484ab 0x28320b0c0090fc6 0xf721f6ca0b0692 0x164c37443dd802a) (w 0x172412a44058bbe 0x133412a44098b6e 0x103e2e0881e881b 0x10f63dd84ef0fdd)) (q (w 0x1a22ac257109d 0x132c3c6433b8676 0x117618687d088b3 0x117e3b78e0311e1) (w 0x10ea232c76b15d9 0x3cc2c044718b96 0x11f6724800688f7 0x1492240cbc1000d))) (q (q (w 0xc440687770f02 0x1c04443418d831a 0x3d607a80068907 0x121e38e8e75100d) (w 0x65a245cefd0bb1 0x185c29341978f5a 0xb2400344958892 0x125e3bb8ca48593)) (q (w 0xafa24fc7a11ae9 0x348c39e44ad86fe 0x207429b44af8e16 0x232c49a8bd6898f) (w 0x218c0a444cb8f2a 0x1a270c5a90996 0xb9400341d983b2 0x13b6552800685cb)))))))) (q (q (q (q (q (q (q (w 0x1a171c2e3000d 0xb9c00343398672 0xb7e16f800685cf 0x1a07cc2d101f1) (w 0x3c400345018f46 0x3ae075800681e3 0x1a077c0ef000d 0x1e7c00340f781ee)) (q (w 0x14363d280068a17 0x1a0efc1df000d 0xb441a942c5858a 0xcd619a800686a7) (w 0x1a0f0c1e1000d 0x7ac00341e783ce 0x7b616881ec83d7 0xd321a7c2d1069d))) (q (q (w 0xb6c003434d85a2 0xd1e1a3800685b7 0x1a28acbdd000d 0xccc003451b9746) (w 0x149e65880068667 0x1a29bcb8f000d 0x21c4003454199ae 0x152661f80068a87)) (q (w 0x1a2a6ccc5000d 0xb4451945619996 0x161e4e880068afb 0x1a2c4cd39000d) (w 0x2cec00345919a7a 0x169e56780068b27 0x1a2e8cae9000d 0x270400345d998aa)))) (q (q (q (w 0x12d625a80068bbf 0x1a2f1c2d11c81 0x3abc00345f5934a 0x18a675580068c47) (w 0x1a20dc41b000d 0xb4407e463391be 0x83e107800681fb 0x1a2d7c5af000d)) (q (w 0x345400342e985d2 0x18e67d080068c6f 0x1a323cd43000d 0x382400346498d6a) (w 0x196662380068caf 0x1a0fbc2d103ed 0x3eec003465f8e9a 0x144e28980068cd3))) (q (q (w 0x3f0a119c233000d 0x3ed4003468b85a2 0x1a4e6c380068d23 0x3eaa331c663000d) (w 0x366c003469985a2 0x118e23180068d43 0x1a351c2d11d59 0xf3c00346b59dd6)) (q (w 0xf4e1e98006879f 0x14121c4c389000d 0x80c003450585a2 0x173e16885ce8407) (w 0x1a35cce23000d 0xb4401346c191da 0x1b3e168877a804f 0x1a369c8b1000d))))) (q (q (q (q (w 0xb4477942498492 0x1e39a800685a3 0x292a36ac54b1c15 0x15c20546e78ab6) (w 0x1ad465786630b5e 0xb1440c8f1106da 0x18dc3528e1680af 0x15c15482498492)) (q (w 0xc2c2d489b71ce2 0x1b9c52589af0376 0x92202bc5091146 0xcec31b4249935e) (w 0xaa412485a90616 0x1b9c52589af0c72 0x26dc02b85091146 0x1dac09f40579ce2))) (q (q (w 0xa42124c4f3074a 0x172c12a42a98b52 0x5dc40543a58b72 0x3ac459f4177901a) (w 0x1304206440b80ea 0x15142778dae881b 0x26dc17881e08983 0x103454280b08b5f)) (q (w 0x18e6306866d18a6 0x310c6488ff70cdd 0x37ea24ec49d0ad2 0x198e2b284f90f42) (w 0x1494373c6731fad 0x2cfc0f580f7007e 0x187c069403f8d42 0x15862b086828c3f)))) (q (q (q (w 0x268a2edc7610bb5 0x2d9a374c57f08ce 0x313231fc5a30c7e 0x1ba421d46eb9c42) (w 0x1c1e2b3843507d2 0x1c2619087950fb1 0x1c2e27c856719f5 0xc8436a875f1bf9)) (q (w 0x66c1788649152a 0x1d7c3b581a08c93 0x6846f48d828343 0x36f469541a18a96) (w 0x2a541aa858f101e 0x14ac324898f0342 0x19263dd8bae8343 0x2da4218804d006d))) (q (q (w 0x10346ad84f9078a 0x16c42b480d504aa 0xde55e843b0b7a 0xe7c217470f9cee) (w 0xe3400783af075a 0xdc26c870f002a 0x10ec2d885bd157a 0x185c40240378ad2)) (q (w 0x109c29d438d8f96 0xd24451439f8846 0x1e541938b288693 0xc2e185896e8847) (w 0x19f20a2c8130289 0x109e1e086ef0d8e 0x16c615c88171a7d 0x1a0201ac0350139)))))) (q (q (q (q (q (w 0x296a04ec6cb03c2 0x1c3e283859b00ae 0x1c4640b82a70735 0x1c4e3638cab0871) (w 0x275a390cf290ec5 0x98c2d8473185fe 0x298c50689af0e62 0x119c2eb426394ca)) (q (w 0x1cc623486fe8b63 0x175c67986ed061d 0x2da4016868a8e67 0x1364261873309f6) (w 0xf1421a842f08ce 0x72c34d47358d8e 0x72e27d858316d2 0xae436381030d15))) (q (q (w 0x33f47af87328d37 0x1cde73b86c7078a 0x20209dc8210275 0x1b3c0de8b69005a) (w 0xf146ec813b0cda 0x20844d084d90d8e 0xb43678b688277 0x7b2336c3c500fa)) (q (w 0x17bc674421b8436 0x2a5c0ce863f0d9f 0xe3454a8a7112de 0x1a0425387410e92) (w 0xb401c87130872 0xdc4d986c7078a 0xdc39b865b0222 0xffa088c2f70e6a)))) (q (q (q (w 0x2ef21fcc43f07f2 0x4ee1ff8fe10276 0x1cca39bc1110e6a 0x1cdc1f581330396) (w 0x1e8439a83f90d8e 0x1d420e5c11105ee 0x126c7f78f2d0436 0x3bec0fb8d730072)) (q (w 0x72c7af8e9b0dda 0x299439a86c7078a 0x4ea0e5c11105ee 0xf140e58ec71c86) (w 0x175a088c1110e6a 0x1e1403b84271342 0x14145b48e9b05a2 0x1e8408880090b9e))) (q (q (w 0x3e2088c6c7078a 0x14843c284fd1d76 0xf143d081110a3e 0x399400a41118d8e) (w 0x178c1d8842700ee 0xbd440f878509f6 0xf143d0865b0a3e 0x171a09dc1110d8e)) (q (w 0xf742f183b10986 0x1b1c1e2865b09fa 0x5426182448397 0x2da407689068437) (w 0x172c2dc821b0396 0xf1436381110276 0x9143368712848b 0xf14088813b0b72))))) (q (q (q (q (w 0x196422341118d8e 0xdf43c283dd0436 0x196c07a8b1716d2 0x44435086c70f42) (w 0x1364399413b878a 0x111c1d8842f0d26 0x1b1c32d83af0882 0x4ec1e281110d42)) (q (w 0x86c26780508277 0x19643c285a68437 0xf1410d813a848b 0x4ee3638111048a) (w 0x196c36382451ff5 0x86e1e281110d42 0x113410d804d0869 0x1a8432d82450276))) (q (q (w 0x4461e286c70222 0x1ac2a58e610c85 0x254c4f18a65033a 0x78209dc96f14e2) (w 0x1a0210dcba905ee 0x10a4363821b1e1a 0x91608883c51752 0xb4627e84fb07b9)) (q (w 0xbd615c8817193d 0x3cca1bec04d0865 0xebe3bf87cb084e 0x79e37881e70d01) (w 0x72a1d8c0f51e41 0xd3c60a41cb89f6 0x15fc2c288010b76 0xf761bb87cb0b72)))) (q (q (q (w 0x1eec57684831575 0x86610c82ee87f3 0x35aa220c6231751 0x1641be44478bba) (w 0x113636383c506fb 0x2aa2241c8171b51 0xbdc220449b9306 0xdd424d89e68883)) (q (w 0xeca1bac35706ee 0x3dc10d8b7306fa 0x91417b844101de 0x28d210dc6c7078a) (w 0x916314851314ee 0x1e1c1bec0ef05c9 0x11042898b3e8883 0x2dcc10d87a1089a))) (q (q (w 0x35c31444418d8e 0x23bc42d844d822e 0x69429e85e70c82 0xddc403406b80d6) (w 0x3aa403589e28937 0x254c24d8a97048a 0x10a43a587410e92 0x1dfc22084a709ba)) (q (w 0x29c432d8b730d02 0x159c10d8a650ad6 0xf1436381e70222 0x1d6418986d480d7) (w 0x11f459f80ef0b26 0x1ac0f583c50f42 0x133c26182d11e06 0x69432088e31566))))))) (q (q (q (q (q (q (w 0x179c25384dd12a6 0x159c532856b14e2 0x44429e821b0352 0x83c0ff9028848b) (w 0xdd412283f7058a 0x179c32088e3159a 0x1b1c0f3853d0cb6 0x29940d48f03078a)) (q (w 0x29c40d284a70ace 0x278c26e89530ad6 0x44410d806b03c2 0x9162dc83b083ff) (w 0xdd67a4874507f9 0x6840e080b51431 0x168c1ba85dd1b7a 0x7fc54b824512de))) (q (q (w 0x15ac538865b0efe 0x3c0c1e286c703ce 0x13742b38a650352 0x44410d8d73099e) (w 0x25bc2d1813a816b 0x4ee53880d701ea 0x2adc33d83130b25 0x381c2c6864311ca)) (q (w 0x2d433e86e10276 0x130c4a982d1034a 0x1e8425384dd099e 0x86c2b58a710a7a) (w 0xf1436381110ace 0x26b205ac06b03c2 0x4ee10d806b03c2 0x1eec2f382171575)))) (q (q (q (w 0x1d520d0c5a3033a 0x2a5c40b859719c2 0xf941e7896f0342 0x19f4370813b1432) (w 0x1b1c1e287a10cb6 0x7842b58a710a7a 0x6a478182c500d6 0x4442b3821b14ca)) (q (w 0xa9c3a8413b816a 0x6a41e7820f0b2e 0x3447a841a1858a 0x19dc0d083f683ff) (w 0x1b1c32d80b50276 0x86c03581e113c6 0x381c16d87f280d7 0x106429b40b58f42))) (q (q (w 0x3bec26182e30fce 0x1e1c3c280b50a3a 0x1bb4721867d0efe 0x1e8432d806b152a) (w 0x44410d86c7078a 0x2d638b8bbc80d7 0x130c05a878d1779 0x86c32d86ed1df6)) (q (w 0xbd42cb40b580d6 0x205c5908dbd100e 0x35dc1838a971002 0x6747f0834f06a6) (w 0x16345328a710272 0x4ee1898a950f2e 0x1934153871f0ea1 0x172c6b989a3177a))))) (q (q (q (q (w 0x19dc09d896f0b72 0x1b1c32d87870cea 0x2d42b3856b0a7a 0x96403581110436) (w 0x254c67a898e8277 0x2a5c6bb81a50326 0x19341538e0d102e 0x5640ae8d731346)) (q (w 0x566189858d0b72 0x5641a983090f15 0x196c09d8427177a 0x29c429e86c70f42) (w 0x14642b38a650ad6 0x86c05a8a950f2e 0x4ee12c806b0222 0x109c2eb81590699))) (q (q (w 0x1dfc2c1845d0f9a 0x1e8432d82590276 0x15ac538853d0d8e 0x2a543cb856714ca) (w 0x1ac088821b016a 0x35dc4008a968277 0x25bc2eb819d0afe 0x2a542c68a7102b2)) (q (w 0x111c31e41598626 0x268c54b88eb0e36 0x16e41838d771266 0xd3c1a681a719b2) (w 0x1b8437881591432 0x4ec5628b730d02 0x1b1c1e2865b0626 0x29942b58a710a7a)))) (q (q (q (w 0x2a543cb858d0ace 0x1ac088821b016a 0x201c2bf8fd48277 0x5661b388171002) (w 0x254c4c782bd03c9 0x2aec0c381a50326 0x56454b87bb0bce 0x1b8437882f11432)) (q (w 0x2b145b986810efe 0x14f436383c50cb6 0x159c532856b14e2 0x2d454a87970b1a) (w 0x4ec03581110436 0xaf468481ec8277 0x64c4a9898f0bc2 0x268c6b98187034a))) (q (q (w 0x57615c8f7a82b3 0x25bc3cb815907f2 0x35cc2f387bb0f9e 0x694060895282b3) (w 0x96c1fc84a3030e 0x268c0ac82511e5a 0x25bc2dc85cb1ae6 0x2cdc3dd85e70f9e)) (q (w 0x5663cb858d152e 0x3a4c3bf86e91ec1 0x1bc4128867d0eae 0x56440b83c50f42) (w 0x1ac05a8a950276 0x15ac538856714ca 0x1b1c088853d0436 0x175c17a8f7a8343)))))) (q (q (q (q (q (w 0x268c0ae8e9283cb 0x6841ee81e50b96 0x1b1c32d8159102e 0x29942b58a710a7a) (w 0x2d454a806b0ace 0x2ef409d81110436 0x2ef403540b580d6 0x1ecc40e8c0c8277)) (q (w 0xe840a9868a82b3 0x72c7038a230736 0x1ac05a865b193e 0xae40f183c51e72) (w 0x38ac79241538276 0x15d40aec207167e 0x179c3e7896f0343 0x54c40b8a970f76))) (q (q (w 0x29c429e81e30572 0x1ac2b38a650ad6 0x2d409d8159152a 0x86c3d083c50d8e) (w 0x4460358f7b0222 0x1aa0a9c367100d 0x15d47ed41599ef6 0x288c34d82ef0206)) (q (w 0x1e1c035821b0cb6 0x1bc405a8b731e42 0x1b1c1e281110d02 0x1ae09d81590572) (w 0x11c12a8a791049 0x1704206862d1c32 0x254c4c7856b112a 0x68c0c88a7112de)))) (q (q (q (w 0x1ac50c81a70336 0x19e40284047830e 0x1e84447840f167e 0x2254206856b078a) (w 0x40a2028c06b14e2 0x3e459f838900b6 0x225420683c50cb6 0xffa02dc06b0ad6)) (q (w 0x2475d8f4f0d7a 0x1e1427e8cad00b6 0x14843338e190f12 0x61c1e287a10a3e) (w 0x225420680370ad6 0x263c023806b14e2 0x25bc0cc89530312 0x1a8c373405b80a2))) (q (q (w 0x375c05e82b716d2 0x2403d8db5007e 0x2eec0c383c50f42 0x10342b580470706) (w 0x4cc055806b112a 0x6644a98a7100b6 0x1444b78189131e 0x2d60648e78807f)) (q (w 0xfc04f8075070a 0x16c2de81330156 0x6240cc898f12a6 0x2254206805112de) (w 0x61c0358a710ad6 0x1460768e78807f 0x60c24c840b0861 0x16e26280ab0356))))) (q (q (q (q (w 0x147c194862b05a1 0x196c028805b074a 0x1ac54783c50f42 0x6944a98047030e) (w 0x6744b78193131e 0x2b3416e405b807e 0x41c4c7409f9566 0xc0a07cc03f0326)) (q (w 0x196c07c838504f6 0x11c0c3806b151e 0x64c4c781a512a6 0x3e601f819d12de) (w 0x1a140af86a307c9 0x1bfc19781251ea2 0xac463f82b715ae 0x172c2e684c50356))) (q (q (w 0x196c07c83a50a3a 0x61c03583c50f42 0x263c0d28953008e 0xfc0ce896f0326) (w 0x64c4c7810100b6 0x3dec1f2403f807e 0x382a02dc07f008f 0x45c32382d705aa)) (q (w 0x23bc33a885b1e06 0x299411c8b8b0bd2 0x2044d9853d085a 0x2c00880ed00a2) (w 0x17401f83c50f42 0x173454a858d12a6 0x1704538806b151e 0xc4c16a82e280a3)))) (q (q (q (w 0x3c0c6fe875f1c16 0x17a42a587870cea 0x2e2c365804681f3 0x23bc42d811701f2) (w 0x26cc532854b1102 0x163401f83c50f42 0x29c403585cd152a 0xbcc71540f98b82)) (q (w 0x44607a810381e6 0x10fc02e805101f2 0x1442ba811080a3 0xd45b9413b80b6) (w 0x3c8409b842d17e2 0x1442ba813b0a42 0x10fc02d83c50f42 0x40a01ac98f0892))) (q (q (w 0x40e07a805181da 0xa6453e86ab0295 0x1f401789e31d8e 0x1ac54784bd007e) (w 0x2a5c2a5813794d6 0x17743098dbd14e2 0x26cc532843f12a6 0x2a5c2f381368277)) (q (w 0x26cc532854b12a6 0x2e2c2518d6a826f 0x20409186cb030a 0x1ac1e287a1167e) (w 0x1f40234123887e 0x4dc1b98e350246 0x13409d8f7714e2 0xd6081803500b6))))))))) (q (q (q (q (q (q (q (q (w 0x14845b485cd1ff1 0x40c01a84290856 0x1ac1e287a1087e 0x1dc34c833a806b) (w 0xbc23b8b3f02d2 0x10b41688b730cfa 0x1e842908e071e42 0xd41d28575078a)) (q (w 0xe942ba811100d6 0xb8a01ac06b006a 0xf143d0809d1d12 0x1734023c9ad00d6) (w 0x28642ba82c90b96 0x11a02dcbbd01ea 0x172c2e68b8b0f0e 0x286403583c50f42))) (q (q (w 0x40e2168bbd01ea 0x3c8432c82f91c55 0xf14216805b0206 0x16e5de80f51432) (w 0x2c5c2e68789008d 0x3d402d852116d2 0x11e1e28a19177a 0x2cfc2ba85cb01f1)) (q (w 0x1747bd807700fa 0xd40d683e5131e 0x11c1f28051008e 0xe142c68394806b) (w 0x36ec03b807d142a 0x1ac547854b010a 0xa94054839c808f 0x1460d880d30c3e)))) (q (q (q (w 0x2da202dc04d167d 0xbc0168f7b0da6 0x2d605a805b00fa 0x3e603e8f7b0a25) (w 0x1a2c08b8aa3008d 0x299429e805d007e 0x3e42b58a710ace 0x25bc06f80b5085a)) (q (w 0x371a023c2f3006a 0x3c0c54a898f0bd2 0x28640d4858900a2 0x278c040858d05f2) (w 0x3bc18985871c0e 0x4427e804708c6 0x299453880f900b6 0x159c2b5842d0852))) (q (q (w 0x196c01a80b50a7a 0x168c6e34035807e 0xb8c2c48313152a 0x11e2f4854b058a) (w 0x19c47c8ced1065 0x238c08b8fdf0416 0x2a5c381809f10a2 0x3bc59f80410d6a)) (q (w 0x3c0c2f4804701ae 0x25bc5418a310a96 0x3f1453e86ab07ca 0x1ae43d089b714e2) (w 0x29940d489e3058a 0x2a3c16286b9050e 0x196c174803f00d6 0x3bc1c24047806a))))) (q (q (q (q (w 0x14603589b30bea 0x29f433a86bd02a9 0x440048ffa80b7 0x10841e940098cb6) (w 0x106c2908f2109fa 0xf1432d80090c66 0x1b2c4d6400980d6 0x2e32008c0471432)) (q (w 0xf1404e866908d2 0xfdc4f1406780d6 0xf14008843300ce 0x260048047006a) (w 0x2e32008c04707ed 0x1b2c04e866908e6 0xf14004801113c6 0x3b0a004c03500d6))) (q (q (w 0x3dea008c5e70e06 0x103421c80478d96 0xf14538856b112a 0x19e004803500d6) (w 0x2062188db90b61 0x1a2c41381e3046d 0x119c2d884e70162 0x159c1f784390e0e)) (q (w 0xd403583c51366 0x19c3188fe10012 0xf142b380810d96 0x2060338631006a) (w 0x1e1c6b58ed90e51 0xdb423386e91716 0x2747148fea813b 0x3dec36581c90102)))) (q (q (q (w 0x1e8409c8fe1177a 0x2401a806b078a 0x902040c0670c62 0x7740ae864d03fe) (w 0x1de47fa82191db2 0x2e2c5c6836d0f0e 0x196c5de8f7b0d96 0xd403583c50f42)) (q (w 0x25bc2e5809d8012 0x3cbc4a940818102 0x9a058c28b0532 0x42013c06b07d6) (w 0x2ad2008c7ad0a96 0x3484253898f0bde 0x56c07984310162 0x29944d9856707d2))) (q (q (w 0x1aac3d687030022 0xf144f1802714fa 0x2401a803f151e 0x2a5c2c68a9500ce) (w 0x9e03583a50102 0x29942b383e90869 0x2e2c33a8a7d0022 0xfc54783c50f42)) (q (w 0x163454a8067006a 0x1ac1d28081152e 0x9c5de40b18b96 0x9e00480b10d96) (w 0x4436e86cf14c9 0x2d9c4958acd00b6 0x20454b802712de 0x2a3c1e287a10b1a)))))) (q (q (q (q (q (w 0x19c004803f00d6 0x179c55d4011952a 0x1dac18c40278f76 0xf54736405b9576) (w 0x250c181896e8103 0x2854189832712a6 0x2acc55b88e30cf6 0x354c1c18081119e)) (q (w 0x2a3c54a86310f72 0xadc7bd40818a96 0x337a058c1b1018a 0x2c441381770e46) (w 0x24cc4758a1512a6 0x263c1bc80810faa 0x2a5c02d85dd0bd2 0x1e5c5478631004e))) (q (q (w 0x9e1ea854b152a 0xe1407983d11ef5 0x9c2d1896f0aea 0x11dc23486e107e6) (w 0x2e2c33e825d11c2 0x196c33a86bd1d8e 0xd401f83c50f42 0x29940048a9500d6)) (q (w 0x9e03380110876 0x2acc5a78c510a5d 0x16e2f2870507c2 0x3faa040cf7b0011) (w 0x2e3421f846907fe 0x29da058c6cb00d6 0xd408380b11fea 0x20401380110876)))) (q (q (q (w 0x1b8c5f78dfc8103 0x210c03840b58b3e 0x238c45a81171b42 0x235c559859f10b6) (w 0x13dc06c8ced1bd6 0x2e9c2f48003000a 0x2ae405a40038a96 0x162f4854b1e46)) (q (w 0x1f3c46e809d12dd 0xf543b58a9712a6 0x1fc429986dd00ca 0x216c5598acd022e) (w 0xd401f88ef11c6 0x152c0358a8f152a 0x17a40138f0314fa 0x29940338081131e))) (q (q (w 0x3dec36580110876 0xadc0d040718012 0x3684515895312de 0x2a3c54a801d00e2) (w 0x263c2f4854b00d6 0x10ec53280670102 0x3dec3658bbd0022 0x15d41c240718012)) (q (w 0x168c058896f1fea 0x17e441682e10082 0xc7bd85e9006a 0x1445a840105e6) (w 0x2a0c51880090f2e 0x263c5d38a7d1f96 0x1ac5478a950102 0x9c78180670a96))))) (q (q (q (q (w 0xfc008843b14ca 0xc07180708007 0xadc0ae40038012 0x308c5de84bd12a6) (w 0x2a5a002c54b003a 0x2ef43b58f3b15de 0x19044718ab30a66 0x141ea8feb094e)) (q (w 0x152c01a803f0f42 0x29f40358a8f00ce 0x15d400481f71e06 0x3dec36580030b9a) (w 0x3d6450c40058012 0x408a008c3130636 0x77412040278662 0x2c545a4822b03e6))) (q (q (w 0x18f456c81468083 0x1db43ad82d880e3 0x2b340a1829d004a 0x23bc471883d10c6) (w 0x2fc0fc8e0e8103 0x24b47f5809d8452 0x19044a984a7056e 0x2a5c02180811cc6)) (q (w 0x1c42c68add0fe6 0x8ec071801d0f42 0x1f24393811906c6 0x3dec36580270082) (w 0x7dc53e800512de 0x2a3c01f80670a96 0x196c01a800300d6 0x272038c009177a)))) (q (q (q (w 0x4415b8feb0086 0x16344a984a70fe6 0x1e8431e8e630c82 0x19c2a58009007e) (w 0x9c4b7806b151e 0x1b2c02087c90476 0x46001865b006a 0xb2c083812d0709)) (q (w 0x19405183148087 0x5d47e5811704e6 0x219c021898f02e6 0x1c400888ef10b6) (w 0x1043e487270232 0x3dec3658bbd004e 0x2a0c32d800512de 0x400e8035007e))) (q (q (w 0x2a3c033854b01c6 0x240fb8a7d00d6 0x38ec5de40058006 0x142f385dd0012) (w 0x1a2a002c00300ce 0x29944d9843b0b9a 0xc004801d000a 0xfa40238434800b)) (q (w 0xf1421d85671df6 0x460018009006a 0x8dc15b81e302b9 0x27c4718e6312a6) (w 0x2a5c06885e70e06 0x10475f87c90e4e 0x2ef47bd86cb004e 0x19c2a580350cb6))))))) (q (q (q (q (q (q (w 0x7dc53e806b151e 0xc004801114ca 0x10e5de8008804f 0x278c249892d09cd) (w 0x231435286ab0866 0xd841ea82670dbe 0x1dac3e183570a5e 0x3c6414e8f310ed2)) (q (w 0x2a5c31280ff0e06 0x2a3c532854b0c62 0x2b345a78ab30bba 0x194c7bd40478706) (w 0x2634563828304fa 0x3ba42038d5d0812 0xe0c02388131332 0x33b441688930086))) (q (q (w 0xf1432d8ab31976 0x152c00280351462 0x3c0c53e806b00ce 0x2994001800903ee) (w 0x1601385dd0022 0xcc47bd86cb0081 0xd43d0865b15ba 0x18f42c680030012)) (q (w 0x29942a5800511c6 0x19c01385dd0022 0x1060048bbd007e 0x6c436582b710f1) (w 0xd41e28bbd1ef6 0x254c001800903ee 0x238c32084a71cc6 0x2a3c532854b000a)))) (q (q (q (w 0x3fc2ee803f00d6 0x18c400880270082 0x205471f400580ce 0x9e2f78d0c8023) (w 0x210201ac54f02dd 0x16a4384403f8092 0x21d41b283fa8083 0x11e13885da8087)) (q (w 0x1eb469182690bb5 0x1965ed82e68093 0x19e6ad871b0a05 0x2992038c0d705cd) (w 0x268a040ca471bce 0x1be412a409d8c0a 0x28e0168c40813f 0xc4c058c6370109))) (q (q (w 0x3663de8450816b 0x3e654a859b14a9 0x3fe087816312e1 0x40e34e8ff30d3d) (w 0x212087c4bd1ddd 0x11242e9411183c2 0x119457c4119887e 0x4b619587fa8247)) (q (w 0x21209bccab0861 0x1abc06541398456 0x50e35380ca8277 0x2b0a0a5c7bb0845) (w 0x89c0424155858e 0x377c248875482b3 0x205c6ab871510be 0x3124799415b8d76))))) (q (q (q (q (w 0x13a20aec2970d76 0x58e30e87e10efe 0x205c38a838d02b9 0xeba0aec9b11bbe) (w 0x26c435d815b1c4a 0x201c3bf877702ba 0x56e40b871506da 0xaa20aec7951af1)) (q (w 0x6745ca40e181c2 0x1acc53e41698b46 0xc8462f41738d52 0x149c0bf815e82eb) (w 0x69c538415f811a 0xf9c0b0417785fa 0x20c426484d509b6 0x2a4078808d1b6a))) (q (q (w 0xdec177827714ee 0x3c40af40a9858a 0x2a44e1833314ee 0x2a40c8898e8153) (w 0x2a617e818702ee 0x41c08084b51251 0xb1405481a3128a 0xbf40cd896e8153)) (q (w 0x125c3f940a98152 0xbf422788bc81e3 0x2cfc0afc3ad1752 0x39ba0b0c385088a) (w 0x1a940af4177836a 0x1c20afc3ad1386 0x2bdc696850f0626 0x1ea40e840718b36)))) (q (q (q (w 0x39c287417f8f4e 0x246c57b80710323 0x5fc0e7859b0f6e 0x2ea2038c7910aa6) (w 0xe140cdc9c7182e 0x2cfc1d68d4f0766 0x246c57b81908343 0x166c03887b70a02)) (q (w 0x22ec2a987910342 0x58448b8d4f076a 0xeb459f817f02be 0x6462d1823280e3) (w 0x267c370831d0cf5 0x7343648fa50cfe 0x241c0c88ba90f42 0x1c46a783b3070a))) (q (q (w 0x2cfc0b08917075a 0x57c3db891b156e 0x196c45c855d02fe 0x58448b83ad00e2) (w 0xecc1c2819b167e 0x1c659f83ad1a9e 0x2cfc038878f0335 0xecc1c28d4f075a)) (q (w 0x57e72c88d880e3 0x57a0b0c6cd0109 0x13041a4415f802e 0x64624986e882ff) (w 0xd220cdc22f0691 0x3cc1a841a183d2 0x69e21f849e8347 0x18e2003c501000d)))))) (q (q (q (q (q (w 0xdc438841ab8ad2 0x3663ca80d88393 0xd220e5c3710905 0x1ac32f40af815e) (w 0x73e0db8bce839b 0xf5a0e8c7b50691 0x12241a441e18a8e 0x7a63e283a883cb)) (q (w 0xd22089c7af0225 0xb1481441ed833e 0x5ee0bd834883ff 0xa3a0e3c795038d) (w 0xf341a4420b902a 0x85e2808560841f 0x60a10cc23f0fe9 0x1ec402d4183835a))) (q (q (w 0x126136804880b7 0xd2210dc61b0949 0x6c40b241fd83fa 0x6be3d681ae82cb) (w 0x2fda113c1b10825 0x108c49984ef0a7e 0x2b22115c3490f76 0x8be27783490f2a)) (q (w 0x212119c2ab0109 0xabc0424237855a 0x76e0ed8084847f 0x2120ecc1d90109) (w 0xadc0424245853e 0x96615c808484a3 0x212134c6c90109 0x1b2c042426d8d7e)))) (q (q (q (w 0x9de361808484e7 0x21213dc6c50109 0x854042428f8576 0xa5e1518084842b) (w 0x21210ec21d0109 0x1e4042407f80fe 0x1ce039808480f3 0x21203bc0770109)) (q (w 0x7cc04241df83be 0x7d60fa808483e7 0x2120fdc1fb0109 0x78c04241dd83ba) (w 0x1f603e808483c7 0x21210fc21f0109 0x88c04241f983f2 0x88611080848447))) (q (q (w 0x212114c2290109 0x81c1024085844a 0x81e3d68648840b 0xe1459f82ff04d1) (w 0x14040888682844b 0xa7e12c82288533 0xa6617f82f70531 0x1c611280710766)) (q (w 0x2cfa112c1fb0d3d 0x288c135407180e2 0xa6e1b6829a84d7 0x1932151cb9705dd) (w 0xa544dc42a583e6 0xe8214ac0370c1a 0x1e8434242a784b2 0x35c18982908553))))) (q (q (q (q (w 0xaae08280708523 0x1d2c39842ad805e 0xade28682e6855f 0x2c1a15cc2690ea1) (w 0x8c00f8ae30ee6 0x90200fc7990042 0x2c6a010c23f052e 0x23ec0d74023858e)) (q (w 0xf247a542bb927e 0x8046f342d183c6 0x27216bca4714ca 0x434375409d8c16) (w 0x13e42e685671672 0xb760fd8cae85b7 0xb9e37783cb0d01 0xa62174c4f91ad1))) (q (q (w 0xf2c35287e50cea 0xbdc08842998ad6 0xa6417381a7196a 0xa66352856b0886) (w 0xbd612c88210ead 0x10fc181cef50449 0x2a3c35b85bd05d2 0x15ac5238443034e)) (q (w 0xf2c3d086a50cea 0xbd45de41a78532 0x134c17386ef0222 0x29f40b986b1151e) (w 0x1a9414c8a47034e 0x9a43ab41a78ad6 0x54a14cc2591042 0x1d0c7828a970e02)))) (q (q (q (w 0x288c12341539386 0x91e3c389c30412 0x206454b8fc70069 0x3e7462b42e794fa) (w 0x9445e682f592a6 0xb9c0a9824711f6 0x19c479081e303ba 0x10fc18786810efe)) (q (w 0xf6c0d3853d0886 0x1e841748a6514fa 0x15ac52385bd0796 0x11dc2358299151e) (w 0x254c7ce8cc8860f 0xf6c119825102a6 0xc26338877f148e 0x3e740cc84bb17f9))) (q (q (w 0x26404a896f12a6 0x3c8406b8309048e 0x29941ed81a70a7a 0x16f41e587a105d2) (w 0xa64547856b148e 0x21ca04ac47708d6 0x2664e1809b0376 0x19ac1d083670c5d)) (q (w 0x7741048099037a 0x2541548109043a 0x29f44e18443087e 0x16f41e587a105d2) (w 0x11dc23582990ad6 0x13f44324095860e 0x2164052809980e2 0x11ac3d083cb0b7a)))))))) (q (q (q (q (q (q (w 0x3e7425d87c08137 0x87410f809b12a6 0xc1c29e82a90212 0x2a3c01a85fb131e) (w 0x29f423b846b0532 0xba4532856b148e 0x2a5c2de83cb0f42 0xb9a04dc0951032)) (q (w 0x25404d8f210066 0xf2c3d082e914ca 0x2a3c2b58a470b7a 0xce23b846b0532) (w 0x26204ac2f5148d 0x1354062807900e6 0xf2c3d081bd04a2 0xd9c54440998b7a))) (q (q (w 0x2e454b85dd0e02 0xf6c4e18c4f0a62 0x1241b7409b9566 0x1eec10884ab13f6) (w 0x1be454a8177152e 0x2a0c22986e108d2 0x1f0453e40a59462 0x392c38080b88213)) (q (w 0x11e43308109152e 0x26c4c78ad7014a 0x29f41ed89c30a7a 0x2b345a78ab30976) (w 0x36743a18a96814b 0x125c330864b0ce2 0x1bf40ee84790d0a 0x229c55b8b4f014a)))) (q (q (q (w 0x10fc39780951152 0x291c53e83db0a7a 0xa62052cf9d12a6 0x11e2104c4d30dde) (w 0xce1e585bd0066 0x1e1c338800702a5 0x4445a78685092e 0x11ac04a80a5114e)) (q (w 0x110c019866118ba 0x29f41ed81a70a7a 0xf2c3d082e914ca 0x2a3c2b58a470b7a) (w 0x42454b40338412 0x229c04d898f02ee 0x254c7ce80950976 0x2645238a7d07b6))) (q (q (w 0x11a437c86730dfa 0x14f41048a8f0066 0xba453281a70ad6 0x2842de83cb0f42) (w 0x2660fc82ee8067 0x26413c804d0441 0x3dc077807103f2 0x16bc28a8629058a)) (q (w 0xcc50c80a105e2 0x302019c7a11386 0xfa025c0c50096 0x2afc347868d04de) (w 0xc945668b4f0e06 0x9aa04dc6d1062e 0x88406281f30122 0x2d5c20f40a584a2))))) (q (q (q (q (w 0x54e0fd84368213 0x8820d3c1e30445 0x36e4799421183b6 0x17d43508916843b) (w 0x91e7b18e20843f 0x28fc2a8847114b5 0x9ae2ad8a4d0ac6 0x91c6dc85b90255)) (q (w 0x9ac799412b8e16 0x296c51f870b0256 0x156c2a88563149a 0x9ae538853d1362) (w 0x4e2137c4d7017d 0x9a4114428f851e 0x19d40f18bfe8533 0x16c421842a984da))) (q (q (w 0x3ccc67e83bf0d26 0xb9e38584f91b72 0x14617383f100a1 0x158c51f806b14dd) (w 0x107410e42e794e2 0x87a10ec70b077e 0x87610e8e45009a 0x14610e8e4500a1)) (q (w 0x14451f856314e1 0x1a2a028c26b0a7a 0x1544538421d98da 0x29c2028c05114b6) (w 0x144526821f8ab6 0x87c1738a4c80a3 0x296c51f85f5047a 0x293453885510ac6)))) (q (q (q (w 0x1c210fce45043e 0xc4051423d821a 0x28e11f81388063 0x8a2135c1110c51) (w 0x14ca173c1fb04ee 0x88a174c535090a 0xa3a17ac2ef04f2 0xbfc0f9428f80f2)) (q (w 0xbdc19c80d303fe 0x1ad40be43079362 0xa6a0bec36d058a 0x56e0ad89b1060e) (w 0xce406981f303fd 0x14dc233848683ff 0x1f143798b430fd6 0x1c741c643078a16))) (q (q (w 0xa4c183853719fe 0xc2660382f7019e 0x31e10a80c70041 0x57e006801302bd) (w 0x1dc0b081f9053d 0x9040ec8138842b 0xa8a027c1f5009e 0x7220fac71d03e6)) (q (w 0x1dfc72e41c98afa 0x185c04f8ac68547 0x27e09781e90812 0x3c00a801900e1) (w 0x7a62e185b3025f 0x19f472e8b531df1 0x38c4186877f0042 0x1bb43e9815f1636)))))) (q (q (q (q (w 0x28a2186c2690f36 0x8fc3ab430f8c16 0x8f211fc2690de2 0xb7a11ec95d09da) (w 0x257428d823d01d6 0x9a40888680847b 0x8c6118823c862b 0x20a11ec5650659)) (q (w 0x544834083805a 0x20243e5800f0032 0x88a007c60d0022 0x31a40974015809e) (w 0x1824645812e8033 0x13e2b281b51052 0x159464581510031 0x5460ff80b08033))) (q (q (w 0xe6c28a81d91445 0x9920dac25903fe 0xc660ee8091046e 0x95e12b825d0271) (w 0x145212eca9b00a1 0x77c172431b83b2 0x7e4039822085cb 0xca60c98762863b)) (q (w 0xc6e28583470635 0xbbc0f985370161 0xbdc162831b0d2e 0x282a195c0d5104e) (w 0x1504058432d93b6 0x1c84531432f81aa 0x2602198c0cb0b36 0x28ec5298a4b1326)))) (q (w 0x12dc19443398662 0x285c4bd859b0f52 0x286c5058a111412 0xcbc65b87e505fa) (w 0x3298216 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,138552760934520),(2,14295834744),(3,106114818875444),(4,117111478222900),(7,633902378027459205013593112629),(8,1148550411231813822),(10,574460399773021121163970379816),(12,9445818456958974992544),(13,869261256052768820),(15,1866192151478474986872263139205125),(16,1085469776657268776),(17,9335137989766125912128),(19,14093884494344469569567),(21,4575283464424686755886),(24,9002984003701568512133),(25,8486515703133859586168),(26,4685981958111276752969),(27,123709488275657),(31,32039153918680209994088487),(32,14020088513048594620445),(33,69521536649081426923864264),(34,342312608973602825),(35,7464813136390581461053062255345711),(36,115465624213968196416708655),(37,7674638256168252833927),(39,77380144799407923139190943),(40,140202765713497),(41,140202833830081),(42,113260906135695),(43,8301998720050741059670),(45,1022572628441514911766288195663),(50,56497139194321473627217513278241013812),(51,42540468476319232471564049845004607650),(53,16174981321),(56,9798992004),(57,79723788034088),(59,110510113611816),(60,79723788017704),(62,110510113595432),(63,110510650499112),(64,103371053684300245210218584),(65,900801848755167366),(66,8560081975006121230376),(74,812149117375392979105583136838),(75,2576175538225075449395465035399212),(76,104465551122472),(77,4605276767710550553746502573301605827351060520),(78,1013432526134935672),(79,633902378470248616777636913314),(80,1843241),(81,8892375573760316604456),(82,4219219091986647674909079161077800),(84,4362502177),(87,572004987136606237),(88,12616892456),(89,131402243891334),(90,4094066728),(92,124825649627337670391423046),(99,77077913128307841010253864),(101,66527433515093),(102,123703179010133),(103,9408979020801700765858),(105,869298643609600052),(106,1966243),(108,1711436583985127484),(109,9408920465210451706013),(110,15237379929192672763923),(112,37783396443445744883957789),(114,12987070831177165832221),(116,1085494517682479270),(117,86321663205428),(119,117107988783156),(120,76473561164703737054724260),(122,117108525670452),(123,117107988668468),(124,1135023662383767645),(126,116558702747701),(127,1135023664799686749),(129,631419546256495281921452195974),(132,59485407275125939122071918614072049702),(135,106389641527147773028442129),(136,11073388584),(137,14093884498192559169583),(138,13422501975),(140,1008927826794635420),(144,77078024029469556333707426),(145,172883050861806457100675712488001159561236),(148,77077913371531360362569890),(149,631415616694129672019758039197),(150,2576168112700828914875934930763838),(151,14631420108),(153,1013431426489106552),(155,596752993362621062023832731781),(156,1044931881580167208),(157,544992185599828009),(158,139101174472756),(159,14020088513050675093573),(160,76473561187221734990135458),(161,544997684231725141),(162,1148557009576534189),(165,14020097521897116704797),(166,12684894363),(167,32038895686787773401235486),(168,106113744142376),(169,124830113842981351730110504),(170,9335137989218047819840),(172,1044926384022028328),(173,77380661380304527504121952),(174,2576175533993429211837846218080287),(175,1335420),(176,132506789158952),(177,77077913376038259464462529),(178,4462608014786254088084278891085960),(180,309521886338924837562961330205),(183,38387564200847579227545673),(185,126451421356105),(186,314474552157359355011633750036),(187,9408852908468268966047),(188,65289853509024612403445893),(189,4685981954812272091189),(190,9445881516148374601780),(191,186922815889437),(192,1693419987257696329),(193,549703714644382320567417708686),(197,386578382959305066761281567924922548912145),(198,23295358739314980153220006005662838174484431708293),(200,122610379268216),(202,1148540514956050552),(203,314474552710815725917550682143),(205,1531277205459083317),(207,4612217496515570737183),(208,4685909891720541372436),(209,8043753310768690602117),(211,1044931881714360360),(212,1892404),(213,9445881507353758081184),(215,945894393560867997995703713862),(217,309514329519480530407497400349),(218,77380255551917861382815784),(225,262470492037476332793191841836),(226,1315075283132653572),(227,102763306790159455309414420),(228,77078319244919384315232309),(229,1148555360107765935),(230,9408979020802237415476),(231,1153027618351849617),(232,3579091736499086163988),(234,1080981019094589574),(235,1044962122311327879),(236,95118829191208),(237,95118829854760),(238,11611185192),(239,90718635196456),(240,436896997912944672),(241,11074052136),(242,4685909894469455093780),(243,1085495066699866164),(244,139103322218702),(245,11074052148),(246,531478088182833183),(248,1324083581899038726),(249,11745419304),(250,9445881516148173168680),(251,139103723774005),(252,11208286248),(253,15503515688),(254,4685909892270431838240),(255,869298642803392552),(256,14362935385),(257,1080950232232017972),(258,1035923583015108649),(259,63473212974265539158703144723340951583),(260,1085491219013312552),(261,9408924968811555553442),(262,116558702747783),(263,572004987136647197),(264,6494033127949890265128),(265,35062649212482430412857364),(266,1085478024067997736),(267,1044942876696543284),(268,77078245453459833969295547),(269,631421964071209484638166966429),(270,604181238061297200777728794677),(271,15033172057),(272,792724804889280552),(273,1044931881714614312),(274,1044962122311188520),(275,4503172834296305406181793753940113),(276,1044931881714384936),(277,4685909891720541544477),(278,152464114477142015958780081212701322723377),(279,12544200349122673844244),(280,64986847133223522392244252),(281,106114751766568),(283,97318390079528),(284,106389641527147773028458513),(286,77380661335269082463379663),(287,1153054009718054952),(288,102266259734690),(289,77379554490087315307241629),(290,106114751782952),(291,7969952819826344042629),(292,7707625169459441195323813080907780),(294,131953408917636),(295,1207024624592855044),(296,106114751537192),(298,131956026753228),(299,1067480666646577192),(300,132504104607784),(302,9408848400470057623641),(305,1148535560240545856),(308,16175145000),(309,9932537896),(310,15638257704),(311,72845344589564887233036424),(312,13577312602188096593959),(313,15638011944),(314,8265105231898489978976),(315,132506789404712),(316,105016045478050),(317,128108608430120),(319,314474553079750605192651513876),(322,77078356138423477673304226),(323,16107888772),(324,8560302678328783478946),(326,1022608598670405184976264560727),(327,8892375568811239186472),(328,467986371948885400011705876565),(329,1148557009375387855),(330,77077507516134644235378822),(331,132503030849576),(332,1085464278360719400),(333,77380661380307826039554210),(334,14093884496544566927454),(335,8892375584755567099944),(336,126458199482487),(337,1139548710609158308),(338,7121294484601553788968),(339,9445818439365110792232),(340,127007888285736),(341,14429503620),(342,118208574070918),(343,1135037412252459180),(346,77380587593332631719485585),(347,7859159749997756579892),(348,8892402629995650220072),(349,129359748680723983330164806),(351,1153061707037786271),(353,77380587377136757714043042),(354,1466420),(355,1157564208629350464),(356,12013690932),(359,7748786679091591310113873104453710),(360,623994323909203091398962749480),(363,12618536826696807276638),(365,9335020892328396300408),(366,1148544911525953576),(367,103365100077108),(368,29319919527920164951080992),(369,1098981675118002228),(370,9002812830076719497256),(371,1085494515601571880),(372,12618104419557713789007),(373,8892402629996791210129),(378,70124671208640358487703592),(381,14227767337),(385,70126220951341723301773352),(386,127550664253477),(387,77380661434357069687046196),(388,633902378470253120373841141824),(389,1013427578130890780),(390,633901773564549400448321781800),(391,77380144799410672119767247),(392,68010121097625910757654649),(394,1085497265722130472),(396,8707709974639147098152),(397,139099831173160),(398,792723704102576168),(399,1148550409084076192),(401,70125999540869944015339652),(404,23386869869016551255932256198867116397934066171944),(405,77682892830704585103319080),(406,7896161332229927927872),(407,9445881522748597370920),(408,2676380738762994595749521221633645768050647072),(409,851275997957562420),(410,139100906020916),(411,633901773675301922482066571421),(412,21924911028292467603512095687508950419222943170592),(413,106115556941876),(414,127006546477231),(415,1085495618804056136),(416,1153061707238858875),(418,1531277205459083284),(420,8322211925),(426,139102583947384),(428,8486515701484524347494),(443,140200551743650),(444,1148522919883980959),(446,9002970472558433034292),(448,1148555357825917087),(450,131951194325124),(454,1153061708313092311),(455,9408924967160811634740),(456,7708187196958725059795520710180941),(457,126037490127088239315165252),(463,584374801858733919802578206857),(465,12987079838376689074207),(467,983027758704023977209119711236),(469,26643054691),(477,132506252222623),(478,1459212463857246212),(487,106115691200564),(498,117110941655092),(502,1139528367697559616),(510,9445881516150320627874),(511,1035945575865442438),(513,7852449877),(514,35666890756857810747916317),(515,140204712779969),(523,1148550410023739551),(527,4464634540025174442057),(530,1022569908321504767206524207113),(541,120960709206217),(542,38388006967746292936794197),(549,13577312605488242360365),(550,10330915319998239211528),(554,1044942877569163397),(555,99135754550050072937701446),(556,626470506366829754536063942801),(559,267918462341900339491128155121293832769617980440084486),(560,703177750449056501326776868884),(566,13422501973),(573,990910129816969349),(576,1098981675117879348),(581,56826647010265992777517147404009750537),(582,2535593389368158013299577647177748),(583,9445881505702007373986),(586,9408875425917187055816),(587,138004548583588),(590,77379554458553868021375096),(592,14966702223),(598,140754602909855),(599,7748791630851748451635522590867503),(602,97867072053300),(607,2271892346101135253292025345753104),(611,1139543211641413805),(613,130568600618777928190623764),(624,309511609325593316669022961676),(625,1139543209829343394),(629,131954751193220),(630,95118292983860),(640,2007092),(644,16980385985),(645,16980549684),(646,16443416628),(647,12544200349672429617172),(649,127557644099636),(651,2352999702199755993894608833871892),(660,9261364524272049627284),(662,945889557857643573877366472783),(667,1139514621251829812),(668,1787969188669833225),(673,1098981672164982836),(676,97866468073524),(678,124807187562548),(700,2292184664666116030829683314130976),(704,990910129816895621),(711,1148557009375371469),(712,139101174267956),(726,2150173130585465956269840052797468),(744,1148557007965921332),(746,1135030266232471708),(748,5192774751752854308511208962228240),(749,13208422760010325221414),(751,11611119668),(757,116558232887380),(761,12618104421207048380447),(764,262474421489161483201370275844),(767,2150173131189928875084353894891550),(768,2555846082366163931527589801771038),(769,2555846082063747991168796903096350),(780,1148548761762906278),(787,1148538315798208669),(799,314474552489441279634735104029),(802,292188911588520834529724375060),(806,869298643609600157),(810,1044962122311213191),(811,139102516387892),(812,1044959371853865012),(814,900809544128471145),(817,8302025744948517314766),(829,1711436585126035516),(832,129757942939812),(835,74055192953587822306640072),(840,990910679572701236),(842,108205022599515166208704582),(843,140200551743609),(858,140200685658164),(860,117109934825524),(864,137999716352052),(871,968343746926878815),(875,309521886043736398337828888605),(876,14093884496543895789647),(877,124826276857169123925016614),(878,14093884498193834369118),(895,1135039063399170220),(901,1148536116775346377),(902,9335043411426850447508),(903,64684652355611592850325589),(916,1080995317645164718),(917,76473450380641657678979229),(918,1144045712428351662),(925,13577871053491706396720),(929,108203546837467422681391177),(931,77380144830929270763659426),(947,812120101089475198925517660165),(954,124826092412252981700476978),(969,555399311138960866491448108291436992266271),(999,37783433305411993647620125),(1005,812122821726039217393512292420),(1010,1080990367828877417),(1016,1540284404713701407),(1020,1013427578131185728),(1023,9408852906269715611783),(1024,9408924967160811716770),(1025,14227873881),(1045,178283314408939000453610389508),(1047,309512818362206001125912772628),(1049,1842008532686258180),(1056,32038674249289998237229062),(1059,81304430810679363213336642),(1066,3449191),(1069,3547417),(1073,3547421),(1077,3252517),(1078,3252519),(1079,9408924972660920164514),(1086,108203214755541697383882799),(1087,4685981958111478079561),(1090,3416373),(1101,2695489),(1102,3252549),(1103,16912449657),(1105,2064508),(1106,14942340130748496445506),(1110,3481929),(1111,129661131472797063147208712),(1113,876630),(1114,14610298737421724516418),(1121,9408852905718483009695),(1122,1139516821281816738),(1123,262474421489152474352848510994),(1124,279808000370424893023302664236),(1126,287229897655069168270947024904),(1128,8486403099393105141824),(1130,3514711),(1141,3514721),(1144,56494542842844045061542538519756570630),(1145,871586562342371328102878609440),(1159,3481969),(1160,5760439563852157033776580529463316),(1162,62569327476838052316414088),(1179,11400659861783307993150),(1222,77380661434356521609183406),(1227,9445872497402972487837),(1233,119860593524856),(1245,8892344072204908036229),(1290,12987016787981905887249),(1297,106115691282594),(1302,9445602263832338890897),(1306,117658348593286),(1316,68010120926460533521105029),(1339,10671390840),(1359,103366958043227526810714191),(1365,9445872482558760181905),(1369,3383639),(1371,3416445),(1373,2535603292888878138225496202870816),(1375,14093884498193834369086),(1377,1153060609002791125),(1378,132504910110884),(1379,9445881522748330311893),(1381,1085491218207752349),(1382,3383679),(1386,5192928283521582371481575832928444),(1392,725145517147291678),(1401,1157494381789249600),(1403,3416405),(1404,2352999702804366491168061698342932),(1405,1049444271125954600),(1407,9445818439363231735965),(1410,3449173),(1415,9445881522748867313852),(1416,34155954870293305093595168),(1422,139104663568468),(1424,8265145769249180598430),(1433,77380144848956865694474416),(1435,17046626391),(1438,9445872495206566863053),(1439,80273342496888),(1442,3514709),(1443,12618036865563303231561),(1447,3383655),(1452,1153060608667254963),(1455,703187724824897537175839735820),(1458,38388007003775639376035900),(1459,14020097521897922011165),(1461,53198639728292136364343429),(1464,1099005867595538637),(1467,3449175),(1468,3137879),(1470,3449161),(1471,2892105),(1472,2109610786955935926285395525107720),(1474,12987016787981905764384),(1480,314474553264218049226603929629),(1481,2535603292888472296343975930331168),(1482,2535603292888472287334577115463712),(1485,35062427847049946270531604),(1491,37783285731457754704044064),(1494,12987016787981905764417),(1496,102762974757773327792111636),(1499,14020097521899197399100),(1500,2535588435190149223542019976560672),(1502,1572917),(1503,309521886043754414385807376404),(1508,1148555905367113890),(1514,3121493),(1522,12101573072442572193833),(1524,14020592917858611003484),(1526,37783322674486047780020244),(1529,109960827576452),(1530,14020088509750529646652),(1532,77379554490085665703985309),(1534,257518127491198472072242298888),(1536,105563586043937),(1539,140204713058492),(1544,1148548761561579679),(1552,7674638256168252850185),(1553,29319919509905216216023072),(1555,1153061709319749822),(1557,309520072839514945129158246432),(1562,38388006895680449608409117),(1563,14020088513050473570349),(1564,96718234826099057001496593),(1572,9445818464106941358256),(1573,102763306749625409193877524),(1575,12618144960200697258015),(1580,14429487224),(1582,1013429776952729720),(1583,314474552157359355011298205716),(1589,68010268680581851062206621),(1590,9003002018649834406021),(1592,16443228326),(1596,76775645027646455489609894),(1597,1148555359034204353),(1599,869296994543485073),(1601,13245293718063838543942),(1603,8855473088856117289024),(1604,77379554359460933263442077),(1609,972894623742074901),(1610,8781442908838572581009),(1611,1139543209829220512),(1612,127006345150639),(1615,1153054009516957872),(1617,77380661380305077797257391),(1623,140200686010534),(1625,1153061707843117231),(1627,138552693170293),(1632,9003056067339632058501),(1633,702630269400358997),(1641,14020376746176210174044),(1642,16040476847),(1649,106390158108042179712901137),(1651,869296994543140880),(1652,14429388830),(1656,77380661434342775969005688),(1659,1148557007630377119),(1664,62871559003799854209179781),(1666,1148557007965921437),(1671,118210385412126),(1673,12987070831176964505632),(1677,85769960726549),(1700,9003002018100078477460),(1703,108312969494662),(1704,1585320401457192977),(1708,309519165997544756919495245870),(1709,8043748802220925706402),(1711,1076480171736399992),(1715,1153027620096835759),(1717,1148548762098712766),(1724,2576175539736011340464119670374431),(1728,12987070831177568526368),(1745,7969916788280344584325),(1746,2576168111189302646921681728897056),(1747,14093884498194169970782),(1752,13422567513),(1754,7674638256168252850309),(1755,1022576860013929463193333850182),(1757,905298849701363728),(1758,1148540514217484408),(1761,119688268305299409180672066),(1762,1076486768202145926),(1765,106389641527148872808988745),(1784,77380144799411771899830473),(1787,309514329740854972839673200669),(1788,1148557006153728160),(1790,4353868501142683140127),(1793,108203214796074095909396553),(1794,2292184663456931934276724996833312),(1806,14093884498192559169598),(1811,12618036868861905264725),(1813,7416248718502241697832),(1815,2292184663456931943283924251574304),(1816,1153060609606951132),(1818,1148557007496159389),(1819,1022576860013929463193333850185),(1829,9445881514501254660255),(1832,1787953244006555652),(1840,1589819049121054728),(1841,12987016787982040104977),(1844,1130525566757953671),(1846,1540298698432110662),(1855,1153061706366836926),(1857,7121298999746992775313),(1862,314470019017617729175188652064),(1864,5192923329947888899567644306800796),(1865,77380661380308926490812592),(1866,9445818463007429746864),(1871,72846340934460285912645768),(1873,9335016377178527531072),(1874,116561118437460),(1882,1144046262788145329),(1886,66498779238544706290983045),(1887,140204712902849),(1893,1139534964834541732),(1898,131957436235919),(1906,1148555358832418927),(1915,140204713033921),(1917,1139532216055480440),(1921,15436013655),(1927,7637744768020833730696),(1930,12618144968447303024727),(1931,70125999545371894375547016),(1939,9371954918371362455710),(1947,262470492037476332790507159556),(1952,14227808329),(1954,4169428084752130842655),(1956,9408965508355497230498),(1961,12618144951954360123423),(1962,8117414157133615939717),(1968,1153061709118423233),(1976,14020088508101261893661),(1980,314473646385412920766404100127),(1985,14161526950),(1998,109960827437065),(2025,648584324623114321),(2032,1135030266232430748),(2034,1148541615004549240),(2036,8265145769249046364316),(2066,127558852419759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612792 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c10180e112c9 0x293453980b104d6 0x1f9412e810d0652 0xca619582f7065e) (w 0xbbc1ed81ef0211 0xdfc51d8a4f1496 0x24645a783390662 0x9d43f282a10f6e)) (q (w 0xca4451832d0152 0xbdc162832f196e 0x4263f2825d0656 0x1e047348dc50a75) (w 0xe4a0f7c8091016 0x44410b82df076a 0xc1c097421784d2 0x57c4078293092a))) (q (q (w 0x203c184415f8fa6 0x1ab4196899f0212 0x9d617e8a091422 0x166c0588291042d) (w 0x9d450d82f7042f 0x282435681811236 0x97417e8a0b1422 0xbf450741098212)) (q (w 0x2ec434741098212 0x24c053825484bb 0x952053c04b0186 0x29e05384d50992) (w 0x30e086820304d5 0x257213ac811065d 0x9d450d80e10186 0x1fe405a85570fca)))) (q (q (q (w 0x30e17b810905fa 0x3a9406182fd1411 0xa4c0f4830c8187 0x4c03841e9902a) (w 0x1fe2006c017001a 0x2d4070401383d2 0x155c17b81d90462 0x267c1058a090d5a)) (q (w 0x1fe40098a1b1422 0x42406182fd1416 0x101c1a18ad48027 0x5e1b688130f8a) (w 0x2d617b80d502a1 0x33c14d40c38026 0xbdc0af88a2819f 0xdcc31081ee8213))) (q (q (w 0xa6c0fa864c82bf 0xdb40f741e986da 0x7be40b8d810bba 0x6940c9819d0bb1) (w 0x248c47581ef030e 0x57c17b87f70302 0x7fc0be415f902e 0x205c17b815f136a)) (q (w 0x4c06185730212 0x42417b801a8213 0x56c00980c30e5e 0x42600980c3102e) (w 0x3a0adc00d1185 0x30c40c836d0412 0x4a007c0130212 0x34061800f071e))))) (q (q (q (q (w 0xa6a007c1090c1a 0xbdc061881703fe 0x3e00789ab0026 0x32c32e85010369) (w 0x30c397881704c6 0xbdc00783830fee 0x26ac0a8400f8026 0x105409f848a8187)) (q (w 0xf6c25b805b0fb6 0x3c061405b9566 0x142007c01305ee 0x1bec18c40138aa6) (w 0x30e13982d080a3 0xc4464f80c71589 0x1a5c1fe80110c0e 0x31e26c8815047e))) (q (q (w 0xbbc24081f30a6d 0xb1418d8697050e 0xc8407040cb8a16 0x28e0ec80a28213) (w 0x76411b8afb0271 0x1fc6c085dd091e 0x209c2cd8239129a 0x100439780cb1436)) (q (w 0x64c162899f0026 0x4fe507810b12f6 0x285c0e682171435 0x246c49188eb027e) (w 0x284450787a90f6e 0xbdc00782fd133e 0xcb209fc0130f22 0x4fe09f815f85fa)))) (q (q (q (w 0x35aa065c00d0195 0x9cc32c82890e52 0xbbc0f9800d0c1a 0x9e409c417d858a) (w 0x3413980b102fa 0x41403881df00fa 0x1e1c032417d821a 0x1404340867f076a)) (q (w 0x3d2466a833280cb 0x80c27686c105be 0x156c0844181858a 0x5f6397817c8213) (w 0x36445a86e30cf5 0xbdc0be41b59b86 0x32a0bec00f027e 0x3417b800f039a))) (q (q (w 0x1c40ef81808197 0x4244b6810d020a 0x343068a171522 0x16d4033812e8213) (w 0x37c42b4800d0b8a 0x1c2033c60d102a 0x4140df81d9051e 0x34086810b0416)) (q (w 0x19e40a81ab00ce 0x5f4065810902c2 0x32e09f82f7001e 0x2c417a81f30665) (w 0x42616282730222 0x321a065c0cb02bd 0x32c397813f85fa 0x2adc5fa81c682bf)))))) (q (q (q (q (q (w 0x11320bec59b15ee 0x17b422d84bf016e 0x5f44728d811a26 0x216c4318147023e) (w 0xc4c06b84e10996 0x9ac4bd895d1802 0x44408581090162 0x284c5078a1b0b36)) (q (w 0x4fc0e682fd140a 0x3c200801302be 0x34065879105ee 0xbf40338c86827f) (w 0x1a9417b800f027e 0x3408440678196 0x116c05b84be8213 0x23342f288e51a26))) (q (q (w 0x30045cd817d09c2 0x9ac18980d70c8a 0x166c084895d0162 0x283c50d86a709de) (w 0x284c50883ed141a 0x100400982fd140a 0x32c3c882f7001e 0x298a009c0670542)) (q (w 0x3341ac86a7018e 0x32c00680670026 0x9e41104013801e 0x4c752406785da) (w 0x2f2405682548027 0x3a0a056c0d50f96 0xa9411440b784a2 0x31e128807f016e)))) (q (q (q (w 0x4a02bc0cd00ad 0xe7c34040b5816a 0x20040ee86f10272 0x327c097861709fe) (w 0x205c0b082591d26 0x1004397801a8197 0x3c00980b505ee 0xb743c38224801f)) (q (w 0x1e1c0a281208027 0xb746598c711f06 0x6e409836d03f6 0x7ec00980590205) (w 0x9b402cc2dd0f0e 0xe340b1812e816b 0x21ba066c715102e 0x1e0c63d40d5801a))) (q (q (w 0x6a4007410385ba 0x3124066400f85ee 0x96440b871504ee 0xa1c03d8b6a819b) (w 0x8644068c7f1daa 0x4260db836d0f96 0x2f476a80550c31 0x1d4155405586da)) (q (w 0x134402a407580f6 0x6dc084812f0126 0x3b540568f4880ab 0x23468080bd0562) (w 0x15421f84c5050e 0x292202ac1b700ea 0x3a03ac1bd18fe 0xffc6d1400f85fe))))) (q (q (q (q (w 0x1ec046891504aa 0x86c0838101070a 0x20243e5812e80f7 0x4630688150022) (w 0x1ce03980790709 0x1f413981e30271 0x2f61548286815b 0xb92084c5a31709)) (q (w 0x434082807101ee 0xbdc090c50d058a 0x27a09fc2ff001e 0x9920a2c00d1026) (w 0x78c340415f83ba 0x6061ad8ce882c7 0x1dfc38f8b71025d 0x6520d5c7570e9e))) (q (q (w 0x6fe00682850b1e 0x291a0e3cc6d18b1 0x7660b981cd800a 0x1420eac1d50b01) (w 0x135409740518696 0x330404241dd8992 0x31e4038902503c6 0x1e6c136867503ae)) (q (w 0x234038408583f6 0x1cc0dc8f0f014e 0x314049812e814f 0x1cc0dc8c5d014e) (w 0x31610e8522814f 0x6ae71886ed0355 0x6e635488af0575 0x38bc3e1835f0055)))) (q (q (q (w 0x64c7bc8e8d0af2 0x4b2015c5ef0e06 0xaea096c7ad0e06 0x7c412e41df807e) (w 0x41dc8af710aa 0x1fec0e2893b127a 0xb0418b835d05b2 0x17fc0e1886b10da)) (q (w 0x1eec3cc87ad1b86 0x24da000c5a50b2a 0x1eb40e1800106ba 0x16942ca85ff0f76) (w 0x159c10e870c8003 0x359a0f7c79d09f2 0x16344cb81f1848a 0x341788a190686))) (q (q (w 0x4340ea828683eb 0x216082808483ab 0x7d4163858d03a9 0x1f1c0d541d585e2) (w 0x50412c8e3104d2 0xef20a0c00d058e 0x76401540298052 0x42c4c7808514fa)) (q (w 0x36c40a08a8f096e 0x28642c68005148e 0x1fdc3ce87d305e2 0x7544b78a710b42) (w 0x6fc04f41ab85e6 0x16340d58a9715e6 0x343e982f11432 0x3c4487873a813f))))))) (q (q (q (q (q (q (w 0xf240f188e90516 0xa1c25e8ce3015a 0x1e6c1a180c712a6 0x29f4381810b131e) (w 0x9cc54787f7010a 0x1447e940c7801a 0x31c1ab8a231d1a 0x5cc0154051948e)) (q (w 0x64c3818051096e 0x2144c78a7d0bde 0xbc450c858d0216 0x25bc2cc88030fa6) (w 0x2a3c04f8a550b3a 0xbcc00687f714e2 0x25bc1a1858d0046 0x29c404f8a550b3a))) (q (q (w 0x2a5a011c2f11432 0x16744b780231a0a 0x29c42c6809f14aa 0x592011c2f11432) (w 0x6b475e808d00f2 0x11ec62c402b801a 0x25bc2c68a5500a3 0x29c454a859b0b46)) (q (w 0x16340e340238046 0x16a452a856509f2 0x28642848a9512de 0x29543d0802305e2) (w 0x142454a896f0b52 0x27e01182f11432 0x31e302860b0cc5 0x340f180790149)))) (q (q (q (w 0x1a0411982ae814b 0x1c40f183c9015a 0x9cc0868667020a 0x69a078ca470ad2) (w 0x1a741fa80711d6a 0x7ec11281d7020a 0x1f414341a78cea 0x20d5c3c10872)) (q (w 0x243c61b86dd095e 0x214442b8ab7159a 0x39c3dd811710a6 0x6e2000c7030f5a) (w 0x63c00085fd07b2 0x28c454189531f3a 0x60b98a7d0802 0x29c26486610085))) (q (q (w 0x10e00581bb014a 0x64a984bb0001 0x41288043039d 0x142454a86310a56) (w 0x100454782f11432 0x2954000cc59001a 0x263c2c680511e82 0x9b40d340438216)) (q (w 0x29402180f0814b 0x6ec54b85090b1a 0x2021c2f11432 0x2954307898f1e82) (w 0x6aa000c58d018e 0x291c2b48273099a 0x27454b80a50002 0x6011809f0086))))) (q (q (q (q (w 0x27c021c00d01b5 0x8c1788a190002 0x13e4062400185e6 0x5341b1839a813f) (w 0x1ddc2c580d10262 0xc3c26989a3013e 0x159402780190cca 0x25bc2d48a5509f2)) (q (w 0x20842848a950b1a 0xbc450c82590046 0x3456540198002 0x28640118019009f) (w 0x27200cc00105e2 0x286400080190412 0x2bfa000c02305e2 0xbcc0004019801a))) (q (q (w 0x8e00d80848003 0x1fdc052409f801a 0x36ec6738220814f 0x12dc25e81d3148e) (w 0x295440181b3105e 0x32bc14382cb0552 0x2a5419380a7152e 0x2a3c00081fb013e)) (q (w 0x25bc06f8a71033a 0x176c01f81ae813f 0x263c7bc85ef004e 0x243c024844b0216) (w 0x238c4748b4f159a 0x2e143d687031c0a 0x291c6d88a97096e 0x40f781d9028a)))) (q (q (q (w 0x29f40ce8a8f1506 0x1b3c091403f92de 0x2a3c00087ad0e06 0x29c440180df033a) (w 0x2fa053ca550f32 0x23c5ac807308d2 0xa0c13e82ef0382 0x33c44c6800b1daa)) (q (w 0xa1c77b836d1bf2 0x29c54b8af319ee 0xe0c53887d3007e 0x3404f8a7d12de) (w 0x232402381c2807f 0x1b945a7890f1c06 0x1d843b487bd0f7e 0x2e545dc88e311d2))) (q (q (w 0x36c425b8b851856 0x11e5188a83148e 0x452a81d90876 0xc9c3cb8a7d033a) (w 0x15ec42340c7951e 0x92c01281470116 0x20bc43184b3097a 0x132c0d984e11bee)) (q (w 0x2a5419380c70aaa 0x2a0c000809f007e 0x29c40ce8a8f1462 0x176a01fc96f01be) (w 0x3de42f7802703be 0x112c67487030f5a 0x2d3c566890f0092 0x381447188e911d6)))))) (q (q (q (q (q (w 0x291c6d884b7170a 0x1c0c4b7819d1506 0x1f40bc404994fa 0x356c29d8c590322) (w 0x51454b80490ace 0x13e40ec85b70b92 0x1260068a8f0002 0x70423a8073017d)) (q (w 0x2c76a872904fa 0x3bdc6fc81911fd2 0x2a5c67b8ebf050e 0x29f40248119014e) (w 0x3401f896f14e2 0x11a005c00d0046 0x453e81d9000a 0x2f41938797033a))) (q (q (w 0xfc00585d5152a 0x2e5478a7112de 0x112c1ef82711081 0x1c0c15d86db004e) (w 0x2a0c53e81d90f5a 0x21456685ef096e 0x238c47488eb121e 0x36c4085898f0746)) (q (w 0x38d454b82db148e 0x8e5478a710002 0x1dac566829d14f9 0xe8c57c88e3014a) (w 0x2a3c00087f70bde 0x263c0c980e70f32 0x6c00b403f8216 0x2954401803f152e)))) (q (q (q (w 0x340058a710046 0x6e0028db0802f 0x8e3dd85ef1b49 0x216c7ce82d5022d) (w 0x2e1418988ef016e 0x7643cb8a47008e 0x29f40118a9706da 0x2a3c085898f0326)) (q (w 0x4ac0d1403f8002 0xa1c01f85670e16 0x2a3c0008023152e 0x29f4085898f0326) (w 0x231a00dc01b001a 0x144404a84f309e2 0xc4c57b8b7d016e 0x145c02388e511ce))) (q (q (w 0x291c25b8173170a 0x92201fca7d1506 0x2adc08b851100be 0x23bc472885b15ee) (w 0x254c25e8a150a2e 0x2a5c073879700aa 0x263c0c98a7d0046 0x342008001151e)) (q (w 0x1b8413981628093 0x23943b58ab70faa 0x6546c08af90786 0x7401f80490bba) (w 0x8c54b828706da 0x6c52a880301ce 0x2a3c3cb800114fa 0x6e085898f0326))))) (q (q (q (q (w 0x9b40f18cc102b1 0xdb416e8c710f0e 0x6c0fd80a5050e 0x29c40058017152a) (w 0x1bb474a8efa8017 0xb1c12c814104d2 0x116200bc79d0706 0xf46a48efb0fd2)) (q (w 0x23140f982210072 0x316403c879d04b2 0xbb4108401b801a 0x1e400d839b1446) (w 0xe0c163825918b2 0x135c748401b801a 0x1cb479386870ea6 0xe2c26386f50232))) (q (q (w 0x8e0068a2306d2 0x31640f980790531 0x15cc011839b118a 0xb1c08581c10036) (w 0x3464b82590706 0x7cc51182c28037 0x137403f829f056a 0x8e006825902c2)) (q (w 0x70401180cf0035 0xe0c1638c970216 0x23c05f401b801a 0xe60ca84a109ae) (w 0x1c6c059826f1345 0x200440587cb04be 0x316403c80391ec2 0x4341b681c90382)))) (q (q (q (w 0x2a5c40b831f0536 0x964085898f186a 0x25bc538801b152a 0x12fa01cc00d0016) (w 0x1b6408f845b0316 0x2b341af81470292 0x24ac31f8b9110c6 0x1eec3d685ef126a)) (q (w 0x2a5a01ec32716ce 0x42c4c7803d0196 0x2a5401c8db10abe 0x2a0c0008a7d0036) (w 0x674005872f1462 0x344b780df14e2 0x88c08682ac8037 0x6c13b81fb05ce))) (q (q (w 0x316200dc00b04b2 0x55c01cc26503b6 0xe6c51184c70dea 0xe0c1a182c7192e) (w 0x3400d800b04b2 0x172c2dc812e807b 0x17bc7308640807f 0x126085898f0326)) (q (w 0x3440b80cd03d1 0x3e7425c804880ab 0x291c02a8a9712a6 0x288c04880388093) (w 0xe60068259016e 0x96402480ad18b1 0x1eec55d86e10072 0x2a5c6bc83130bde)))))))) (q (q (q (q (q (q (q (w 0x263c0c9879700aa 0x35e416a80010216 0x263c0c987970002 0xe602a8a970216) (w 0xf1c22483e9026d 0x200c62c824700fa 0x2a5401c853d1b62 0x29c4005801b007a)) (q (w 0xa72005c2f3177a 0x29f40c48abf1222 0x2b3408580a5131e 0x1f6449a892b10c6) (w 0x1e5c0008a970f76 0x2a5419380df151e 0xa5200dc00b0a12 0x1ffc0628133047a))) (q (q (w 0x25bc3d0801b1032 0x6e005856509f2 0x1a3470183df11e1 0x24c43818b4f160a) (w 0x5cc3b2876f1256 0x29462f814b14fa 0x1e5c5418001152e 0x3e7201cc327151e)) (q (w 0x62476a811700ea 0xa1c4c7880b0f9a 0x40c1b6805318f6 0xe4306881902b6) (w 0x37c00084cb10b6 0x142454a896f064e 0x6c7a08a550016 0x14200dc00d148e)))) (q (q (q (w 0xe600d800b0b82 0x14443ea876f0135 0x214c4288af7156e 0x132c3d687bb0f2e) (w 0x114346403d90b6 0x1dbc27983b7022e 0xa74288850f02da 0x2d3c5668b050ff6)) (q (w 0x1eb4381892b1262 0x3e740c78116808b 0x57a024c0e712a6 0x94405b8a230122) (w 0x1f5418986e10092 0x5cc01e80450fb2 0x42c052898f14fa 0x1e5c0008a970f76))) (q (q (w 0x2a3c0058509152a 0x39c5238f410036 0x3450c803914aa 0x2c50c801b0086) (w 0x115437f401b85e6 0xe613980ad0d02 0x1c401ec3c903c6 0x15a4635810d020a)) (q (w 0x12603e80c2808b 0xdc28480fd18b2 0x19440d540378016 0x12741398045013a) (w 0x286428480370376 0x6e005801b0ad2 0xcca01bc00d0481 0x340694045801a))))) (q (q (q (q (w 0x156006864c80a3 0x14da02fc00d06ed 0x345164075801a 0x1fe0068c7e80f3) (w 0x2002042c00d071d 0x3464b408b801a 0x246006848e811f 0x288a04dc00d1911)) (q (w 0x34555409d801a 0x2960068336813f 0x73a053c00d0e55 0x343a340bd801a) (w 0x30e0068226817f 0xde2062c00d079d 0x3427140c7801a 0x33600682788197))) (q (q (w 0x592067c00d07f9 0x340c140d3801a 0x3c6006832281b7 0x4a2081c00d0415) (w 0x3414d4119801a 0x4a600681508247 0x82033c00d00cd 0x3400a4021801a)) (q (w 0x4ae00681fe802b 0x6a006c00d05e9 0xc409c401b85e6 0x159413487a103c6) (w 0x286400d825918b2 0x2cc17540318016 0x97c130804b0182 0x1e41d0836b013a)))) (q (q (q (w 0x12e41084df037a 0xb6428783050fb9 0x1dcc4428af7156e 0x1e5c08b88cd10a6) (w 0xc452a8f4104d2 0x37c52380010f76 0x3e742848a95064e 0x96402589530332)) (q (w 0x286400d804f12de 0x82400840018016 0x2c0008a9706da 0x3a7a000ca190036) (w 0x1c403e81391a9e 0x15a410a810502c2 0x286400d82590002 0x617882f30016))) (q (q (w 0x2e3cb832702d1 0x398a008c6fb018d 0x2f40a9895311c6 0x2a5441185a312de) (w 0x21fc2f38a7d03ee 0x299454b8a8f0c62 0x6e0008201148e 0x29f408b815310a1)) (q (w 0x25bc7ce816f01be 0x2b840dd81bd0bf6 0x8045238a65030e 0x286454b8a710002) (w 0x1e61548a768063 0xa60e280290ecd 0x1dc43b98c830e85 0x21ac44e802905b2)))))) (q (q (q (q (q (w 0x16b445a80df064e 0x220c4538c3708ae 0x38dc2bb85f71256 0x29f40b983db006a) (w 0x2a0c518898f00f2 0x8045238a65166e 0x2a543dd87970002 0x141c54b8a710a12)) (q (w 0x1a7439283028053 0x19d413681fb18f2 0x77409380c280f3 0x9440bf866712de) (w 0x2541b58a550ade 0x229c460898f0052 0xd471b85dd0bf6 0x1e453e817307b6))) (q (q (w 0x804523858d14ca 0x2a5c00d8a710002 0x66408b4029951e 0xa2059c9531f3a) (w 0x2864547801b0062 0x29f443f8a708037 0x453281f70a12 0x6e179801a8053)) (q (w 0x1654a800506a9 0x4947aa40318002 0xe64119803714ee 0x29da05ec36b00aa) (w 0x263c05e8245015a 0x2ddc71340c18bf6 0x6ec06086dd127a 0x15142d48a7112de)))) (q (q (q (w 0x29940018a5502f6 0x2a5c3e9858d0002 0x3264056824c8187 0x195463c8369048a) (w 0x29f40fd827b0cea 0x6c0188a190186 0x2de436e401b951e 0x151427785fb1ea6)) (q (w 0x6e179801a815b 0x6a061c7d30005 0xa40e6401b85e2 0x454a83551432) (w 0xa61788a97151e 0x29f400082f300f1 0xeac169877480f3 0x24cc29687d9116a))) (q (q (w 0x23045a28ab3159a 0x39c27785450a22 0x2a0c51880c314aa 0x6c0008a65166e) (w 0x2a5c01487bb0f2e 0xa40618078818f 0x13bc2a28bbe824b 0x1b8c0928a5501ce)) (q (w 0x45328079018e 0xa43dd8a8f0036 0x2acc78a40c7952e 0x4960008a651256) (w 0x17cc70e8113029d 0x44e2f88ab3159a 0x30c092854514a9 0x45328b370fb2))))) (q (q (q (q (w 0x49654b87bb0f2e 0x151428881131181 0xc940618a5501ce 0x13d403c8125062e) (w 0x299459b8a83018e 0xa43cb801b0002 0x36dc4954079952e 0x5cc3dd87970fb2)) (q (w 0x80452383db0d12 0x4b2063c00114ca 0x70c0a78d590962 0xbcc05e41138f76) (w 0x263c43f8a710b82 0x4532816f0bf6 0x21f455f40bd84ce 0x8bc4608b4f159a))) (q (q (w 0x44c05e8a5501ce 0xc9c18b832512de 0x17dc2fd8ae1018e 0x5cc43f83db0be2) (w 0x28c4523820102de 0x28640008a651506 0x151428840bd8d12 0x30c52a80e709de)) (q (w 0x45328931160a 0xf453b40c78f2e 0x1b7417980c10b8a 0x263c57088c1159a) (w 0x1514056851114e2 0x2954073817b09de 0x1f64193800312de 0x1eec3cb87d3018e)))) (q (q (q (w 0xa403c80bd1432 0x45328b370036 0x6e1788a8f152e 0x3bdc2ee87010af1) (w 0x163456386e11d7e 0x38d44b7819d0402 0x29c425b800106aa 0x263a014ca470a12)) (q (w 0x3e7455987f1013e 0xa45c28b8111c6 0x29c41ed819d096e 0x142453e81d912de) (w 0x2bcc0fb83551c6a 0x1fdc5478a65152a 0x8045238a190036 0xbcc05a40298002))) (q (q (w 0x29f450c801b0002 0x1e63bb8528807b 0x1aa42d1819d008d 0xac53b4047948e) (w 0xae5238f9d00de 0x35c05c80791dc9 0xac20a8bfd114e 0x1aa41ed858d0c6a)) (q (w 0x17745478a47096e 0x36d2015c5e9131e 0x2ac06d80bb031a 0x68c079808d087e) (w 0x189c0d6836d14ee 0x6940158b8080df 0x80403789531f3a 0x291c25b86a907b6))))))) (q (q (q (q (q (q (w 0x17a44c785dd151e 0xae0008a6514e2 0x1e63cb8327008d 0x36f405b809301a5) (w 0x372c03780730b1a 0x22b4471895317ca 0x2c444698ab3034a 0x291c1ed82010102)) (q (w 0x2a3c5328a7106da 0x42b8801b0202 0x1bc7a2898e80df 0x15c403c896f0056) (w 0x2a3c0008a6514e2 0x4d2015ca470036 0x263c57081850202 0x20243e680530c62))) (q (q (w 0x1be50c881906da 0x6f40ee807f1841 0x2e442880b3022e 0x25bc06f806f0312) (w 0x453283db0402 0x20243e68053148e 0xdb440c880b0e02 0xcc27240739432)) (q (w 0x90c5fc8c5d1cfe 0x202c76a80730376 0x291c54786a90d12 0xac029881906da) (w 0x286400d8029007a 0x774019866e80e7 0x234c4568095037a 0x18447f2813305ae)))) (q (q (q (w 0x206402980730bba 0x1a2401482010056 0x1aa40008a6507b6 0x6c5238a8f007a) (w 0x166c109402b9432 0x84c0218cc28067 0x2954073803314e2 0xa43cb803d0056)) (q (w 0x6c0008a65148e 0x9ec00940299432 0x7dc00180288027 0xe0008a6514fa) (w 0x7ec6dd82510451 0x2854179895304f6 0x3e40cd8af711ca 0x2a3c2a5800314aa))) (q (q (w 0x299453e81f70052 0x13aa015ca190002 0x4c07e82cd0092 0xc179804305ba) (w 0x29f40fb802b14e2 0x286400d800114ca 0x30c01840038052 0x25ba015c0290027)) (q (w 0x166c2d48a710086 0x2864002802b14aa 0x1600d80010052 0x6d417980251ca1) (w 0x6745af8f71105e 0x232c4318349064e 0x39c2888b451266 0x9627787990a8a))))) (q (q (q (q (w 0x6c4012807b12dd 0x28542b6898f12a6 0x28c431881ed153e 0x1a240148a8f1506) (w 0x6c1b680030f62 0x23944608ab31432 0x1514073851115ee 0x29542778799000a)) (q (w 0x960008a650056 0x18547258ed500dd 0x286440c836d02d6 0x20ac04485f88063) (w 0x45c0a483e3003e 0x62406e82f30a6a 0xc9c018898f0be6 0x1a245418a3112de))) (q (q (w 0x218c42d83490f62 0x14444608ab31196 0x13bc3cc854501ce 0x29c4021800114ca) (w 0x140158a55004a 0x286401484010006 0x254a001c2f10036 0x291c61184b9013e)) (q (w 0x29c40008a650402 0x163c4d140058a12 0x142f38a97082e 0x29c44b78155033a) (w 0x29941638509014e 0x1650c80030002 0xe6402a81f31929 0xd5c15e81ad05e6)))) (q (q (q (w 0x369c70e89530e02 0x25bc471893f1aa2 0x2043e78ab311aa 0x80450c80030bce) (w 0x1454a87bb1e06 0x45328a7d07b6 0xeec538401b948e 0x2a5c50c80030036)) (q (w 0x1d5c35280b88037 0x2c3ec84a71256 0x1c043dc82b30dee 0x17744058809019e) (w 0xc9c40b879705c2 0xf6c100819d0b46 0xdcc523800114ca 0x105c40b84ad1346))) (q (q (w 0x134c0bb400b8006 0x25ba00fc4170266 0x7c538800b0032 0x205c20b84ad1346) (w 0xf6c0028a950036 0x28640018a6514fa 0x1c2002c001148e 0xb9c0838223005e)) (q (w 0xbcc12c81fb04ee 0x286400280030202 0x3541798276800b 0x84c0f28a7d152e) (w 0x39c3cc80030b36 0x2e0008a650692 0x2b8441082f3054d 0x29541b5800b14e2)))))) (q (q (q (q (q (w 0x5ac50c8003000a 0x1ac52a4005948e 0x6615e83988017 0x268a009c0130009) (w 0x205c20b82bf193e 0x29944b7822b152e 0x6e0008a5506d6 0xc7c1cc8cd3152d)) (q (w 0x2d14499801b035a 0x1e641a4859b0336 0x299412c801314aa 0xdac00280030002) (w 0xa002c2f31432 0x28640028a710776 0x116c2548f36800b 0x52431d811f0236))) (q (q (w 0x2a5419385a3028e 0x45c0318069002e 0xc5418a3101be 0x17a40c9854b1432) (w 0x45328005131e 0x17340f880a48027 0x5e58e82c70686 0x45c31d8c930821)) (q (w 0x291c4a98f9d0972 0x1f5c37082b88037 0x1c0404b84a7064a 0x369c61187bb004e) (w 0x6dc18f8a9711e6 0x25bc00b8a950f2e 0xc51882590026 0x17a40c9854b1432)))) (q (q (q (w 0x29941ed8005131e 0x6c1798a550002 0x238c49f819b14aa 0x218c57b8ab7115a) (w 0x234c55988d510b6 0xf6c16b88d7119e 0x64c2a58a7d1e06 0x2994002898f0bd2)) (q (w 0x43188571148e 0xe9c5bc82ce8027 0x229445a80e31212 0x21444718391022e) (w 0xa340f08ba71256 0x2a5c59b805d0f76 0x9dc0fd805905ce 0x1cbc5418a3104b2))) (q (q (w 0x64c2a58a190006 0x291c002898f0bd2 0x7dc54a87970d12 0xbcc0008a650026) (w 0x23c01181c08027 0xd241aa82c7002e 0x5e50c8a65152a 0x6e001806b0025)) (q (w 0x6c52a80e70919 0xc78180170f2e 0x263c2f4854b0c62 0x4c0008a65000a) (w 0x34412d8166802f 0x3b401f8055013a 0x29544b7833d05de 0x38ac0fe8c35059a))))) (q (q (q (q (w 0x3a41118a9700fa 0x2a540fd80d505ce 0x58412c801703ee 0x29942a58a190006) (w 0x144c781930002 0x32ba009c2f30026 0x202c3c187010d2a 0x1dbc2ee836d1ec2)) (q (w 0x313c5a38081152e 0x2cc4288ab3169e 0x13c025896f01be 0x263c53e8f0307b6) (w 0x20840008a65000a 0x964523801314e2 0x2fca002c0031432 0xb9c0258223005e))) (q (q (w 0x964002827703f6 0x28640098a710006 0x13bc36b400585e6 0x142454a87bb0016) (w 0x1b840008a65002f 0x208400281611666 0xc027896f04b2 0x6e0098a711432)) (q (w 0x11bc045864f085d 0x48c1ff89a304c2 0x2a5c0298e93063e 0x96410a8b330036) (w 0x2864410800102c2 0x4c538800509b2 0x2a5a00dc2f30006 0x45328119002e)))) (q (q (q (w 0xcfc12c8b330dc2 0x208400284010036 0xc50c801314e2 0x5c04d896e802f) (w 0x208412c87550e32 0x6c200833f09b2 0x4c53880031432 0x452002c2f3000a)) (q (w 0x299400285450016 0x357a000c0030002 0x2b0c3a78757167a 0x617880008007) (w 0xf240f18f170071 0x41c038400584e6 0x1dc038400b8202 0xa8c718401380fa))) (q (q (w 0x617b8000802f 0x283200dc76f0849 0x29d200fca1d027e 0x2962011ca5b027e) (w 0x16ac2304025801e 0xa60008120804f 0xb1408882730019 0xe6a015c0010162)) (q (w 0xbfc014402f818a 0x3a8c08885908063 0x227c01882fd05fe 0x2c3a018c0010a0e) (w 0x42808c270022 0xa5c00a8b3e8023 0x1ae403a833501de 0xb14058826b04d2))))))))) (q (q (q (q (q (q (q (w 0x24523887f151e 0x5a00ac0010222 0x4088881b04d2 0xb1435c8a76802f) (w 0x29f401a85fb131e 0x5c5478009148e 0x82019c0010b7e 0x203c6038003066a)) (q (w 0xe00086ed04d2 0xed45d68b7f0fb5 0x12dc29185250b1a 0x268c1c08074806b) (w 0x1e1427d82b71d96 0x291c28080350f12 0xd600087c50012 0xe616286b918b1))) (q (q (w 0xba01ec0010062 0x2864163813d0196 0x21fc547801505f2 0x29940048a47152a) (w 0x560008031007a 0x5453880a10065 0x2a54344803d14ca 0x40d440158062)) (q (w 0x2bcc09e8010805f 0x454b8a951432 0xd407b800a8023 0x17742f4898f0022) (w 0x4440018a8f1622 0x5454b8201148e 0x25bc0ce8a6514fa 0x18c42b88a950cae)))) (q (q (q (w 0xc4004802f007a 0x3bec2e840038002 0x417c8a19080e 0x204400b832e8023) (w 0x440018a710b7e 0xbc53e8015152e 0xe0008031152a 0xdf2008c54d0cfd)) (q (w 0x16a00ac0010592 0x2df45a38e6d0ebe 0x238c4738ab71566 0xf6c202810911ca) (w 0x7e40268158802f 0xce083897a8063 0x14402682450441 0x40fc80b10222))) (q (q (w 0x107c00d844c806b 0x284450280330312 0xd44ae8a0d1412 0x1edc492891910b6) (w 0x1c40fc802b0402 0x9ac35c82a101ea 0x1e3c0d482c50052 0x44400a82fd0006)) (q (w 0x6e000850105fe 0x1a94289803100e1 0xbfc08880150036 0xe400dc0010a02) (w 0x226c61c40298002 0x33418e8953012a 0x9a4547809906ae 0xc4c59f80310d4a))))) (q (q (q (q (w 0x2a408880b1002a 0xb1435c850105f2 0xa453283db0402 0x6a453e8009148e) (w 0x2cfa015c0010036 0x14040888035002a 0xac50c82c50d72 0xb8200ac0010036)) (q (w 0x168c0ce83db0bce 0x3f84590808a8067 0x2cfc00b8691151e 0xcc54b86b514ee) (w 0x2845388571033a 0x1c4b780150d62 0x3c0c0158a1907ca 0x1ae40148a650402))) (q (q (w 0x291c0d482c514fa 0x6c5418a310012 0xe00080030fa6 0x140412982570021) (w 0x2600081110272 0x2bdc55b8be900c9 0xb8a008c0010f2a 0x428040158002)) (q (w 0x6e00082c4802f 0x4f2014c00103d5 0x4022402b8002 0xd600080508067) (w 0x150a01cc00100e9 0x42a4403d8002 0x10e0008590807f 0x1202022c0010109)))) (q (q (q (w 0x42ef40498002 0x13600084b48097 0x312027c0010d69 0x407540518002) (w 0x1e000800680a7 0x80a02ac0010675 0x422640598002 0x17600081e680b7)) (q (w 0x2a2032c0010221 0x409440698002 0x1be00080b080d7 0x28a039c00104d5) (w 0x418a40758002 0x6000812a80ef 0x1eec55b8cd30021 0x328c01b40118f2a))) (q (q (w 0x136440a823f0042 0x1e5422f8c4a8043 0xd5445140798b52 0x960128a5480f7) (w 0x299a011c02314e1 0x286203fca65001e 0x7cc006401f803e 0x2a54040c2690072)) (q (w 0x1bc032801b151e 0xbf403d408585fa 0x3c403e89ba8113 0x2952045c4d900fb) (w 0x22a046c00305fa 0x291c10f8a8f0d8e 0x23429e85590aaa 0x65c674408b85fa)))))) (q (q (q (q (q (w 0x23e538802f14fa 0xe1c02d85390459 0x180c0b8811d0236 0x116c2bd88b5011e) (w 0x3946c0814708fe 0x226442988e510c6 0x166c0be84e10996 0xc4c5188a7112de)) (q (w 0x1e54034807301ae 0x22cc17e8085011a 0x7cc019808b0a56 0x6c0328269001a) (w 0x23e17e8a8f00de 0xd6c103808712a5 0x42c62c898f051e 0x9c02e80370602))) (q (q (w 0x218c582850f076a 0x138426589311276 0x35c1898bb70022 0x28c43ca806900e6) (w 0x25bc2d4802f14fa 0x9a400681f30066 0x36037801b00ca 0x1d401084df0105)) (q (w 0x20540818235047e 0x2a3c134800d152e 0x1cc086808b011e 0x3617e808d010a) (w 0x1da008c555043d 0x2c33d803b0dc2 0x37f45a2898f1266 0x29c4277859b068a)))) (q (q (q (w 0xc4c0178a651e06 0x21403980d700de 0x2a3c046800d05fa 0x1514532400b85fa) (w 0x1340298070804f 0x202201bc0730036 0x8405f8fe50f9a 0x1bc03284d9158a)) (q (w 0x291a010c81504d2 0x5d454b80210426 0xc401b830b0b52 0x2a3c53e84ef04d2) (w 0x194017800314ca 0x2143ca807301ae 0xbf400680270016 0x7cc111400b811a))) (q (q (w 0x9a4006c259006a 0x1940018a531416 0x286a010c00b00de 0x6c0008a170102) (w 0x9e005806f00ca 0xc4c00f8d791a1d 0x25742d4852b0f2a 0x30040108011004e)) (q (w 0x1bc0008037141e 0x1f2029c00b021a 0x38446884d90ad2 0x9a40298a190ab6) (w 0x401b8a1712ba 0x1bc189802f021a 0x9e01380210016 0x300400781a11439))))) (q (q (q (q (w 0x1cc06b80031432 0x283401880370042 0x9a40068a0f004e 0x86005806500de) (w 0x2c010806b142d 0x9a400687f88043 0x2c03780650006 0x285a006c021004e)) (q (w 0x1bc005800d0002 0x3601680668017 0xe40f982ef18b2 0x19400d82fd152a) (w 0x2a5a010c07300de 0xa2c04883870302 0x17746dd81390012 0x23941398d81021e))) (q (q (w 0x16740be80471132 0xbf453e8a7112de 0x1f4c3ca88270022 0x194017801b0042) (w 0x1cc06b806f0626 0x1a41c1800b0e5e 0x26046810d006e 0x2adc625876b0081)) (q (w 0x4c002402795ee 0x11b406480fb000b 0x1cbc03980030a7a 0x4e08680370016) (w 0x15a4064800518b1 0x16005872f00e6 0x2fb433d8bd500f1 0x18c29c8845049e)))) (q (q (q (w 0x316402d801d00da 0x51c08d8005148e 0x132c42988f510c6 0x263c00984e1004e) (w 0x29f44b785a90216 0x843e982fd1462 0x22cc01b8009011a 0x194017852b021a)) (q (w 0x1cc06b806f0626 0x222002c0690016 0x1f62004c0050006 0x17a4499898f0682) (w 0x166c5a28a970bba 0x29c41a281a103a2 0xc4c41382fd14ca 0x1cbc03980d700de))) (q (q (w 0x1f4c00280690706 0x23400487950016 0x1641bd80988027 0x2b4185898f0066) (w 0x1cc00d8003041e 0x234005872f00de 0xbc53e80130012 0x8617e800514ca)) (q (w 0x12c02c805f0131 0x2c39780730036 0xb617e8021152e 0x1914174816b0c01) (w 0x1b8c27780d7146a 0x233c49980d90cf6 0x5fc2d48027168a 0x84016830b041a))))))) (q (q (q (q (q (w 0x299454187b10a8a 0x18c417e8a3114fa 0xc4c01780030026 0x1403980d700de) (w 0x23400487950016 0xbbc0068286800b 0x382004c01b03e6 0x286c50c8c870ab6)) (q (w 0x282c4ae80090072 0xc0868001006e 0xc4c0398065005e 0x14005872f00de) (w 0xc02183ec8003 0x26000800500ca 0x9140f985eb0441 0x1940018a0b006a))) (q (q (w 0x36002807300de 0x299c38786a716c9 0x4e52e8a0d14ca 0x50c538843d152d) (w 0x29a413f8a7e8043 0x4e00880130042 0xc007806b1431 0xbc0094027800a)) (q (w 0x1cc06b806f0626 0x2445180050016 0x26013800d0002 0x299454b80af12dd) (w 0x243fc805700aa 0x1bc1898003004e 0x60068001000a 0x4ec54b40058142)))) (q (q (q (w 0x94000802f14fe 0xc4c00a40098006 0x6842cd8b9301ae 0x1eec00d80170bce) (w 0xd243ca853f0692 0x3617c80008017 0x284450c86af0659 0x400182fa8027)) (q (w 0x9e17f8000802b 0xac54a80ff02b9 0x316401e804d0626 0x263c5388193021a) (w 0x440138a1914ca 0x3400d8003002e 0x29c2002c005002a 0x29544c7807b033e))) (q (q (w 0x3c0c2958003004e 0x4050802f000a 0x6543778496800b 0xbc10280450396) (w 0xa402882ef0002 0x434038803f0076 0x20ca00ac01b020a 0x51c3c980610236)) (q (w 0x216c43188e500b6 0x3fc0c984cb02fa 0x22cc00080230022 0xa4021804d003a) (w 0x35c00b80490626 0x4140868071007e 0x3400f801b00fe 0x4600180250f2a))))) (q (q (q (q (w 0x4440c860d0121 0x25bc54a8015151e 0x9c518898f152e 0x1c4014804d0086) (w 0x7c0038105021a 0x14006801b00fe 0x17a453840118006 0x25bc2d486450142)) (q (w 0x13c01e80551a36 0x100c0078a19131e 0x3c0c00485450692 0x5c00280250022) (w 0x34000802f0006 0x5ac6748a64800b 0x4a007c027000a 0x34000802f0006))) (q (q (w 0x62006c00f0a56 0x6944b7895300aa 0x29c40058187033a 0x14400780050776) (w 0xc0138a55001a 0x2a3c05080208017 0x29f400087f70016 0x2954295807b005e)) (q (w 0x2e0078003004e 0x177404883970309 0x25bc09a85a90c8a 0x8ec1408c111a36) (w 0x81401e8283009a 0x13c657810114ee 0x1514201800b0012 0x1c0138a5500f6)))) (q (w 0x14ac781800d00a2 0xc00b8005001e 0x802f0036 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h64 h75 h76 h91 h114 h123 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3236 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4048,(R u91 Z980 91),(R u91 Z980 91)⟩,Z1818,Z2406⟩,⟨⟨(R Z188 u76 76),Z3546,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1167 85),Z4155,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1961 37),(R u114 Z2590 114)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z3817,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1447,(R u121 Z2106 121),Z2806⟩,⟨⟨(R u75 Z762 75),Z3970,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1599,(R u101 Z2307 101),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3310,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u92 92),Z4082,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1852,Z2427⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,Z1214,(R u101 Z1999 101),(R Z2645 u123 123)⟩,⟨⟨(R Z643 u5 5),Z3862,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,Z2165,Z2849⟩,⟨⟨Z793,Z3990,Z793,Z793⟩,(R Z1657 u92 92),Z2344,(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4107,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1890 101),(R Z2460 u64 64)⟩,⟨⟨Z403,Z3707,Z403,Z403⟩,(R u57 Z1242 57),Z2042,Z2679⟩,⟨⟨Z687,Z3886,Z687,Z687⟩,Z1541,Z2225,Z2888⟩,⟨⟨(R Z825 u76 76),(R Z4011 u124 124),(R Z825 u76 76),(R Z825 u76 76)⟩,(R u114 Z1750 114),Z2368,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3454,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u85 Z1111 85),Z4128,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1912 37),Z2478⟩,⟨⟨(R u12 Z472 12),Z3756,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1336 u92 92),Z2058,Z2753⟩,⟨⟨Z719,Z3950,Z719,Z719⟩,(R Z1574 u27 27),(R u12 Z2242 12),(R u57 Z2919 57)⟩,⟨⟨(R u114 Z924 114),Z4030,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1782,Z2385,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z994 28),Z4067,(R u28 Z994 28),(R u28 Z994 28)⟩,Z1824,Z2412⟩,⟨⟨Z262,Z3569,Z262,Z262⟩,⟨Z1180,Z4159,Z1180,Z1180⟩,(R u37 Z1971 37),Z2594⟩,⟨⟨(R u75 Z556 75),Z3824,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u85 Z1478 85),Z2122,Z2814⟩,⟨⟨(R u12 Z778 12),Z3975,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1634,(R u101 Z2320 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u92 92),Z4090,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1862,Z2431⟩,⟨⟨Z334,Z3653,Z334,Z334⟩,Z1218,Z2016,Z2653⟩,⟨⟨Z650,Z3868,Z650,Z650⟩,Z1520,Z2169,Z2855⟩,⟨⟨Z797,Z3995,Z797,Z797⟩,(R u37 (R u1 Z1677 1) 37),Z2348,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3388,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1080 21),Z4113,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1895 101),Z2465⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3713,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1271 121),Z2046,(R u114 Z2686 114)⟩,⟨⟨Z697,Z3900,Z697,Z697⟩,Z1545,Z2229,Z2899⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4015,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u114 Z1754 114),Z2372,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3488,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u21 Z1130 21),Z4134,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1934 101),Z2484⟩,⟨⟨Z478,Z3761,Z478,Z478⟩,(R Z1340 u92 92),Z2062,(R Z2776 u50 50)⟩,⟨⟨Z723,Z3955,Z723,Z723⟩,(R u91 Z1584 91),Z2254,(R u57 Z2923 57)⟩,⟨⟨(R u114 Z928 114),Z4035,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1796,Z2389,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1009 28),Z4072,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z1840,Z2416⟩,⟨⟨Z287,Z3608,Z287,Z287⟩,⟨Z1192,Z4163,Z1192,Z1192⟩,(R u101 Z1985 101),Z2618⟩,⟨⟨(R u12 Z576 12),Z3830,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1496,Z2140,Z2829⟩,⟨⟨(R u12 Z783 12),Z3979,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1641,Z2332,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1060 85),(R Z4097 u124 124),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1866,Z2435⟩,⟨⟨(R Z349 u69 69),Z3661,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1222,Z2023,Z2657⟩,⟨⟨(R Z665 u69 69),Z3876,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1530,(R Z2192 u11 11),Z2860⟩,⟨⟨Z811,Z4000,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),Z2356,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1103 85),Z4119,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2469⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3719,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1288,Z2050,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z706,Z3913,Z706,Z706⟩,Z1550,(R u12 Z2233 12),Z2908⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4021,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u114 Z1758 114),Z2376,Z3155⟩⟩,⟨⟨⟨Z164,Z3508,Z164,Z164⟩,⟨(R u21 Z1142 21),(R Z4138 u124 124),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1938 101),Z2488⟩,⟨⟨Z502,Z3769,Z502,Z502⟩,(R u28 (R u12 Z1406 12) 28),(R u57 Z2070 57),(R u114 Z2792 114)⟩,⟨⟨Z740,Z3959,Z740,Z740⟩,Z1588,(R (R Z2274 u76 76) u124 124),(R u57 Z2927 57)⟩,⟨⟨(R Z957 u27 27),Z4039,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1800,Z2394,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3300,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,(R Z4076 u124 124),Z1022,Z1022⟩,Z1845,Z2421⟩,⟨⟨Z293,Z3615,Z293,Z293⟩,⟨Z1201,Z4167,Z1201,Z1201⟩,(R u101 Z1995 101),Z2639⟩,⟨⟨Z618,Z3858,Z618,Z618⟩,Z1510,Z2144,Z2839⟩,⟨⟨(R u12 Z788 12),Z3983,(R u12 Z788 12),(R u12 Z788 12)⟩,(R Z1653 u92 92),Z2340,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1065 85),Z4102,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1870,(R Z2456 u64 64)⟩,⟨⟨Z377,Z3668,Z377,Z377⟩,Z1226,Z2029,Z2667⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,Z1537,(R u75 Z2205 75),(R Z2881 u64 64)⟩,⟨⟨Z818,Z4007,Z818,Z818⟩,Z1727,Z2362,Z3105⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3437,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1107 85),Z4123,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1908 37),Z2474⟩,⟨⟨(R u12 Z462 12),Z3737,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1313,Z2054,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z713,Z3943,Z713,Z713⟩,Z1557,(R u12 Z2238 12),(R u57 Z2914 57)⟩,⟨⟨Z920,Z4025,Z920,Z920⟩,Z1771,Z2380,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z179,Z3519,Z179,Z179⟩,⟨(R u85 Z1157 85),Z4149,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1957,(R u114 Z2580 114)⟩,⟨⟨(R Z506 u76 76),Z3789,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u28 (R u12 Z1411 12) 28),(R u121 Z2093 121),(R u114 Z2796 114)⟩,⟨⟨(R u75 Z751 75),Z3964,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1595,(R u37 Z2285 37),(R u121 Z2932 121)⟩,⟨⟨(R u91 Z970 91),Z4044,(R u91 Z970 91),(R u91 Z970 91)⟩,Z1813,Z2400,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4049,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1819,Z2408⟩,⟨⟨(R Z189 u76 76),Z3563,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 Z1168 85),(R Z4156 u124 124),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1962 37),(R u114 Z2591 114)⟩,⟨⟨(R u75 Z551 75),Z3820,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u21 Z1449 21),(R u121 Z2109 121),Z2811⟩,⟨⟨(R u75 Z768 75),Z3971,(R u75 Z768 75),(R u75 Z768 75)⟩,Z1606,(R u101 Z2310 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3311 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u92 92),Z4084,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1854,Z2428⟩,⟨⟨(R Z323 u5 5),Z3644,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1215,(R u101 Z2000 101),(R Z2646 u123 123)⟩,⟨⟨Z645,Z3863,Z645,Z645⟩,Z1517,Z2166,Z2850⟩,⟨⟨(R u12 Z794 12),Z3992,(R u12 Z794 12),(R u12 Z794 12)⟩,(R Z1658 u92 92),Z2345,(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,Z4109,Z1076,Z1076⟩,(R u101 Z1891 101),(R Z2461 u64 64)⟩,⟨⟨Z404,Z3708,Z404,Z404⟩,(R u57 Z1245 57),Z2043,Z2680⟩,⟨⟨Z692,Z3896,Z692,Z692⟩,Z1542,Z2226,Z2889⟩,⟨⟨Z830,(R Z4012 u124 124),Z830,Z830⟩,Z1751,Z2369,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3458,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u85 Z1112 85),Z4129,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1915 37),Z2480⟩,⟨⟨(R u12 Z473 12),Z3758,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1337 u92 92),Z2059,Z2767⟩,⟨⟨Z720,Z3951,Z720,Z720⟩,(R u91 Z1580 91),(R u12 Z2243 12),(R u57 Z2920 57)⟩,⟨⟨(R u114 Z925 114),(R Z4031 u124 124),(R u114 Z925 114),(R u114 Z925 114)⟩,Z1785,Z2386,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3262 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z997 28),Z4068,(R u28 Z997 28),(R u28 Z997 28)⟩,Z1825,Z2413⟩,⟨⟨(R Z270 u5 5),Z3570,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1182,Z4160,Z1182,Z1182⟩,(R u37 Z1972 37),Z2600⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3826,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R u85 Z1481 85),Z2135,Z2815⟩,⟨⟨Z779,Z3976,Z779,Z779⟩,Z1635,Z2325,(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u92 92),Z4093,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1863,Z2432⟩,⟨⟨Z335,Z3654,Z335,Z335⟩,Z1219,Z2017,Z2654⟩,⟨⟨Z651,Z3873,Z651,Z651⟩,Z1521,Z2170,Z2856⟩,⟨⟨Z805,Z3996,Z805,Z805⟩,(R u37 (R u1 Z1678 1) 37),Z2349,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1082 21),Z4114,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1896 101),Z2466⟩,⟨⟨(R u65 Z437 65),Z3715,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2047,(R u114 Z2689 114)⟩,⟨⟨Z698,Z3901,Z698,Z698⟩,Z1546,(R u12 Z2230 12),Z2901⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4016,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u114 Z1755 114),Z2373,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3491,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u21 Z1131 21),Z4135,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1935 101),Z2485⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,(R u91 (R u75 Z1379 75) 91),Z2063,(R Z2778 u50 50)⟩,⟨⟨Z724,Z3956,Z724,Z724⟩,(R u91 Z1585 91),Z2260,(R u57 Z2924 57)⟩,⟨⟨(R u114 Z929 114),Z4036,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1797,Z2390,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1012,Z4073,Z1012,Z1012⟩,Z1842,Z2417⟩,⟨⟨Z288,Z3609,Z288,Z288⟩,⟨Z1195,Z4164,Z1195,Z1195⟩,(R u101 Z1986 101),Z2619⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3831,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1500,Z2141,Z2830⟩,⟨⟨(R u12 Z784 12),Z3980,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1646,Z2333,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1061 85),(R Z4098 u124 124),(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1867,Z2437⟩,⟨⟨(R Z352 u69 69),Z3663,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1223,Z2025,Z2664⟩,⟨⟨(R Z666 u69 69),Z3878,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,(R Z2193 u11 11),Z2862⟩,⟨⟨Z812,Z4003,Z812,Z812⟩,(R u101 (R u65 Z1704 65) 101),Z2358,(R u28 Z3061 28)⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3433,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1104 85),Z4120,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1905,Z2471⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3721,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u28 Z1289 28),Z2051,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z709,(R Z3915 u124 124),Z709,Z709⟩,Z1551,Z2235,Z2909⟩,⟨⟨Z883,Z4022,Z883,Z883⟩,Z1760,Z2377,Z3158⟩⟩,⟨⟨⟨Z173,Z3509,Z173,Z173⟩,⟨(R u21 Z1143 21),Z4139,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1939 101),(R Z2511 u50 50)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R u28 (R u12 Z1408 12) 28),(R u57 Z2074 57),Z2793⟩,⟨⟨(R Z746 u11 11),Z3960,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1589,(R (R Z2275 u76 76) u124 124),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z967 91),Z4040,(R u91 Z967 91),(R u91 Z967 91)⟩,Z1801,Z2395,Z3209⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3304,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1027,Z4077,Z1027,Z1027⟩,Z1846,Z2424⟩,⟨⟨(R Z294 u69 69),Z3616,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1202,(R u101 Z1996 101),(R Z2641 u123 123)⟩,⟨⟨Z619,Z3859,Z619,Z619⟩,Z1512,Z2152,Z2840⟩,⟨⟨(R u12 Z789 12),Z3984,(R u12 Z789 12),(R u12 Z789 12)⟩,(R Z1654 u92 92),Z2341,(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1066 85),Z4103,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1873 37),Z2457⟩,⟨⟨Z400,Z3670,Z400,Z400⟩,Z1227,Z2030,(R u114 Z2674 114)⟩,⟨⟨Z674,Z3882,Z674,Z674⟩,Z1538,(R Z2217 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z819,Z4008,Z819,Z819⟩,(R Z1735 u50 50),Z2365,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1108 85),Z4124,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1909 37),Z2475⟩,⟨⟨(R u12 Z463 12),Z3742,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1331,Z2055,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z715,Z3944,Z715,Z715⟩,Z1563,(R u12 Z2239 12),(R u57 Z2915 57)⟩,⟨⟨Z921,Z4027,Z921,Z921⟩,Z1773,Z2381,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z180,Z3521,Z180,Z180⟩,⟨(R u85 Z1158 85),Z4150,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z1958,(R u114 Z2586 114)⟩,⟨⟨(R Z507 u76 76),Z3791,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u28 Z1412 28),(R u121 Z2096 121),(R u114 Z2797 114)⟩,⟨⟨Z754,Z3966,Z754,Z754⟩,(R u91 Z1596 91),(R u37 Z2291 37),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z971 91),Z4045,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1814,Z2401,(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z4065,Z985,Z985⟩,Z1821,Z2409⟩,⟨⟨(R Z191 u76 76),Z3564,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u85 Z1170 85),(R Z4157 u124 124),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1969 37),(R u114 Z2592 114)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3821,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u21 Z1456 21),Z2112,Z2812⟩,⟨⟨Z774,Z3972,Z774,Z774⟩,Z1609,(R u101 Z2311 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3312 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z4085,Z1038,Z1038⟩,Z1857,Z2429⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,Z1216,Z2009,Z2647⟩,⟨⟨Z647,Z3864,Z647,Z647⟩,Z1518,Z2167,Z2851⟩,⟨⟨(R u12 Z795 12),Z3993,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2346,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1078 21),Z4110,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1892 101),Z2462⟩,⟨⟨Z405,Z3710,Z405,Z405⟩,(R u121 (R u91 Z1265 91) 121),Z2044,Z2683⟩,⟨⟨Z693,Z3897,Z693,Z693⟩,Z1543,(R u12 Z2227 12),Z2893⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4013,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u114 Z1752 114),Z2370,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3463,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1128,(R Z4130 u124 124),Z1128,Z1128⟩,(R u101 Z1932 101),Z2482⟩,⟨⟨(R u12 Z474 12),Z3759,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1338 u92 92),Z2060,Z2768⟩,⟨⟨Z721,Z3952,Z721,Z721⟩,Z1582,Z2250,(R u57 Z2921 57)⟩,⟨⟨Z926,Z4032,Z926,Z926⟩,Z1787,Z2387,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1006 28),Z4069,(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z1831,Z2414⟩,⟨⟨Z284,Z3598,Z284,Z284⟩,⟨Z1190,Z4161,Z1190,Z1190⟩,(R u37 Z1974 37),Z2615⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3828,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,(R u85 Z1482 85),Z2138,Z2823⟩,⟨⟨Z781,Z3977,Z781,Z781⟩,Z1636,Z2329,Z2946⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1052 21),Z4094,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1864,Z2433⟩,⟨⟨Z336,Z3656,Z336,Z336⟩,Z1220,Z2019,Z2655⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,Z1527,Z2181,Z2858⟩,⟨⟨Z806,Z3997,Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),Z2351,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3401,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u21 Z1085 21),Z4115,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1898 101),Z2467⟩,⟨⟨(R u65 Z440 65),Z3716,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2048,Z2692⟩,⟨⟨Z700,Z3903,Z700,Z700⟩,Z1548,Z2231,Z2906⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4017,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1756,Z2374,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3501,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u21 Z1133 21),Z4136,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1936 101),Z2486⟩,⟨⟨Z492,Z3763,Z492,Z492⟩,(R u91 (R u75 Z1384 75) 91),Z2064,(R u114 Z2790 114)⟩,⟨⟨Z734,Z3957,Z734,Z734⟩,(R u91 Z1586 91),(R (R Z2272 u76 76) u124 124),(R u57 Z2925 57)⟩,⟨⟨Z930,Z4037,Z930,Z930⟩,Z1798,Z2391,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3298,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,Z4074,Z1016,Z1016⟩,Z1843,Z2418⟩,⟨⟨Z289,Z3611,Z289,Z289⟩,⟨Z1196,(R Z4165 u124 124),Z1196,Z1196⟩,(R u101 Z1987 101),Z2620⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3833,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,Z1506,Z2142,Z2837⟩,⟨⟨Z786,Z3981,Z786,Z786⟩,Z1647,Z2335,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1062 85),Z4100,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1868,Z2439⟩,⟨⟨Z353,Z3665,Z353,Z353⟩,Z1224,Z2026,Z2665⟩,⟨⟨(R Z669 u69 69),Z3879,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1533,(R Z2194 u11 11),Z2871⟩,⟨⟨Z813,Z4004,Z813,Z813⟩,Z1712,Z2359,(R u28 Z3067 28)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1105 85),(R Z4121 u124 124),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1906 37),Z2472⟩,⟨⟨(R u65 Z450 65),Z3722,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1300 28),Z2052,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z710,Z3940,Z710,Z710⟩,Z1552,(R u12 Z2236 12),Z2910⟩,⟨⟨(R Z906 u50 50),Z4023,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1765,Z2378,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z174,Z3514,Z174,Z174⟩,⟨(R u21 Z1144 21),Z4140,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 Z1940 101),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,(R u28 Z1409 28),(R u57 Z2076 57),Z2794⟩,⟨⟨(R Z747 u11 11),Z3962,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u91 Z1591 91),Z2276,(R u57 Z2929 57)⟩,⟨⟨Z968,Z4041,Z968,Z968⟩,Z1808,Z2398,Z3210⟩⟩⟩,⟨⟨⟨⟨Z35,Z3305,Z35,Z35⟩,⟨Z1028,Z4078,Z1028,Z1028⟩,Z1848,Z2425⟩,⟨⟨(R Z296 u69 69),Z3620,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1204,(R u101 Z1997 101),(R Z2642 u123 123)⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,Z1513,Z2156,Z2841⟩,⟨⟨(R u12 Z790 12),Z3987,(R u12 Z790 12),(R u12 Z790 12)⟩,(R Z1655 u92 92),Z2342,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1068 85),Z4104,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2458 u64 64)⟩,⟨⟨Z401,Z3680,Z401,Z401⟩,Z1228,Z2031,(R u114 Z2676 114)⟩,⟨⟨Z681,Z3883,Z681,Z681⟩,Z1539,Z2223,(R Z2884 u64 64)⟩,⟨⟨Z823,Z4009,Z823,Z823⟩,(R Z1737 u50 50),Z2366,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z141,Z3449,Z141,Z141⟩,⟨(R u85 Z1109 85),Z4126,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1910 37),Z2476⟩,⟨⟨Z465,Z3746,Z465,Z465⟩,Z1334,Z2056,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z717,Z3946,Z717,Z717⟩,Z1569,Z2240,(R u57 Z2916 57)⟩,⟨⟨(R u114 Z922 114),Z4028,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1774,Z2382,Z3183⟩⟩,⟨⟨⟨Z183,Z3524,Z183,Z183⟩,⟨(R u85 Z1159 85),(R Z4151 u124 124),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1959 37),(R u114 Z2588 114)⟩,⟨⟨(R Z508 u76 76),Z3810,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u28 (R u12 Z1413 12) 28),(R u121 Z2100 121),(R u114 Z2798 114)⟩,⟨⟨(R u75 Z757 75),Z3968,(R u75 Z757 75),(R u75 Z757 75)⟩,(R u91 Z1597 91),Z2299,(R u121 Z2934 121)⟩,⟨⟨Z972,Z4046,Z972,Z972⟩,Z1815,Z2402,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3259 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z989,Z4066,Z989,Z989⟩,Z1822,Z2411⟩,⟨⟨Z261,Z3566,Z261,Z261⟩,⟨(R u85 Z1171 85),Z4158,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1970 37),(R u114 Z2593 114)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3823,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u85 Z1475 85),Z2117,Z2813⟩,⟨⟨Z777,Z3974,Z777,Z777⟩,(R Z1630 u64 64),(R u101 Z2317 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3316 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),Z4086,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1859,Z2430⟩,⟨⟨Z333,Z3652,Z333,Z333⟩,Z1217,Z2011,Z2652⟩,⟨⟨Z648,Z3866,Z648,Z648⟩,Z1519,Z2168,Z2852⟩,⟨⟨(R u12 Z796 12),Z3994,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2347,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1079 21),(R Z4111 u124 124),(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u101 Z1894 101),Z2464⟩,⟨⟨(R Z429 u11 11),Z3712,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u121 Z1268 121),Z2045,(R u114 Z2685 114)⟩,⟨⟨Z694,Z3899,Z694,Z694⟩,Z1544,Z2228,Z2895⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4014,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1753,Z2371,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3467,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1129,Z4132,Z1129,Z1129⟩,(R u101 Z1933 101),Z2483⟩,⟨⟨(R u12 Z475 12),Z3760,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1339,Z2061,Z2773⟩,⟨⟨Z722,Z3954,Z722,Z722⟩,Z1583,Z2251,(R u57 Z2922 57)⟩,⟨⟨(R u114 Z927 114),Z4033,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1788,Z2388,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1007 28),Z4070,(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z1839,Z2415⟩,⟨⟨Z286,Z3603,Z286,Z286⟩,⟨Z1191,(R Z4162 u124 124),Z1191,Z1191⟩,Z1983,Z2616⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z3829,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,(R u85 Z1488 85),Z2139,Z2824⟩,⟨⟨(R u12 Z782 12),(R Z3978 u124 124),(R u12 Z782 12),(R u12 Z782 12)⟩,Z1640,Z2330,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4096,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1865,Z2434⟩,⟨⟨Z346,Z3658,Z346,Z346⟩,Z1221,Z2022,Z2656⟩,⟨⟨Z660,Z3875,Z660,Z660⟩,Z1529,Z2191,Z2859⟩,⟨⟨Z807,Z3998,Z807,Z807⟩,(R u101 (R u65 Z1698 65) 101),Z2353,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3410,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1086 21),Z4117,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1901 101),Z2468⟩,⟨⟨(R u65 Z441 65),Z3718,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1280 121),Z2049,(R Z2698 u124 124)⟩,⟨⟨Z701,Z3905,Z701,Z701⟩,Z1549,(R u12 Z2232 12),Z2907⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4019,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u114 Z1757 114),Z2375,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3505,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u21 Z1140 21),Z4137,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1937 101),Z2487⟩,⟨⟨Z495,Z3764,Z495,Z495⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u57 Z2067 57),(R u114 Z2791 114)⟩,⟨⟨Z738,(R Z3958 u124 124),Z738,Z738⟩,Z1587,(R (R Z2273 u76 76) u124 124),(R u57 Z2926 57)⟩,⟨⟨Z936,Z4038,Z936,Z936⟩,Z1799,Z2392,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3299,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4075,Z1019,Z1019⟩,Z1844,Z2420⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨Z1198,(R Z4166 u124 124),Z1198,Z1198⟩,(R u101 Z1988 101),Z2630⟩,⟨⟨(R u12 (R Z587 u11 11) 12),Z3854,(R u12 (R Z587 u11 11) 12),(R u12 (R Z587 u11 11) 12)⟩,Z1507,Z2143,Z2838⟩,⟨⟨Z787,Z3982,Z787,Z787⟩,Z1648,Z2336,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3331,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1064 85),Z4101,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1869,Z2444⟩,⟨⟨Z366,Z3666,Z366,Z366⟩,Z1225,Z2028,Z2666⟩,⟨⟨(R Z670 u69 69),Z3880,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1536,(R Z2195 u11 11),(R Z2880 u64 64)⟩,⟨⟨Z817,Z4006,Z817,Z817⟩,Z1723,Z2361,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3436,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1106 85),Z4122,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1907 37),Z2473⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,(R u28 Z1304 28),Z2053,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z712,Z3942,Z712,Z712⟩,Z1553,Z2237,Z2911⟩,⟨⟨(R Z908 u50 50),Z4024,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1770,Z2379,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z177,Z3517,Z177,Z177⟩,⟨(R u85 Z1156 85),Z4148,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1941 101),(R u114 Z2574 114)⟩,⟨⟨Z505,Z3787,Z505,Z505⟩,(R u28 (R u12 Z1410 12) 28),(R u57 Z2080 57),Z2795⟩,⟨⟨(R Z749 u11 11),Z3963,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u91 Z1592 91),(R u37 Z2278 37),(R u121 Z2931 121)⟩,⟨⟨Z969,Z4043,Z969,Z969⟩,Z1811,Z2399,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1851,Z2426⟩,⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R u101 Z1998 101),(R Z2644 u123 123)⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,Z1515,Z2164,Z2842⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,Z1656,Z2343,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z87,Z3341,Z87,Z87⟩,⟨(R u85 Z1069 85),Z4105,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1889 101),(R Z2459 u64 64)⟩,⟨⟨Z402,Z3689,Z402,Z402⟩,Z1231,Z2034,(R u114 Z2677 114)⟩,⟨⟨Z683,Z3885,Z683,Z683⟩,Z1540,Z2224,(R Z2885 u64 64)⟩,⟨⟨(R Z824 u76 76),Z4010,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1749,Z2367,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3452,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u85 Z1110 85),Z4127,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1911 37),Z2477⟩,⟨⟨(R u12 Z471 12),Z3752,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1335 u92 92),Z2057,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z718,Z3948,Z718,Z718⟩,Z1573,(R u12 Z2241 12),(R u57 Z2917 57)⟩,⟨⟨Z923,Z4029,Z923,Z923⟩,Z1775,Z2383,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z186,Z3525,Z186,Z186⟩,⟨(R u85 Z1166 85),Z4153,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u37 Z1960 37),(R u114 Z2589 114)⟩,⟨⟨(R Z511 u76 76),Z3816,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u28 (R u12 Z1414 12) 28),(R u121 Z2102 121),Z2803⟩,⟨⟨(R u75 Z761 75),Z3969,(R u75 Z761 75),(R u75 Z761 75)⟩,(R u91 Z1598 91),(R u101 Z2304 101),(R u121 Z2939 121)⟩,⟨⟨(R u91 Z979 91),(R Z4047 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1817,Z2404,(R Z3235 u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
