import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 680003) (lf 1007735)) (node (node (lf 95118293049477) (lf 139649252048936) (lf 95118293049477) (lf 95118293049477)) (lf 7315267629) (lf 7583965261) (lf 3326211)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 53332690001999) (lf 3522871)) (node (lf 52231030431767) (lf 4094074909) (lf 108203214782563847118569510) (lf 3211631))) (node (node (node (lf 10000343173) (lf 10603487262) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 1477237857751449608) (lf 7986667575)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 1008921229322190992) (lf 3424537)) (node (lf 1253401) (lf 1499191) (lf 123710025162959) (lf 3375433)) (node (lf 18144022470681) (lf 69823350956063) (lf 909419) (lf 3187075))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 31338833158153) (lf 1053962173398220994) (lf 2089087)) (node (node (lf 1946361877) (lf 14362894422) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 12617996332616565440534) (lf 3211559)) (node (lf 119307280490633) (lf 104465886920854) (lf 1843297) (lf 3473749)) (node (lf 35736342700049) (lf 140200686117039) (lf 69826572574823) (lf 83572547584016))) (node (node (node (lf 2751668233) (lf 1925283) (lf 2751668233) (lf 2751668233)) (lf 1044931881915941000) (lf 100949364644900102929432590) (lf 17249067201)) (node (node (lf 17044108140551) (lf 15772336214) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783057) (lf 1794139) (lf 3457327)) (node (lf 981886983818403986) (lf 12819341499) (lf 9445746397715736690848) (lf 3473761)) (node (lf 88521223381137) (lf 11806208975238779568176) (lf 13577312605488510992464) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 10469408796) (lf 1597573) (lf 1597573)) (lf 3557105701) (lf 5839118407) (lf 1007715)) (node (node (lf 25840603766799) (lf 1597492) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 6510223377) (lf 3482023)) (node (lf 100615582834823) (lf 3691405331) (lf 69825498701855) (lf 3326265)) (node (lf 122608365609119) (lf 106115557073053) (lf 7047274537) (lf 3408241))) (node (node (node (lf 11074183301) (lf 100066161770526) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 647245) (lf 17248887001)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 679955) (lf 3244315)) (node (lf 31337759301641) (lf 34638307581975) (lf 140202833862815) (lf 3490121)) (node (lf 18144022437905) (lf 69823216672815) (lf 1958123) (lf 3416479))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 89464347826474012186542088) (lf 14832771277) (lf 14093884496544902398014)) (node (node (lf 29139004465157) (lf 1597542) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605737) (lf 122610110881943) (lf 3375401)) (node (lf 972865490711134356) (lf 35737953558569) (lf 193520556818464) (lf 3408215)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 69826572574767) (lf 92368640737296))) (node (node (node (lf 84122371432581) (lf 17046986878) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 14027448463) (lf 17248952545)) (node (node (lf 47830433718279) (lf 15033262176) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833321) (lf 14967087323) (lf 3309873)) (node (lf 10478020867438799912972) (lf 1548349) (lf 7315726373) (lf 3375461)) (node (lf 123705863938193) (lf 11806208974138999439392) (lf 13577312604388730732592) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 88253503491431971867082756) (lf 6912794631) (lf 811059)) (node (node (lf 113810124972175) (lf 876596) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 132506252353743) (lf 3383707)) (node (lf 118208171532435) (lf 33538930286613) (lf 69825364418639) (lf 3277119)) (node (lf 122608365592727) (lf 35738356244535) (lf 925801) (lf 3506545))) (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (lf 819750800901554310) (lf 1679555) (lf 1007675)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 22817685524) (lf 3522845)) (node (lf 10330320810210796666888) (lf 93696104703966975552176150) (lf 140202699579599) (lf 3244363)) (node (lf 53328528793617) (lf 96114251527134608856825886) (lf 7584194605) (lf 3539325))) (node (node (node (lf 22541666164743) (lf 1335363) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289447) (lf 1695823) (lf 141304358756543)) (node (node (lf 86321931657363) (lf 1925315) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 122060287959190) (lf 3506473)) (node (lf 17044376608787) (lf 35737953542169) (lf 141302345490653) (lf 3539287)) (node (lf 106113677910173) (lf 140200551768223) (lf 110621361578709332567638062) (lf 9664225296))) (node (node (node (lf 756683911430455428) (lf 11274838056) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532079) (lf 16040845519) (lf 1157564758318907584)) (node (node (lf 30238650327047) (lf 876646) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 123160135155916) (lf 3473717)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 195720318304292) (lf 3506533)) (node (lf 123708011454617) (lf 141300197728433) (lf 141303419314353) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 113263053914246) (lf 8523800663)) (node (node (lf 26939175837705) (lf 105565330604086) (lf 26939175837705) (lf 26939175837705)) (lf 3288719399) (lf 123709085556881) (lf 3211543)) (node (lf 118209782210711) (lf 11363464596172608782356) (lf 105785658228184424664121374) (lf 3440961)) (node (lf 8191210140627843104918) (lf 35738356211743) (lf 16175145129) (lf 3424627))) (node (node (node (lf 79187223900077411688054791) (lf 15771877406) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 22542605918217) (lf 1794255) (lf 208915397443644)) (node (node (lf 1677893651) (lf 15772155968) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 2785300) (lf 3522847)) (node (lf 10330428900450345582600) (lf 104465886920854) (lf 9371954918371161194702) (lf 3293521)) (node (lf 53328528777241) (lf 106115691372719) (lf 892973) (lf 3441023))) (node (node (node (lf 1677795333) (lf 15033720928) (lf 1677795333) (lf 1677795333)) (lf 1044931881915957412) (lf 6375989319) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 3244331)) (node (lf 10404369013426366930962) (lf 1531963) (lf 141302345474257) (lf 3342687)) (node (lf 123705863954585) (lf 1581121) (lf 1144045712696787118) (lf 9664512016))) (node (node (node (lf 86321394720901) (lf 11275124776) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 6510223439) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 16107044971) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 1826911) (lf 3408183)) (node (lf 52229017165847) (lf 4362575917) (lf 61029808365607) (lf 3424615)) (node (lf 417827) (lf 1153027620231053472) (lf 8892402629997261095088) (lf 10201382936))))) (node (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 811075) (lf 974947)) (node (node (lf 112710479093893) (lf 12214255668) (lf 112710479093893) (lf 112710479093893)) (lf 3020201997) (lf 5436448785) (lf 3350935)) (node (lf 87421443301511) (lf 3959857203) (lf 69825498701911) (lf 3211577)) (node (lf 86441664369572614550798358) (lf 4094009373) (lf 1908841) (lf 3285391))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 180326886850568) (lf 2105577)) (node (node (lf 7674566190327676371080) (lf 12214648886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 1080978823360118928) (lf 3473689)) (node (lf 18143619768341) (lf 34638441930803) (lf 140202833862871) (lf 3408201)) (node (lf 18144022470673) (lf 34638576148511) (lf 876643) (lf 3219847))) (node (node (node (lf 11208351879) (lf 426019) (lf 11208351879) (lf 11208351879)) (lf 31339370061833) (lf 1679437) (lf 69826438225983)) (node (node (lf 29138736029701) (lf 15033172035) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 12618104422856248672278) (lf 3227943)) (node (lf 119307817394313) (lf 35737953558581) (lf 53332689952801) (lf 3490133)) (node (lf 53328528744465) (lf 140200686117023) (lf 62129856897103) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 14027448519) (lf 141304358904033)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 6376087635) (lf 3178801)) (node (lf 981886983952621714) (lf 12685107355) (lf 9445746396616225063072) (lf 3490145)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 13577312605488510992432) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 6912860231) (lf 1007699)) (node (node (lf 43432789811215) (lf 14362001460) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 7583965201) (lf 3514795)) (node (lf 118207768879239) (lf 33538661834773) (lf 69825364451415) (lf 3178813)) (node (lf 105014032031895) (lf 105565801365676) (lf 7584161895) (lf 3441009))) (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 745549) (lf 17181769944)) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (lf 7449468943) (lf 6107619411) (lf 3293467)) (node (lf 31338296188949) (lf 93694038668630720082395158) (lf 140202699612375) (lf 3539273)) (node (lf 35736342749209) (lf 69823216672799) (lf 1941613) (lf 3441021))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 89464347826477860678582280) (lf 15906513101) (lf 14093884496544365527102)) (node (node (lf 3557007381) (lf 876611) (lf 3557007381) (lf 3557007381)) (lf 62125695672361) (lf 122609976533143) (lf 3408169)) (node (lf 972861642219094152) (lf 35737953558553) (lf 1585320401457250336) (lf 3424599)) (node (lf 87046200935750735069642768) (lf 105015642808479) (lf 69826438291535) (lf 9664102416))) (node (node (node (lf 92918464454789) (lf 11274715176) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 14966972615) (lf 17248952513)) (node (node (lf 47832447000599) (lf 15772418144) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 14832853147) (lf 3375413)) (node (lf 103914386186389) (lf 35738222026805) (lf 195720318353506) (lf 3391845)) (node (lf 123708011454621) (lf 106115691323553) (lf 132507192074449) (lf 10200973336)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 56630687948871) (lf 679987)) (node (node (lf 927837190414786694) (lf 1925172) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992653) (lf 123709085573265) (lf 3178765)) (node (lf 118209782145171) (lf 31339638464533) (lf 52232641437727) (lf 3350935)) (node (lf 122608365592719) (lf 35738356244511) (lf 7584161833) (lf 3539313))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 1794253) (lf 8523833435)) (node (node (lf 84672462880915) (lf 123158187999296) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 22817685524) (lf 3408159)) (node (lf 10330428900450345598996) (lf 93696104730989123407757334) (lf 122609976598687) (lf 3293515)) (node (lf 53330676293663) (lf 106115691405495) (lf 7584194637) (lf 3359103))) (node (node (node (lf 1677795335) (lf 14362001443) (lf 1677795335) (lf 1677795335)) (lf 128104447402121) (lf 5436465223) (lf 140754603065566)) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (lf 62125695639569) (lf 118761685827734) (lf 3522857)) (node (lf 32437673631771) (lf 31339638497305) (lf 123710025212065) (lf 3391835)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 140203907735759) (lf 13087408144))) (node (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 14966972559) (lf 3162371)) (node (node (lf 47830836371463) (lf 1925222) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607913) (lf 123160135155868) (lf 3506485)) (node (lf 8117414157133615890572) (lf 35738221977645) (lf 195720318353444) (lf 3539301)) (node (lf 123708011454609) (lf 869299194305052832) (lf 132506789224625) (lf 13087473688)))) (node (node (node (node (lf 2483134469) (lf 15771861020) (lf 2483134469) (lf 2483134469)) (lf 56628003282983) (lf 5436399625) (lf 8523800631)) (node (node (lf 26940249612297) (lf 12214362166) (lf 26940249612297) (lf 26940249612297)) (lf 4228259887) (lf 132505178579089) (lf 3277079)) (node (lf 118209782145159) (lf 11363446580124630417428) (lf 123710025195735) (lf 3506497)) (node (lf 8191210140627843104910) (lf 69823350956087) (lf 16108036264) (lf 3506547))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (lf 31338833174537) (lf 1925327) (lf 25502367804)) (node (node (lf 29139004465171) (lf 131954281152576) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 1761367) (lf 3211553)) (node (lf 84122774184073) (lf 12752183462) (lf 8265145767599913156766) (lf 3375445)) (node (lf 35736342732817) (lf 106115691372703) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 835619) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 5302181903) (lf 140203706269886)) (node (node (lf 17044108140563) (lf 123159664394326) (lf 17044108140563) (lf 17044108140563)) (lf 91882494649641645491191824) (lf 14564384921) (lf 3260715)) (node (lf 87421711769747) (lf 4228358203) (lf 9445746397716005191888) (lf 3375457)) (node (lf 106113677910161) (lf 35738356260913) (lf 1974385) (lf 15771762704))) (node (node (node (lf 95117487743109) (lf 11275165736) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 7583965263) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 16108052592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320616) (lf 53332690034775) (lf 3424567)) (node (lf 52231030448159) (lf 4362575901) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 811043) (lf 1153027620096835744) (lf 9445818464107209818288) (lf 10201423896))))) (node (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 1630403) (lf 974931)) (node (node (lf 918828891648401540) (lf 12885426228) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315365933) (lf 62128917192781) (lf 3416479)) (node (lf 100615985504407) (lf 3557187603) (lf 53332690001951) (lf 3227961)) (node (lf 86441664369572614550798350) (lf 95507501207548606221221916) (lf 7584161895) (lf 3342703))) (node (node (node (lf 10000375941) (lf 92369580261406) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 1477237857751449608) (lf 2105561)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 712787) (lf 3490073)) (node (lf 13745439023113) (lf 34638441930775) (lf 123710025162911) (lf 3424585)) (node (lf 35736342749213) (lf 69823216705591) (lf 1007723) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1335348) (lf 13355835527) (lf 13355835527)) (lf 57728186064937) (lf 7315529805) (lf 14093884496544902529118)) (node (node (lf 1677893637) (lf 15033983072) (lf 1677893637) (lf 1677893637)) (lf 62125695688745) (lf 12618104419007622332438) (lf 3309863)) (node (lf 720660063086346376) (lf 31339772813353) (lf 193520556818512) (lf 3539285)) (node (lf 53330676293657) (lf 105015911309471) (lf 62129856897071) (lf 86871082516496))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 14966989007) (lf 141304358904001)) (node (node (lf 47830836387863) (lf 139652339056726) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 8255168603) (lf 3211569)) (node (lf 1286173) (lf 12819325083) (lf 843875) (lf 3514795)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 13577312605488510795824) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 3557138469) (lf 6912925767) (lf 1007667)) (node (node (lf 87420906365063) (lf 15033172020) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 62128917192721) (lf 3547567)) (node (lf 118209782161559) (lf 29140480991253) (lf 52232909938719) (lf 3309885)) (node (lf 122608365592731) (lf 103916332482716) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 1543577607) (lf 10603749406) (lf 1543577607) (lf 1543577607)) (lf 100616656707719) (lf 12175328519692063703106) (lf 1040507)) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (lf 91277957943850287122137102) (lf 5839151123) (lf 3391773)) (node (lf 31337759285257) (lf 93696104730989123407855654) (lf 122610245099679) (lf 3162443)) (node (lf 53328528793625) (lf 69823216607263) (lf 925805) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826477860678565896) (lf 15906611405) (lf 14093884494345342271550)) (node (node (lf 3556941829) (lf 1925187) (lf 3556941829) (lf 3556941829)) (lf 62126769446957) (lf 122060287959238) (lf 3424553)) (node (lf 972865490711134344) (lf 31339772715033) (lf 1585320401457250336) (lf 3473751)) (node (lf 88521357631641) (lf 140200551833775) (lf 69826438291503) (lf 100065222246416))) (node (node (node (lf 92919001325701) (lf 100066832859176) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 16040714439) (lf 17248821441)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607917) (lf 123709890977949) (lf 3391797)) (node (lf 6936696433977169445004) (lf 4362575931) (lf 1603340847951921188) (lf 3424613)) (node (lf 106113677861009) (lf 141300197744817) (lf 132507192074417) (lf 100065759117336)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569074278532) (lf 56630687883271) (lf 13651140118577370775602)) (node (node (lf 927837191354310790) (lf 16107044916) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 132505178595473) (lf 3440913)) (node (lf 100615985488007) (lf 33538661720085) (lf 69825364418591) (lf 3375425)) (node (lf 7010483411371519295630) (lf 69823350956091) (lf 860201) (lf 3359091))) (node (node (node (lf 4764917767) (lf 10604036126) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 1925325) (lf 8523833403)) (node (node (lf 1220629) (lf 12885737536) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 22817685524) (lf 3440927)) (node (lf 10330428896601853558792) (lf 93696104730988573316399126) (lf 140202699579551) (lf 3342667)) (node (lf 18143888220177) (lf 106115691405471) (lf 7584194605) (lf 3383707))) (node (node (node (lf 2751537159) (lf 14362632278) (lf 2751537159) (lf 2751537159)) (lf 128104984289417) (lf 6376005711) (lf 140754603065534)) (node (node (lf 83572884127876) (lf 16107724912) (lf 83572884127876) (lf 83572884127876)) (lf 62126769446929) (lf 122060220711062) (lf 3162411)) (node (lf 50029859676187) (lf 35737953443865) (lf 123710025179297) (lf 3211615)) (node (lf 88521357598865) (lf 9371810785588751483038) (lf 140203907735727) (lf 117657408552976))) (node (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (lf 1532067) (lf 16040714383) (lf 3187075)) (node (node (lf 47832447049751) (lf 16107044966) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 121510666272924) (lf 3522869)) (node (lf 1302559) (lf 35738221977629) (lf 57731273482279) (lf 3359079)) (node (lf 303139) (lf 1153027620231151792) (lf 9445818464107210014928) (lf 117657945423896)))) (node (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 30239321546759) (lf 180326886932550) (lf 7986798679)) (node (node (lf 82209907429036952849055752) (lf 13087719478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719375) (lf 132506252353681) (lf 3375385)) (node (lf 6715326495144419672198) (lf 11363464594523139899412) (lf 140202833862875) (lf 3522881)) (node (lf 8191210140627843072142) (lf 35738356146207) (lf 1925227) (lf 3252619))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 31339370061861) (lf 1794243) (lf 208915397443644)) (node (node (lf 3556941843) (lf 139650862661696) (lf 3556941843) (lf 3556941843)) (lf 16040583343) (lf 52232641372183) (lf 3244321)) (node (lf 119307817394327) (lf 12752183446) (lf 9371954918371161129118) (lf 3391829)) (node (lf 53328528777233) (lf 140200686117047) (lf 130307833036972) (lf 3506559))) (node (node (node (lf 1677860873) (lf 1335398) (lf 1677860873) (lf 1677860873)) (lf 1044928033423917192) (lf 7449862223) (lf 17249067249)) (node (node (lf 30238247673875) (lf 14362132566) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 15101272217) (lf 3309867)) (node (lf 102815008792731) (lf 4094124083) (lf 9445746397716005191840) (lf 3408225)) (node (lf 123705863954577) (lf 35738356260897) (lf 62129856946257) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 62128917192783) (lf 3260675)) (node (node (lf 87421443301523) (lf 17046683755) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 69825498701915) (lf 3473719)) (node (lf 52228882915351) (lf 33538661785629) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 1351843) (lf 1597507) (lf 9445818464106941382832) (lf 15771828248))))) (node (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 1630279) (lf 974899)) (node (node (lf 17043571204103) (lf 548916) (lf 17043571204103) (lf 17043571204103)) (lf 7315234829) (lf 7584096337) (lf 3449251)) (node (lf 118208171548823) (lf 3959873587) (lf 69825498701903) (lf 3309881)) (node (lf 86441664369572614550765582) (lf 106115557187741) (lf 860263) (lf 3375473))) (node (node (node (lf 11074117765) (lf 10603626526) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 180326886932488) (lf 1908953)) (node (node (lf 7674638256168252833928) (lf 15772074038) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243471) (lf 745555) (lf 3522841)) (node (lf 31337759301653) (lf 31339772698647) (lf 140202833862863) (lf 3457353)) (node (lf 53328528793629) (lf 34638307647519) (lf 1941739) (lf 3391869))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 89464347826477860678582308) (lf 7315496973) (lf 14093884496544902529086)) (node (node (lf 3556974613) (lf 835651) (lf 3556974613) (lf 3556974613)) (lf 62126769446959) (lf 12618104422856248573974) (lf 3326247)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 1585320401457250336) (lf 3359063)) (node (lf 53330676293649) (lf 140200551866551) (lf 69826572574799) (lf 10939924496))) (node (node (node (lf 92919001325703) (lf 17046683683) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 16040730831) (lf 141304358772929)) (node (node (lf 30238247673863) (lf 15033221216) (lf 30238247673863) (lf 30238247673863)) (lf 97318390276241) (lf 12765696389844703002650) (lf 3244337)) (node (lf 10478020867438799962132) (lf 104466222637210) (lf 7315677221) (lf 3539297)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 13577312605488242360368) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 3557072901) (lf 5839052807) (lf 811091)) (node (node (lf 96217938927759) (lf 835636) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 101553901350691461298487312) (lf 3358983)) (node (lf 100615985488019) (lf 33538930286629) (lf 69825364451359) (lf 3211583)) (node (lf 105014031999119) (lf 1564735) (lf 7047274537) (lf 3482023))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (lf 783718705347707014) (lf 1695949) (lf 1007707)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 2785362) (lf 3440925)) (node (lf 31338296188937) (lf 93696104730989123407855638) (lf 140202699612319) (lf 3195211)) (node (lf 35736342749201) (lf 96111964126363120197550110) (lf 7584194637) (lf 3506557))) (node (node (node (lf 1122313) (lf 548899) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 14832738445) (lf 115457101795695841518534718)) (node (node (lf 83417800140907063963435012) (lf 1597547) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416572945) (lf 999917878962077846) (lf 3457321)) (node (lf 972865490711117960) (lf 35737953542185) (lf 193520556703776) (lf 3490135)) (node (lf 88521357631633) (lf 140200551833759) (lf 110620845065368920025317422) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 13893165199) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833297) (lf 123709890863261) (lf 3424565)) (node (lf 8117288054694580748428) (lf 4094124085) (lf 195720049868836) (lf 3457381)) (node (lf 123705863905425) (lf 141300197744801) (lf 141303419363537) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 10469818396) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 117661570228418) (lf 8523800679)) (node (node (lf 1187857) (lf 17046683700) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 132506252353741) (lf 3178773)) (node (lf 118208171532423) (lf 11363464596172608782372) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 8191075032088930599054) (lf 35738356211759) (lf 7584161833) (lf 3391859))) (node (node (node (lf 4765048839) (lf 10604077086) (lf 4765048839) (lf 4765048839)) (lf 31338833174565) (lf 1695939) (lf 25502367852)) (node (node (lf 29138736029715) (lf 12885778496) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 22817685524) (lf 3490079)) (node (lf 10330428900450345598984) (lf 105015642742935) (lf 140202699514015) (lf 3359055)) (node (lf 35736342732825) (lf 140200686117051) (lf 893005) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 15033172003) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 7449747535) (lf 140754602934462)) (node (node (lf 85771907383428) (lf 17046683715) (lf 85771907383428) (lf 85771907383428)) (lf 91880723694654925561987088) (lf 15101272279) (lf 3195179)) (node (lf 10404224882845128286226) (lf 11511056563710617518104) (lf 123709890961617) (lf 3318163)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 1080995317913600174) (lf 123154966773776))) (node (node (node (lf 9887797121270329483268) (lf 123156577386536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925307) (lf 1712209) (lf 3195139)) (node (node (lf 47832446984199) (lf 17046683750) (lf 47832446984199) (lf 47832446984199)) (lf 132504104607889) (lf 123160135041180) (lf 3359031)) (node (lf 34636831121431) (lf 4362575925) (lf 61029808365639) (lf 3408231)) (node (lf 319523) (lf 1153027620231151776) (lf 9445818464107210014896) (lf 123155503644696)))) (node (node (node (node (lf 9463472261) (lf 139648446742556) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 180325276237832) (lf 7986798647)) (node (node (lf 97316511015049) (lf 117659958689846) (lf 97316511015049) (lf 97316511015049)) (lf 7449485359) (lf 1080987069898670284) (lf 3408153)) (node (lf 7896026205551422750854) (lf 11363464596172608667668) (lf 123710025195679) (lf 3547567)) (node (lf 1318945) (lf 69823350956079) (lf 893035) (lf 3449251))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 26940786647049) (lf 1925339) (lf 25502253116)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 12618104422856248672326) (lf 3227941)) (node (lf 119307280507017) (lf 12282282134) (lf 9371950412022486253726) (lf 3424597)) (node (lf 53330676293661) (lf 106115691307167) (lf 1957999) (lf 3539327))) (node (node (node (lf 2751602697) (lf 1335403) (lf 2751602697) (lf 2751602697)) (lf 1044931881915957384) (lf 7449731087) (lf 17249067233)) (node (node (lf 47830433718291) (lf 14362173526) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 123159866687640) (lf 3326251)) (node (lf 120407194837147) (lf 8254906427) (lf 9445746397716005126304) (lf 3440993)) (node (lf 123708011454623) (lf 96716463925156082222497824) (lf 62129856946225) (lf 139647641436176))) (node (node (node (lf 112710479126669) (lf 131952670539816) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 6510223437) (lf 3293443)) (node (node (lf 100615582834835) (lf 17047576702) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 53332690034719) (lf 3506487)) (node (lf 52231030431771) (lf 4094074925) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 1368227) (lf 581699) (lf 9445818463007429755056) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa481c40d097d 0x52209c4130a02 0x1d7a482c06300d2 0x1524483c6a10f3e) (w 0x1922484c0c70266 0x186c1d5890b8c5a 0x243e25284c2921b 0xa3e146828f02d9)) (q (w 0x244631b860b095d 0x1a1c34487ab0e82 0x16442b9876d0ede 0xf0413c46898b5a) (w 0x182c3244913876e 0x1ea43b549158c0a 0x130248cc789122f 0x1414260c4c70c0a))) (q (q (w 0xc040638318898f 0x247629884cc9237 0x1c8448fc7b50e8d 0x163c21184c11243) (w 0x1ed437b4923881a 0xcbc493c69d124b 0x31c494c3010266 0x24b6284890c9257)) (q (w 0x1d74497c7a90f4d 0x1524499c6371263 0x24de0758132926b 0x58a49cc5c10c8d) (w 0x58e0b7817306c6 0xcba49dc91f0d39 0x1bfc49ec6490c1a 0x1d3c343868b0f72)))) (q (q (q (w 0xc04197493f8e96 0x1294259494181ea 0x251608384d09287 0x1e944a3c7b50f65) (w 0x145431d86491293 0x524a5c62d0c32 0x13124a6c0fd0206 0x253e252862101ea)) (q (w 0x18dc4a8c92f0f11 0xc624aac5e112a7 0xd441ba8957817e 0x39426349598c26) (w 0x256e0ec814c898f 0xed61da83bf04f1 0x15ea4aec1d70299 0x1ea4356495f8aca))) (q (q (w 0x25863da873a8d5b 0x259625889638e8e 0x1c5a4b3c4a5097e 0x1e8c39749698f52) (w 0x7c40eb883292d7 0x1d6a4b7c14d12db 0x25ce3d989718f6a 0x1e5430a49758a9a)) (q (w 0x1e7c37747958d22 0x25be4b788b292ef 0x25bc0f881d91055 0xf0c32b496f829a) (w 0x1d324bdc53512f3 0x25fe3bd897d8f1e 0xce24c0c9250dd5 0x183c2b74983879e))))) (q (q (q (q (w 0x261e1e7833c930b 0x1d744c4c7a90e79 0x151c258c4b11317 0x25c43a3498d894a) (w 0x1d8a4c7c4bf12e3 0x264e38d89918eca 0x25a437649958a9a 0x26664c8854a932f)) (q (w 0x266e45e89871131 0x13424cec79f0e7d 0x182c322499f8a4a 0xe6c32449a1897e) (w 0x26963da87149347 0x5344ae81cd1019 0x26a60f18802934f 0x269e0a689a71056))) (q (q (w 0x3e24d5c7b50f49 0x249438a40f98d32 0x26be0e68194935b 0xcb24d8c2e504f1) (w 0x65a151c2a70546 0x1ed43c349b3839a 0x26de48c85e8936b 0x10b436e87570e65)) (q (w 0x8b419f49b984ca 0x116c22f89a09377 0x26861c7833c88b7 0x26f60eb83c307f1) (w 0x1b7e13286830dbd 0x15ba4dfc3c30339 0x14d44a249c18c22 0x27160e688249387)))) (q (q (q (w 0x1bca4e3c7a90dd9 0xc6c4e4c7430eca 0x1e3c3a049cb896a 0x273e25a89cd8ede) (w 0x262c2a749d18ade 0x2756115833893a7 0x1eca4ebc3c704f1 0x27661f389a5934a)) (q (w 0x276e18e8613096d 0x1d0a4eec9d30971 0x7c444249df8eca 0x7c445849e1911a) (w 0xbcc13049e391b6 0x7940e6883293cb 0x7f40ff825c93cf 0x27ae29284ce93d3))) (q (q (w 0x1da44f6c7b50ee9 0x27c6319864893df 0x9924f9c9ef0afd 0x146c22046dd8dba) (w 0x764294856093eb 0x26d64da87b293ef 0x11b42ec49f98c8e 0x27f617983f893f7)) (q (w 0x26fe0ef8529137d 0x20be411882f0029 0x27fe083810b0202 0x2154460894d1061) (w 0xcfc424494d93fe 0x26b41f149ff83fe 0x280e4bb87aa9403 0x2fc1c0863b0632)))))) (q (q (q (q (q (w 0x281e3cf87aa940b 0xc7c504ca030c75 0xcb449287a49417 0x18b41cd861b0c76) (w 0x34c0688014941b 0x25a64b487a6941f 0xddc5064a1187c6 0x2856069814e9427)) (q (w 0x285e366879f0e31 0xc6250cca09062d 0x6cc3f14a1b8c26 0x287e3cf874a943b) (w 0x288e25f8a218f72 0x6cc512c3a107cd 0x28a63cf8724944f 0x28b62128a2b8ebe))) (q (q (w 0x1ee437dc79f0df5 0x28c6324832d145f 0x19e2519c05f0f81 0x436c8a358f3a) (w 0x1b363cf86cc946f 0x28d43984a398f16 0x151251ac42d0002 0x1e9c31d49339266)) (q (w 0x24c431d4a3b8d0a 0xc5a51fc54f147b 0x140c25f4a418602 0x1c8a522c6191487) (w 0x1074523c73d0f52 0x292e180832c9493 0x293e30d8a4d8686 0x1922528c2090add)))) (q (q (q (w 0x1a0c3404a5392e6 0x1a4c3d0872c8d03 0x183c2b54683885a 0x1cf43b584af14ab) (w 0x26442a24a578d0a 0x24b42848a598f7a 0x297648f87a494b7 0x1bfc52fc7650e9d)) (q (w 0x298e104824694c3 0xf744854a658b26 0x1e943dc85490c76 0x1d2c34886870eb6) (w 0x129430c84bf0e8e 0x2ac0ab43dd8c5a 0x299e10486888157 0x12ca527c39b149d))) (q (q (w 0x1cec2574a698196 0x28c2348c7470d22 0x18b430d85090756 0x29ae243854c9463) (w 0x15ba536c9310a9d 0xfda537c2090b2a 0x1e9431d4a718766 0x15244c983e294e7)) (q (w 0x263e4c7854894eb 0x22a253bc621097d 0x129453b4a798b5a 0x29ee508863a94ef) (w 0xc644cbc99707c5 0x29fe243854e94fb 0x17d2540ca3d0a91 0x1522541c5fd0516))))) (q (q (q (q (w 0x29842604a8592e2 0x25063108940950f 0x2a0c2de4a89868e 0x29841984a8b8bea) (w 0x2a3e2da8638951b 0x1b44548c7650e51 0x18e2368c24b084a 0x1a3435345df8bbe)) (q (w 0xfe41c483b48d4f 0x4da549c1d107f6 0x3044044a9581b2 0x2a664ce87aa952f) (w 0x182c2594a9b8972 0x1d0c54fc63b153b 0x1bcc343868b0f56 0x277c25c46ef8dde))) (q (q (w 0xddc54d863a9543 0x31c54d4aa3818e 0x2a9e0e883f6954b 0x2554c0c70971) (w 0xc7a33cc67b0cf2 0x19ee1bb86ef0412 0x2aae343873f0965 0x18ec18c87ab0c26)) (q (w 0x2a843794aad8dde 0x2abe104831a9543 0x18da558c69f0271 0x1a1c3d58ab38b5a) (w 0x2ad625986878e7e 0x186425989631485 0x137c3154a43894a 0xbdc0f383fa956f)))) (q (q (q (w 0xad415783f49573 0x11dc0cf89dc9577 0x2afe25085f4957b 0x16f2560c4770be9) (w 0x112e2fb85fd0896 0x17f22dec5950845 0x5740cc4ac388ee 0x2b1e02d8136958b)) (q (w 0x2b2606c84f909a1 0x1e122dec0610b79 0x2d425c4acb8dbe 0x2b3e24487ca959b) (w 0x1c02369c68d0da5 0x165443547018d1a 0x2b4e335889495a3 0x21fa56ac8850b5a))) (q (q (w 0x2b5e437866b0b5a 0x109256cc38f0c8d 0xc6a56dc4870b2e 0x2b7606383470602) (w 0x29a37ac68d0de9 0x28dc1324adf85e2 0x2b86515854e946f 0x1834571c6ef0631)) (q (w 0xd441bb80c715cb 0x21bc4358aa39546 0x2ba6243841c95cf 0x1b641324aeb8b22) (w 0x2bb6308832c8db3 0x2bbe31b8a990965 0x18da578c6010c0a 0x1cec3d284b30c16))))))) (q (q (q (q (q (q (w 0x2bd6304856a95e7 0x10b257bc0610845 0x25a431f47318e62 0x12bc305863a95f3) (w 0x2bee342873d0f4e 0x1d843c6c78f0f19 0x2bfe2a785e915fb 0x2c062a78a2b0839)) (q (w 0x1342581c5910839 0x1ea434f4b0581b2 0x245c3914b078dda 0x29961688a649613) (w 0x1e4a585c9170d95 0x1a3638e85e90d1a 0x2c361a8834b1105 0x2c3444c83471109))) (q (q (w 0x2c46063831a961f 0x186c07183ab1255 0x2c563c787269627 0x31c54b4b178d46) (w 0x2c6603e8296952f 0x12d258dcb170271 0x1e40b94b1d948e 0x2c7e38c83e682e7)) (q (w 0x2c86030805d0f91 0x1a7a591c60d0c91 0x19cc0004b259312 0x1c5c1f446738cea) (w 0x1b3e3c786ce8ceb 0x2a342624b278d46 0x2ca61de8654951b 0xf72595c6611101)))) (q (q (q (w 0x1bd458843dd8a06 0x12cc5928132965b 0x7d40fc8b10965f 0x2cc60ed83f29623) (w 0x1c64350c79f0d41 0x140c5428a449667 0x2cd62528a44950b 0xcae19986070655)) (q (w 0xcc2199c0e51051 0x184c2624b378602 0x2cce59981369673 0x2cee316839b14f5) (w 0x18e2345c68b0f5d 0xf3c32d4b3d8b5a 0x28065008a4c967f 0x18ea5a0c07d0149))) (q (q (w 0x2d1618c8b438c1a 0x1a1634286ed0f4e 0x292376cb17026d 0x140c4404b1785de) (w 0x1bcc5a24b4790ea 0x264c2a74b498f5e 0x2d363da87209697 0x2d3e43a834f1161)) (q (w 0x1b225a8c0690145 0x2a325a9c6f70f6a 0x274c5344a8d8c42 0x2d40a449d3894a) (w 0x2d5e0e6814896ab 0x2b8e1c080cb15c5 0x15125acc3991499 0x1ea43ae8b5b890e))))) (q (q (q (q (w 0x2d7631b87a78f4e 0x32c33dc34f0cf5 0x2d864cb831696bf 0x2d8e1c081a71501) (w 0x18542e781fb1595 0xdbc18584570552 0x242c2cf82850bba 0x18dc31d85450c8a)) (q (w 0x1e943ad87b90f36 0x1d3c3da879f0eca 0x2cd452187470e96 0xc2e3168619094a) (w 0xc2a3a7c3011425 0xc04518430b8a06 0x16d41bf86389427 0x2d964b885449597))) (q (q (w 0x29fa5b3ca1f097d 0x25ac3aa4b698eba 0x1e45a8496b885a 0xa241b1838a96d7) (w 0x18940a7436382de 0x2dbe15b809296db 0x1eac5b8c5ad0c7d 0x2dce534873f0f3e)) (q (w 0x12ba5bac48713a5 0x1d745bbc7a90e7a 0x2dee16783e896f3 0x13125bec3811019) (w 0x2dfe310833514c2 0x261a5c0c7210839 0x4342684b83820a 0xdec0df8a80970b)))) (q (q (q (w 0x2e263d78ab2970f 0x21d23b1c7630eca 0x26d42f14b8b8412 0x13743154b8d8c8a) (w 0xf9c4d6832a971f 0x2e462918652935b 0x12ba54eca9d0c71 0x2e5631f8b939532)) (q (w 0x1da251cca390495 0x1bde37b8b978f6a 0x2e6628a83a10c91 0x2ab25cdc1050679) (w 0x18442b64b9d8702 0x18ea5d0c31b173f 0x2e964a18ba39532 0x2dfa5d3c3810196))) (q (q (w 0x18e25bfc3ab01ea 0xadc04a4ba9861e 0x2eb6030824a9757 0xd4c4414baf8b2e) (w 0x27e42f14bb1869a 0x2ece266888a93f3 0x16f4327840d09f2 0x185c39187b7176b)) (q (w 0x1c843dc8bb4976f 0x1dd43bc87b50f3e 0x1dac2b782370afa 0x163c1a98bb70f52) (w 0xa5a5dac6170aca 0x4c40398a970712 0x1e3c34a86a3013a 0x1c9439381a90f3e)))))) (q (q (q (q (q (w 0x11dc24e84270f96 0x15bc2d582010bf6 0x27d2039c2ed0ad6 0x17ec26685210b76) (w 0x109c20684771116 0x1dac3d487230b7a 0xbb45da85bf00e6 0x222411986270b36)) (q (w 0x163c33680611126 0xd4c316888f0aca 0x222c28a892280e7 0x225c039862b09ae) (w 0xef4336882704f2 0xe3c1dd83b30772 0x2214447806101b2 0xcfc19d88451126))) (q (q (w 0x8dc2bf407386a6 0x1d943b8877d0ade 0x163c21185650e52 0x15ec304864e813b) (w 0x1314307857a852f 0x248e06089428d2b 0xfdc1fd82eb1225 0xd4c039888293eb)) (q (w 0x17043224073869a 0x54c0aa89b8976b 0x2ee65cb87b2976f 0x2eee32289b50bcd) (w 0x1ee25decb250261 0xcec4414bbf8f3e 0xfe414483f69783 0xacc14482fc9787)))) (q (q (q (w 0x109a5e2c3f907ee 0xeec4414bc7948e 0x2f2e19f88829793 0x3045decbbd0969) (w 0x281c3b64bcd8342 0xe325e7c639140f 0x2f4e1fc8bd183d6 0x99c13882af1576)) (q (w 0x134c0238337045e 0x2214445866d09ae 0x1cc1a981ff0466 0x2f5e28d84cc97ab) (w 0x195a5ecc11309a5 0x243a5edc3bd0a46 0x1d943be4bdd92ca 0x130c54b896497bf))) (q (q (w 0x9e407285150712 0xecc2528827112e 0x187419e83bb077a 0x224c0ff8047111e) (w 0xe2413c496586a6 0x8cc1174be1870e 0x14a432b4be383fe 0x2e8e5d184b297cb)) (q (w 0x2f4a4b2c96517c5 0x99c13882af056a 0x242a4b2c66d12ca 0x243c3a5879f0f72) (w 0x225c07285150c32 0xe3c1dd83bd104e 0x129454b8bbc8e97 0x209c3e580e500b6))))) (q (q (q (q (w 0x67c0f581df03e6 0x19b44b2874b07ee 0x266c415496586a6 0x26ae4d587749337) (w 0x15942d6857d0c72 0x2f8e3168ba2977b 0x266a394cbdf0e51 0x22124cdc0d901ca)) (q (w 0x1cc1a98bd512ca 0x2f560608be280e7 0x220a5efc1eb07f5 0x1ce1a6835300e6) (w 0x2f9e3368bdb1115 0xef45f389650675 0x25961a98bb1112e 0x1c9e393897d0989))) (q (q (w 0x15ea4bec7a90eed 0x12c19f49ab9356 0x13d42ad4bb18092 0x2fae584842297d3) (w 0x2fb62e585cd1371 0x2725f7c60f0afd 0x101c447861700c2 0x1ce1a9807312ca)) (q (w 0x18aa393c7270845 0x2484211496589ae 0x2fc625287269243 0x22125f9c79f0f15) (w 0x8ba039c35300e6 0x142c4dc4bf5856a 0x11142da83a50752 0x178c323864508aa)))) (q (q (q (w 0x1e7c3c387b90bce 0x16043ba87790f6a 0x170430b862d043e 0x2fe601f814c97ef) (w 0x2fd25fdc10d09a5 0x134c19f833d1762 0x79406b4bf5821a 0xc01f814d0296)) (q (w 0xcf415a822f0016 0x17045de4bfd867e 0x258c2624bbd8c5a 0x18742068bff9286) (w 0x300e0658c01894a 0x53c027840d17e1 0x300c40681e5141e 0x18745fe80d90212))) (q (q (w 0xd1444c8bf51162 0x21344578233110a 0x1cc3f784dd116a 0x14544864a0f8b06) (w 0x193c306833497e3 0x1e7c3c787b90dfa 0x178a602c7790ef6 0x16b42b689199232)) (q (w 0x163444282090aca 0x22f433488bb0b82 0x283c26e862b0cbe 0x283e03987ef116a) (w 0x1ddc211823b0afd 0x29bc3b587a90e46 0x18743f58c078aca 0x135c3fa858f081a)))))))) (q (q (q (q (q (q (q (w 0x3026336862b09ba 0x160c603c61d180d 0x15ba605c40d0fd6 0xe044ed4c0d8b06) (w 0xee45f049db8196 0x29c2607c3f907f6 0xbb4171827917c2 0x1f840f58a71981e)) (q (w 0x1ff43f3866d13b6 0x16b42e085e29823 0x1d043788c110ffe 0x1dbc3d4878f0f12) (w 0x2f6c4008c0d0ed6 0x8243f68c0b0fea 0x19b43f58565068a 0x15f25edcc090b06))) (q (q (w 0x5542734c05980a 0x303654c863c9817 0x1e7c3b64c11896e 0x18f4503856c8edb) (w 0x1dc2609c5b9040a 0x27342b54c158eca 0x2efe5df8778982f 0x2eea3d9c9610f65)) (q (w 0xbb41da49618c5a 0x1dea5ddc3f707f6 0x25f439e477b8f1e 0x3066248856092fb) (w 0x27260dc5250ac1 0x1ed43b4856f0482 0x15942bf8c1d8eea 0x222c29284cc983f)))) (q (q (q (w 0x2f02610c407081a 0x2f2610b821f1792 0x185c4418be7112d 0x307a5f3c61f0c3a) (w 0x30725e4cc211792 0x8ec04e4c1d8aca 0x8ee2b28c1d0afe 0x1aca609c3831825)) (q (w 0x302c0c187530f52 0x304c5f684a702aa 0x9e43e583590346 0x202417182ed05ee) (w 0x16fc277844d0bf6 0x110c24b8c050ac6 0x225c220862d0756 0x146c29080d9043e))) (q (q (w 0x134c44184f90a46 0x10344458bf5099a 0x2f24413823b080e 0x221c448856517ce) (w 0x211444488931086 0x137433681f10466 0x2f262068c068477 0x202c4028bf51025)) (q (w 0x301e08689fe980b 0x14842b04bf597ea 0x229c2208c0b8922 0x227a60ecbf5113a) (w 0x307e42a88e114e2 0x308624b84ef0ac5 0x308e28d84ed0ab9 0x301460f8c21183a))))) (q (q (q (q (w 0x1d0437889db1792 0x824537876f0f1e 0x30161a281f10466 0xef432a85ed07f1) (w 0x166c2c18c04983b 0x160c11d85650466 0x8cc26e866d0b36 0x17ec23885d88477)) (q (w 0x8ec6044c058ac2 0x2f6e0398a0f17b6 0x7fc1578109045d 0x225a604c33b067a) (w 0x28da60fc8ab068a 0x54c0a880870112 0x21e0d18183030e 0x18ac11985db0b35))) (q (q (w 0x243a0a8c66d09ba 0x186428a8c258d22 0x23dc41a80d9094a 0x30741dd8bfd11ba) (w 0x223c1a288a317ea 0x23d40f8885d0466 0x19b426e862b02a2 0x223c1a288a282a3)) (q (w 0x8cc0a883f91812 0x1fe40a8c1f10cda 0x283e0398a0f17b6 0x17a25edc741095d) (w 0x183c257495392a6 0x9e41758c0e9813 0x1d0437889da984f 0x30ae4e484b69853)))) (q (q (q (w 0x30b610b80d9067d 0x522617c78f0edd 0x1c92618c14d0042 0x9042134bf397e6) (w 0x1e7c3b587250ae6 0x17a43c4878b0f52 0x1dae15783f88e4b 0xfdc1fd82eb0769)) (q (w 0x1dbc3c78bda8f17 0x1844379831c97b7 0x1dbc3a18a6f0eca 0x30a4065878f095e) (w 0xecc13c476f8412 0x30d60ae83669867 0xcea61bca21121d 0x129446e4c39877a))) (q (q (w 0x30f620688e29877 0x15bc3a3cb970e8d 0x2e5e2b2840d098a 0x3d428a8c3717e1) (w 0x122c2134bf18c42 0x30fe1598654986f 0x2620c91307f2 0x1d45db46818d02)) (q (w 0x1d60d1816702d2 0xb8c1fc82bd0bf5 0x2edc1c180749887 0x61c0c1808b0112) (w 0x1d60d186af0d6a 0xfda044c05f084d 0xcea045c369071e 0x16020c1c3b90ed6)))))) (q (q (q (q (q (w 0x23c0ce46b5881a 0x2ede30c8b988ed7 0x195419d85d5045d 0x12fc0be8166988b) (w 0x1ea43cf87490d5e 0x252a357c73d0e7e 0xf344eb473f8742 0x275e2df8654879b)) (q (w 0x1092623c2b90675 0x122c2e085e717e6 0x312e2b2857c9893 0x31360028003023d) (w 0xce2627cb1d0845 0x1f72628c217071e 0x1cfa629c2d1059e 0x1c7c38e4c5586f6))) (q (q (w 0x315e3df83e50e3b 0xf2c19c82b70339 0x316e157833898b3 0x15fa62ec48b0bd1) (w 0x130a62fc40d0aca 0x18b428a8b991442 0x187462f4c618c32 0x318e316863a98bf)) (q (w 0x15ba5eac4a517a9 0x4c430786a5182a 0xfe25e6c1a1179a 0x108a60ac1df076a) (w 0x1dd662f8775169a 0x1f023bcc79f0ef1 0xc846034b4d8916 0x99c138838c980f)))) (q (q (q (w 0xee462d83f8871b 0x2f762528bdc98b7 0x2d9e3dc851516cd 0x319630e840d0139) (w 0x319e3e5805f111e 0xd3c4068c031169 0x7bc0f280d918ce 0x13741198bfd03e2)) (q (w 0x18b462b8b989807 0x2e5a62bc6190742 0x223c30e8c650482 0x166a632c4a50b06) (w 0x31a63158c678466 0x137431580d918c9 0x1d0c345863e98cb 0x8cc6328bfc8d17))) (q (q (w 0x2f2445a474389ba 0x1dba5e4c34f0b06 0x2f243a1476f8702 0x5423a1c4dd0c56) (w 0x13740a8c62b0476 0x1c7c35c47438e86 0x2f2608281488d73 0x2f8c39f80b5104e)) (q (w 0x209a632c4a506f6 0x31ae06c810518c2 0x122c2cb85ad0e49 0x53406889050f96) (w 0x31944048c6b0292 0x222444b889505a2 0x19b460184dd110a 0x12943a186690cbe))))) (q (q (q (q (w 0x22ec11e86888e4b 0x19b4392834f141e 0x2fd2392c7430cd2 0x241626e87438642) (w 0x2fd639282331116 0x8cc5fa8905169d 0x19b40a847258e4a 0x1c9626e872502a3)) (q (w 0x19b4315823b111d 0x220c1a484dd110a 0x8ec45149058e4a 0xd1444c866d0c56) (w 0x191a11dc4dd069e 0x8ec4824bf58c5a 0x1cf4491423b8e4a 0x394098869f0f52))) (q (q (w 0x7ac4138809152e 0x1cc121819f03be 0xfe2392c355110a 0xb041a688830e96) (w 0xd54442866d00e6 0x1fac392823b0fd6 0x101c26947258476 0x2f9c06c809d0e7b)) (q (w 0x202454b888f179a 0x90c0ef81eb104e 0x22140398245047a 0x8ba04ec4d706aa) (w 0x3645e584d30096 0x202454b8827179a 0xfe460781830776 0x1c9444584d7013a)))) (q (q (q (w 0x90c11e82450cda 0x1cc44288830582 0x1fac4498355069a 0x29ba025c23b0466) (w 0x1ce2b28c29185e 0x7ac04ec7e10ff2 0x90c607809c8487 0x1fb433682c1047a)) (q (w 0xd143f78a0f0ffa 0x8ec025834f06a6 0x1f9c26e81508097 0x21141a78353109a) (w 0x18b45cc404b8096 0x5461c78656813b 0x276211dc60d065e 0x195a121c09d0742))) (q (q (w 0x228a122c2790792 0x195a392c83501ea 0x10c5d5474b8782 0x27660218b6e920b) (w 0x175a2ecc5a90bb1 0x101420b45d78b52 0x10662028418882f 0x8ba118c1ff0461)) (q (w 0x7f410a422f83fe 0x27ee2d489fa842b 0x8a2113c1f7044d 0x7d4108422983ee) (w 0x17462d085d08423 0x246a2e7c5a10b9d 0x7845b5491b868e 0x2dae2c38c5e941f))))))) (q (q (q (q (q (q (w 0x24e2481c61d1205 0x18742094b6f8c2e 0x268e30d89a28827 0x272532c34f14c9) (w 0x186c49f409d8c32 0x2c4e1a38b12927f 0x2e724cdc0eb1335 0x76c3c54b998196)) (q (w 0x2e762c28bbc8f17 0x116a495c3471255 0x185c14b445b8a22 0x90e30c8242852f) (w 0x8ea5d5c5a117d9 0x79c613423b8c02 0x2f362c58c48977b 0x2fda5cbc61d172d))) (q (q (w 0x19fc0004be78b1a 0x19de33b80008cff 0xe2000c67d0001 0x1b5413240398d1e) (w 0x1a3e36b82648cfb 0xab2132c6db04c9 0x1cb421642ad8dc2 0x1b5e397842c8dab)) (q (w 0x10b236dc7330859 0x1cdc230442d8e6a 0x139e3a984e688c3 0x1852370c7970c29) (w 0x1e6c30a472d8f32 0xe63da80388c2b 0x139a230c7b508c1 0x1ea437044e78f52)))) (q (q (q (w 0xab63c782ac8dc3 0x1a92396c79f0e59 0x1d9435b46a58eca 0x1ac638f86b08d6f) (w 0x1b5233ec7a10cf9 0x1e8c33b46d58f42 0x1a3e3d1868e8cef 0x1afa36bc7a30dad)) (q (w 0x1e7436146bf8f3a 0x1c163ce87048d87 0x992000c7830001 0x1d5c35542658f06) (w 0x1c7e3ab87388d57 0x1b6a33fc7570cfd 0x1c4c36346db8eae 0x1c2638987088d8f))) (q (q (w 0x52389c8d10029 0x233c00a4437886e 0xff61fe80148e5f 0x52202c4050029) (w 0x10f400a44318862 0x1cce4398014887b 0x5239ac8af0029 0x235400a473791b2)) (q (w 0x1d4e46080148e73 0x523abc89d0029 0x1fcc00a47659192 0x1e3e46280148f07) (w 0x523cbc8890029 0x204400a47998fa6 0x4e0098440802b 0x1102004c0090881))))) (q (q (q (q (w 0x2184389400f801e 0x1c4e42f872e8883 0x1cca1fec85107f9 0x213439a472f9082) (w 0x1cd643487368e67 0x1d4a39bc8650e71 0x21243ab473990aa 0x1d5e42e87648ea7)) (q (w 0x1e3a3b2c7e70f05 0x21143cb478390b2 0x1e5e3e387988f1f 0x2e7200ac8050029) (w 0x186422d47998c2e 0x1e6e3328c1c88b7 0x2e823cec587172d 0x3fc399479f8412))) (q (q (w 0x270418b47a18212 0xc0c51b47a38412 0xc6410387a9860a 0x245c3d147b5863e) (w 0x245c2b647a3938e 0x1db45cf83168f8f 0x18e43d887ab0dea 0x1f4e10485930b5a)) (q (w 0x1fce1cc80f5065d 0x3002408c701065d 0x32c1c08a690d5e 0xcf2357c40d094a) (w 0x42419e4861879a 0x16b462e4873988a 0x1034447488985aa 0x22542e0888e913b)))) (q (q (q (w 0xddc1bd8808915f 0x1abe30e86ae9183 0x231608480ff0e5d 0x1e3a464c93f121d) (w 0x15b2467c10901fe 0xc5c30486f1185e 0x16b410485930fa6 0x23561e083f891a3)) (q (w 0xfdc17082eb1865 0x183446848d987f6 0x24bc31f47d38fa6 0x24fe57c83e891a3) (w 0x270625484a71469 0x109a51ac0c10971 0x3044ee4af9890e 0x2e7659284b8972f))) (q (q (w 0x2e860608b9f8272 0x2ab2570cae1084d 0x88451b4aad95ca 0xb8413c4ae58436) (w 0x37433c42eb85d6 0x2fde1c783f297db 0x10b24f8c4fd13e1 0x312a23ec47d090a)) (q (w 0x13fc2a44c03843e 0x309e27c8652983b 0xb441f44c338b7e 0x7dc0fa82469893) (w 0x317e353879298bb 0x1522632c47d0a9d 0x13f44f88c6b92e6 0x31b6184832e93e3)))))) (q (q (q (q (q (w 0xeec19e4c6f81ba 0x31ce27e854898e3 0x31d645583c31051 0x31d41dd83bd1079) (w 0x2e406d813298eb 0x251c48a84b298ef 0x24563ae875b1312 0x31cc6324c798a92)) (q (w 0x31ce10f857e98cb 0x1cca5f9cbf3084d 0x31ee004800f0026 0x109a63ec079014d) (w 0x17042bd4c7f80c2 0x153a641c5651903 0x38409b4c85890a 0x39c5f64c8780a2))) (q (q (w 0x3226030813697db 0xcba645c1191055 0x251c49e4c8d81c6 0x24f63b3875b0e02) (w 0x323e20185ad0ad5 0x1c42385c70b0709 0x9961ad83b104ca 0xdc41d8c6310c75)) (q (w 0x1c4620084ae86e3 0xb6c371c67d0dc5 0x3246308857e85b7 0x324e14d82990655) (w 0x92264ac29b0659 0x18fa64bc1f703ea 0x16dc52b4c9984fe 0xec61b683b09937)))) (q (q (q (w 0x312a64ec0350afd 0x4e264fc29f0532 0x1a72650c057018a 0x11742bd40398072) (w 0x32760198c9c9947 0xcb2373c6790dcd 0x15942b54ca5871e 0x5660ac8184994f)) (q (w 0x19120c2c3bd07e9 0xf8a654c5a50b42 0x2bd431c4cab872a 0xdb41c983e295eb) (w 0x56614e8158995b 0x326214ec489084d 0x15c12642818502 0x2c9c12640578416))) (q (q (w 0x4641a04c998272 0x31ee45c8c7a995f 0x1f32222c44514ad 0x2402658c8a905ee) (w 0xf9a659c7df05ee 0x16fc56c4cb5873a 0x32de332897895b3 0x1b72655c36d1955)) (q (w 0x1ce265cc2c30592 0x23840098009001e 0x32f651584269977 0x192432586170b9d) (w 0xf9c50b824a997f 0x28b6516854e9983 0x1e041ca8635197d 0x12ba31ac6d71372))))) (q (q (q (q (w 0x18043254cbf894e 0x1a9c650464b8c9a 0x330e5df864a8c9b 0x251c197860d1345) (w 0x38c3764cc5924a 0x187c60146ed884e 0x199448986569807 0x1a8c58a8426998f)) (q (w 0xbb448986549993 0x2c2c1244ccb8cca 0x33362b2821f0ade 0x15aa667c21f0491) (w 0x334e31b8cd1940e 0xfd266ac407099d 0x24b266bc369071e 0x28446314cd9945e))) (q (q (w 0x336e635890a9423 0x321c63b8ca10cf1 0x33763168a80990f 0x1c043bf4cdf8a12) (w 0x338e1e8865699c3 0x1b6a53dc37b14f5 0xcaa672c50709fa 0x1cc2493c137124e)) (q (w 0xf7a673c50709fa 0x2c2c2b74a17942e 0x7d40fd8c9719d3 0x33ae30d8646992f) (w 0x151a676c7950e75 0x264c2a44cef9456 0x235c29a882c9327 0x33ce08c898699e3)))) (q (q (q (w 0x2c9e1258b27026d 0x85c3508a95067d 0x2a561f38cc10e32 0x9e267ac5ad0bd1) (w 0x23fa67bc2ed05c6 0x153267cc5a90ca6 0x151267dc139120e 0x16b452b4cbd997a)) (q (w 0x33fe48b856a99fb 0x23ec009800f0e6d 0x1c54492832e9a03 0x331630d8cc49a07) (w 0x34162f48afd0a95 0x18da49ec61b1279 0xe6c6624d078c5e 0x2c7e3508b1e998b))) (q (q (w 0x3302684c98b0971 0xda431f4cc1843e 0x12c625885489a17 0x175a686c9470c8d) (w 0x26442a44d0f857a 0x26b61cc89ac9a23 0x15b462582350bc5 0x25cc3224d138f1a)) (q (w 0x18b43224d158a92 0x34662e98a8a9a2f 0x346e2ea83d10ca9 0x20c268ec7790e31) (w 0x17414e4d1f81c6 0x107422c854c853b 0x327c1f34d2188f2 0x328e2058ca2993f))))))))) (q (q (q (q (q (q (q (q (w 0xcba691c5b70ad5 0x1332692c0e30732 0x16dc4884d27880e 0xb62694c92f1312) (w 0x88c19646e38dc6 0xcc2695c61f072e 0x19fc5f68d2d844a 0x15ea697c6dd0db2)) (q (w 0x1742229c45708a6 0xffc20e44578f02 0x34ce34f81329a63 0x12e269ac52b0999) (w 0x187c6974d37818a 0x34e61bb86389a5f 0x309269dc46d0831 0x10cc2794c25894a))) (q (q (w 0x36419c44f389ee 0x1704316895489ef 0x65c15d80929a7b 0x34fe21c851f0332) (w 0xf2c437834310d9 0x18b45c64d41877e 0x2cf25c6c6170b82 0x18b44fc4d43925e)) (q (w 0x313406b49f98b5a 0x27e2626c14f029a 0x40c3974d458b82 0x2c0384d4781fa) (w 0x30c40a4814d01ae 0x35263de864a80e3 0x21d26a5c6af10f1 0xd0c4368d4b0e86)))) (q (q (q (w 0x20940cf84dd10d6 0x21bc0f2880703b2 0x350c38b4d4b83e2 0x18b41d082d507ca) (w 0x197c334888110fe 0xfc15a822e9a87 0x3536462833d067e 0x1db452aca55096d)) (q (w 0x353e31f87ab133a 0x137442088c517f9 0x122c5f9888897fb 0x1874206872697e7) (w 0x18ac2c184a510f2 0x1a43e481af1a86 0x2bd2393c4dd009e 0x300443c4af58b5a))) (q (q (w 0x2094393814f016a 0x364086810510ea 0xddc4368bfd1862 0x352c26e886b0686) (w 0x15cc3048ba88e4f 0x277c61787af0ad6 0x2ea625284b50e82 0x2ff6304860f1821)) (q (w 0x30bc4ef87ad1539 0x353a54ec56b0ee2 0x1cbc06988070702 0x21ac5d488750216) (w 0x53c0a680b5015e 0x21fc2d68d4b09ba 0x30464ef84b69753 0x18f42b5860b139d))))) (q (q (q (q (w 0x19b431549cf97fa 0x35462c18d4389ba 0x2ea6393886f1752 0x354e3938d5110dd) (w 0x21bc66585ed1a85 0x355643e88410e4e 0x13346abcd3b0ca5 0x35c62680030a46)) (q (w 0x13740a7814d015e 0xfec1de83c117c2 0x21f46aa89bd07f2 0x2ea43378d4b1082) (w 0x21d2626c72710de 0xf5c0838d599802 0x21d21ebc0d906c2 0x34c397810b17e2))) (q (q (w 0xf5c6a0838d104a 0xfe4626888110da 0x21bc5d4866f07f6 0x53405780b50e4e) (w 0xf5e4358d4b029e 0x21e41eb810d1ab1 0x53c0a680b501b2 0x28da1ebcd4b09ba)) (q (w 0x12a41068223044a 0x1bec39689db066a 0x1d44bbc99d12ee 0xeac18088070886) (w 0x21ac00b80d30012 0x1484436872f104a 0x21d4086810b020e 0x159427c84e91802)))) (q (q (q (w 0x21e42b085630c2e 0x21c441f8d430be6 0x1f24316866f10f6 0x21f467b835905ee) (w 0x2bc05a886f1082 0x22045d4872701b2 0x5340a783d7189a 0x18f21ebc4dd1a96)) (q (w 0x1e543d7831d0ace 0x1d1439d89df0dea 0x21b418085f3896a 0x18b41fb83691736) (w 0x276e33684a50c32 0x186431683690be5 0x10345e645f3894a 0xb0443f87c910f2))) (q (q (w 0x17cc1fd8bbb0f16 0x276c1dd886d0602 0x19b4027884110fa 0x352c0a480b510d6) (w 0x13741eb872710de 0x1d242b286e08be7 0xc0443c840d098a 0x129430c862d10d6)) (q (w 0x17cc082886d01b2 0x2f420786768be7 0x262458a84b50846 0x36448787490e9a) (w 0x353425280171862 0x21b41ab870310d6 0x352c0908871107e 0x137428a8619009e)))))) (q (q (q (q (q (w 0x1c9c1eb85f3104a 0x17ce2f9882517e2 0x1484381c0410831 0x25da4edc4d109a6) (w 0x32c67b807506b2 0x11344038c43180a 0x110c24b856309de 0x21ec438883f10fa)) (q (w 0xc0431686411082 0x25de1d588790aca 0x2ea620c8bd70011 0x41c5d489771049) (w 0x5c03487c91816 0x36401e81010e5e 0x136443e859b13b6 0x1364083899e92ef))) (q (q (w 0x1d0c4bb886c9753 0x350c26c83d71a96 0x1c9c437866d10d6 0x10624bbc5f310ea) (w 0x13440248c0588c6 0x313626c84cd0ac2 0x25dc6a0c61710f1 0x352c3368c4d09f2)) (q (w 0x17cc43a872710de 0x17ce393886f1aa2 0x10344128921129d 0x1e6c43c89bd10da) (w 0x352c6a1859b1aaa 0x21bc33383d7009e 0x17cc4408d530e4e 0x21d42918c4c87af)))) (q (q (q (w 0x17cc440866707ae 0xf5e393886f1a96 0x17ce10086f50639 0x183c393c3270afd) (w 0x247c4f684bf0982 0xcfc01f814a8f37 0x2bd61bb8af492ef 0xddc2d68cd10c7d)) (q (w 0x15244b884c2989b 0x14145c288749a97 0x18b45b14d4d89f2 0x28ec3db4d518a12) (w 0xe044858d538c5a 0xe043058a809aab 0x15243ae898914d2 0x356e5c188249ab3))) (q (q (w 0x21d45a38d5d8a0a 0x34c034814e9abf 0x6c440387c91ac3 0x23140828825034e) (w 0x359619e8d63833e 0xcec08482b9045d 0x359e3308b29067a 0x21d425286191a95)) (q (w 0xcf46a680d9021a 0x22046b28b9b104a 0x35961eb88771ace 0x18b4540831118f1) (w 0x2ef40d887c89ad3 0x21f46a888071ad2 0xecc1dc838f1082 0x21dc1dd88250a12))))) (q (q (q (q (w 0x35941de888107ae 0x35ae068872e977b 0x52461887c900c6 0x201c6b181b1029a) (w 0x14241c78d511ad2 0xf5c43b83bb104a 0x2ef41f783bd1102 0xddc54f43ef9aca)) (q (w 0x15243ae892f1312 0xc4457d4bbd8366 0x6cc2a4875d177a 0xfbc43783d710ee) (w 0x2ef61eb88771a9a 0x22026a6c105067d 0x261c0df838f18f2 0x1cbc06888071736))) (q (q (w 0x5340a4803f016a 0x357e0828d5f1862 0x274a6b1c65d0c55 0x75440387c90912) (w 0x35346af819f039a 0x2ef4412874310ea 0xf5c43b83ef10de 0x274e330897887df)) (q (w 0x201a5dec4f9168e 0xda45f0887f16e6 0x19541fb82b30bda 0x19841e1862b07f2) (w 0x3536252884110fa 0x251c26183250c91 0x12ca192c621123e 0x1e9439d863b0622)))) (q (q (q (w 0x2204252862d064a 0x75c5de8d4d064b 0xf5c43b834310de 0x2ef61f7886d10ea) (w 0x209407a85051849 0x21dc43a8621177a 0x2ef61f7886d07ae 0x1d2c329846d0bad)) (q (w 0x12342f44d4d899a 0x27d41fd87c90582 0x2f826afc84110fa 0x2662620c3891882) (w 0x13e46af8791091a 0x160c2ed85ad1a9a 0x21f442089f50f92 0x1f240d88cf710fe))) (q (q (w 0xfdc4fa83fb076e 0x21f44e188251882 0x35aa4ccc1e31082 0x30c40a484d30082) (w 0x31060f1810712ba 0xbdc3e484890a89 0x16b41b4887f07f6 0x24bc4c886370c76)) (q (w 0x142449687b70f7a 0x22043168c41104a 0x266631581e31332 0x5fc4dc82230669) (w 0xc046ac8d2102fa 0x1d0458a87010c3e 0x5540a989890eba 0x12e43a286b102ce))))))) (q (q (q (q (q (q (w 0x8341c080cb034e 0x1bd4617831d1a46 0x159425c87450e82 0x21ec438883f10f2) (w 0xe0406585830602 0x65404f83f882fb 0x52406b80b100e2 0xe3c0eb895d1862)) (q (w 0x220427c861b1aaa 0x209408389c309a2 0x18ac4cc880702fa 0x134c2038aea80e3) (w 0x28a44968825020e 0x18ec3d287ab128e 0x18b4335887f0702 0x5f603886611102))) (q (q (w 0x1edc4978ad70c6d 0x201c6208825125a 0x1984440862d02fa 0xd0c4378bbd00e2) (w 0xf5c43b83ef10da 0x1344235841880e3 0x40c0a6417d89a6 0xfbe03181d502ff)) (q (w 0x26662e1840b0af5 0x153a575c5c10c95 0x345257ec5e715fa 0x16cc36c8ce50b92) (w 0xdc431d86370706 0x18b4632875d125e 0x52401e814e86e3 0x240c619857a8707)))) (q (q (q (w 0x41c0a445c9881a 0x1c6038886a977b 0x195a536ca6d0c7d 0x1514619c66109f2) (w 0x2624316875d1102 0x21ac2528a69174e 0xdc2620c4db10ea 0x209444081a70c32)) (q (w 0x1c1462083bb077a 0xd5c43a87070e12 0x21ec438883f09b6 0xc841ec80710242) (w 0xd5e1eb8877090e 0x12941b8cb790a89 0x260c1578be08e0b 0x209460783f7020a))) (q (q (w 0x2d1c2828661077a 0x78c26d88750e0a 0x21f42438357100e 0x1c41eb88771082) (w 0x209417689bc86af 0x13e45a38505198e 0x1c1e43a884110fa 0x19ac42083bd10e5)) (q (w 0x201c1c78d548e13 0xbdc60783f910d6 0x1c1424487c903da 0x1864335884110fa) (w 0x21d438387091102 0xfca383c4db0cd6 0x2fbc48147098712 0xd5c383887e90e7))))) (q (q (q (q (w 0xd5e1eb887700e2 0x2092383c6610cad 0x21d45f7c50513a6 0x136c27c83d710ee) (w 0x136c5a34c4180e2 0x1c41eb88771882 0x209407a8c249883 0x1f2443f82f7137a)) (q (w 0x19843108489090e 0x136c43a83250e0a 0x1c41eb887710d6 0xc96620835710da) (w 0x1cba1abc0f5121d 0x3522382c0d101a6 0x310648185c114be 0x31960d985050a99))) (q (q (w 0xf72348c6911205 0x6cc6ad4cc7881a 0x21e420683dd1102 0x35246ae898e9a93) (w 0x2204435834310da 0x21e430e840d07ba 0x1c426d8875094a 0xf5c43b832510de)) (q (w 0x34c034814480e3 0xf5e30c890a864b 0x21aa623c2bd188d 0x1c43f48d4986a2) (w 0x356623885d69a9b 0x356e2d584770bf5 0x311c6aec047045d 0x132419e4d5f867a)))) (q (q (q (w 0x30e26b2c3bd0cae 0x21b41de8b291abe 0x1c43f4886b068e 0x357e6a6886f0cc2) (w 0x35a61c382eb1525 0x12e2529ca530a91 0x34242a44d6b9312 0x22043168a810622)) (q (w 0x11826b6c86b1abe 0x247c2e3840908b6 0x25fc2bd445b928e 0x171e30b8bb488c3) (w 0x2ed60f382eb07f5 0x35be10886bf0e61 0x17042e389b50bc1 0x21fc56b8b5c936b))) (q (q (w 0x3534437862d0cd6 0x2f7256bcd5f1102 0x35a43c54b5d8c32 0x6e44038ad70f17) (w 0x6b441281c30f92 0x210403887e91ada 0x2b5e6a6886f10fa 0xfdc32c82b317c1)) (q (w 0x353654981d10786 0x195a6a4cd4910dd 0x161c4e843cd879a 0x35243f44d5f8aca) (w 0xbac1f94d6980e2 0x4b44ee4d6d83b6 0x14244124d7195c2 0x35ce1de83bb1102)))))) (q (q (q (q (q (w 0x142441281190679 0x35cc3838881168e 0x1fa4435834710da 0x35a456b84f900e2) (w 0x247c4f6869495af 0x35a639084248d2b 0x242c2138a290f71 0x21fc02e848b0b22)) (q (w 0xe245da8a710f92 0x19b46aa880703d6 0x22041c78ad710ee 0x21f41d98279077a) (w 0x21ac1a3886d0772 0x35ce42080710fd2 0x21aa6bacbbf0c8d 0x2a9603887e9154a))) (q (q (w 0x18b459e830f0d11 0x21b41de8881154a 0x1c43f4886b068e 0x12440f58be8954b) (w 0x106421784391816 0x133408d8aa510fe 0x145443a84d709a2 0x21dc3368d7309f2)) (q (w 0x20941de888115ae 0x21ac1a3886d0776 0x12d2552c0710fd2 0x35ce2d68be9982e) (w 0xef44408d411549 0x1c43f4834710da 0x2f440c14aa590d6 0x8bc13382711576)))) (q (q (q (w 0x19b419e833b008e 0xd1c4368ad710ee 0x2a9403887e910d6 0x108c09484c484e3) (w 0x1cec3a0891f162a 0x273a094c4a5096a 0x3522552c4b31532 0x1c603887e904e2)) (q (w 0x9c62b285850ad9 0x16cc53f89310c7d 0xde414083e89263 0x138e27184b28503) (w 0x2aee0fb81f90659 0x1f4a56bc0eb0989 0x19b42ae47d386ee 0x2e860dc8ba097a3))) (q (q (w 0x6e45cecb9d0265 0x7c45e84d418182 0x28560368a1497a3 0x12d26a4c1b90a9d) (w 0x26244438d77818e 0x1c426bccad70e92 0x191a6bdc7491312 0x1edc3d283e10bbe)) (q (w 0xddc37087950e2e 0x100c20083010686 0x2f422efc39b0c5a 0x175432c4bd189ba) (w 0x14140d38d4a9afb 0x38c4164d7f81ea 0x235c32b823b0786 0x12742af423b8c5a))))) (q (q (q (q (w 0x1a4e34980769b03 0xc041bb879514e5 0x58a539c4030802 0x32c18c40838106) (w 0x36160eb81489b07 0x31ce20183ff18e5 0x1d426c3c5290cb1 0x100c52848119022)) (q (w 0x362e24985609b13 0x134a6c6c6f50ee5 0x5226c7c4d108d6 0xc626c8c4dd03e2) (w 0x15aa6c9c7950dd6 0xd1c1974d959772 0x366618080e31b2f 0x366e0ea806f0289))) (q (q (w 0x32c6cecc2b0631 0x187c2c78c729b3f 0x340e68183e298e7 0x15226d0c1e30291) (w 0x6b42a44da38366 0x369e16783e69b4b 0x268a6d4c37715f5 0x186c5394dab8c5a)) (q (w 0x2c542114a738c5a 0x36be32f862a9b5b 0x16f26d8c3771679 0x1b826d9c77d1522) (w 0xeac6cc4db58602 0x100418086149b6f 0x36e6316861b0806 0x36ee266804909a1)))) (q (q (q (w 0x323c3b889df0e21 0x2ba61ff8ae89b7b 0x36fe1cc81b307cd 0x235c1bb86611159) (w 0x370e0f2855c9b83 0x221c1bb868b0e21 0x35ec53b4dc58b5a 0x10046bb4d7b87fe)) (q (w 0x10045ed8a6e9aef 0x35dc4434dc78806 0x194c68786569aef 0x234c17a85fc9a1f) (w 0x122424385bf0fa2 0xffc20e857b08ee 0x36aa6e4c5870806 0x235c4568dcb8a06))) (q (q (w 0x2914510865d0cd6 0x10041ff865d11ae 0x373e31685c69b9b 0x374618083430631) (w 0x374e12c82b507f1 0x234c456861b0bbd 0x197c334866d11ae 0x2a3e1bc8a8e8bbf)) (q (w 0x36f26eacc73118d 0xe6c1974dbd8b06 0x36f66de862a9baf 0x1ddc48b8a6f110d) (w 0x16644388c731bb3 0x36f446988c70c56 0x221a639c89b0806 0x177e44d8c730bbe)))))))) (q (q (q (q (q (q (q (w 0x18aa639c59911a5 0x376e3348dbd8b32 0x22fc3f886211af1 0xffc2ef84d709ba) (w 0x230a2efc89b0802 0x2c542c185df15d2 0x35e616885e695d3 0x8ec27c8da519e1)) (q (w 0x249431688ad0eba 0x2bcc5778aa31312 0x10041a380c70972 0x8ee2ef88c31136) (w 0x1fc426d8ae90c55 0x8ee44385ad0476 0x8ee11d87410e21 0x141446b89791059))) (q (q (w 0x35ec45684f90a06 0x226c11d88bf1b8a 0x179211dc5df1186 0xddc18b49798f1a) (w 0x36e46e0863e95d3 0x221c4ef85ad0f5e 0x8ee11d889b0e22 0x162c69887290af5)) (q (w 0x33c620183ff0b82 0x235a698c0d9065d 0x19ac32e88ad14e6 0x226c6ec8dd494e7) (w 0x234c2cc88710806 0x29cc4434d7b8476 0x18ac11d88d31136 0x371c4434a739af6)))) (q (q (q (w 0x2c546e488c69af7 0x1c4439d874113da 0x18846bd88710b32 0x234c26d88bf1b9a) (w 0x29cc2ef88c30476 0x19ac1fd4a739136 0x4e40cf81c5115a 0xd1c48d80c706d2)) (q (w 0x1d1437a86a71136 0x107c24487d105ea 0x1fc46bb8741162a 0x177c46183ff14e6) (w 0x35ec438823b11a6 0x80413045df910e 0xbd44438add1b73 0x177c027805d0fa2))) (q (q (w 0x16646bb87450dea 0x29cc3f88d7b10e2 0x8ee44d823b11a6 0x1b8a2efccff0e91) (w 0x1522371c8cb109e 0x106426647d18a0a 0x226e0848976909f 0x36410b89831059)) (q (w 0x1c42416c8d70a0a 0x20b42bf47118e76 0x27b452284bf098a 0x10041ff8711123e) (w 0x161c30e823b0806 0x2ec420c4711918e 0x43426884d308d6 0x8ec465c4db105b))))) (q (q (q (q (w 0x12da388c711117e 0x31cc43844b78802 0x25de2c18d89191e 0x32c0a481e5101d) (w 0x12de26e84b7016a 0x7940a7804f0845 0x10045344a4587fe 0x203c0698a4494e7)) (q (w 0x42407f83fd14e6 0x1dc454889df096e 0x230c26e858312ee 0x12de443823b0e22) (w 0x1eac3b68591191d 0x235c1bb862d167a 0x19a432f88ad11a6 0x221c25b862b1a86))) (q (q (w 0x12de38888c309ba 0x3202388c04117f5 0x24da407c40307fe 0x124468c4977818e) (w 0x26c2522c663085e 0x8e421149b185ba 0x26e211ccb6b081a 0x24d2539c3a50752)) (q (w 0xa941134c738c5a 0x3452640c57b0afe 0x162c4cc4c8f8c5a 0x28760e28a1c9333) (w 0x346605e80cd0d01 0x2400780130ec9 0xd940b04d778ffa 0xd961b0827882c3)))) (q (q (q (w 0x340647d80091a01 0x35ee014802104ad 0x65a3d4c7a90631 0xe0431d416182c2) (w 0xdfc31d4d898c5a 0x12240d8854c9b83 0x84c173825a9b8b 0x1364267421380d6)) (q (w 0x11d42eb4dc7821a 0x7e45744dc9857e 0x136c4e14ae983ea 0x37563ad85449b9b) (w 0x210c1bb899715d1 0x218c0fa8688932f 0x2ba468886f290c7 0x1e063c085ce9a23))) (q (q (w 0x13023cec4a50f39 0x37662068b6b12fe 0x26ea6eec4871459 0x7d42b749bb8236) (w 0x42419f4ddf83f6 0x6941f1422d845a 0x378e388814c9bc3 0x15f26f2c1d707ed)) (q (w 0x28bc3234cc39986 0x37a627c85c69bcf 0x37ae370874915ad 0x19123e3c7c70d95) (w 0x153a6f6c62d0a06 0x6d409c4def8912 0x37ce1de89fc9be3 0x37d6421835115d1)))))) (q (q (q (q (q (w 0x2ba23e8c1ad0fa1 0xcf26fbc843069e 0x1ec45b84df9877a 0x2dac42d4dfb8dea) (w 0x7dc257873b13da 0xda41fa4dfd894a 0x317418b838f0582 0x1c0436986f51576)) (q (w 0x210c1a281f503f2 0x317623285629577 0xd4431584db0fc9 0x37fe6fe88531086) (w 0x13e42918d1110ad 0x214c4cb838f0cae 0x265e4218dff1bfa 0x34466fe896510a5))) (q (q (w 0x6cc3f28dcd1041 0x344442b8997038a 0x37da410cdfd10a6 0x166441f8ddf1b1a) (w 0x197441049978b06 0x16546ef4821932e 0x377e3d88c629a23 0x37fc5748e018dea)) (q (w 0x219c4cb884306ee 0x4340be49979042 0x211c41f87e51376 0x1bd45278df71bea) (w 0x189431d87b10e02 0x2084433862d132e 0x214c42181f706ee 0x2af42ff41f79bfa)))) (q (q (q (w 0x15c41b485ab07f6 0x1d0437a8c2f063a 0x1f9406384b90e8a 0x18ac26b84db10ae) (w 0x7d40fc82f30b32 0x37f4429884303f6 0x7d60fb884b0cd6 0x16541a98061192d)) (q (w 0x214c31584db0fca 0x7dc425866b1bfa 0x7e642181f5107e 0x2c420fdc61f1575) (w 0x1d0a2b8c84306a6 0x211c2b887e509b6 0x34443b986f503f6 0x214c0fc858310b6))) (q (q (w 0x7dc425866b1bfa 0x18fa0fac1f5107e 0x18b455941f786ee 0x7d60fa886283f3) (w 0x17620fdc06d029d 0x15c62fb85ff08ce 0x1f960f7849d0ac1 0x1fc2410c36907f5)) (q (w 0x185c40744b7896e 0x203e2c28c828fe3 0x22223f9c6210fe5 0xd2c692483f8b22) (w 0x5f6005817c9087 0x25da423c62115ad 0x10ec522484b868e 0x215e30b8cf090a7))))) (q (q (q (q (w 0x29ea42dc59518fd 0xb746e94863837e 0x1a5630e869490cf 0x3332444c1b9172d) (w 0x16445f949778b12 0x1e6e30f879a932f 0x300a22dc51108b5 0x185c4074a458b12)) (q (w 0x293e30c8dec901f 0x116a53dc5031881 0x185c661445b88f6 0x29462b28a509577) (w 0x2262519c0611465 0x1d242e44abd9916 0x327451b45c98eee 0xc5c14d835b0152))) (q (q (w 0x292c19882470636 0xc0438086d30dea 0x28de0fa821f0c3e 0x28dc123827f062d) (w 0x87c18086d30dea 0x28de48b856e84ff 0x2b5e104856519d1 0x6418d4ae98b12)) (q (w 0x8ec18086f504fe 0x1dcc2b74b118642 0x2ba41248b979622 0x8242b2821f0b12) (w 0x2e5a574ca450b42 0x16241248a450b42 0x173a5cbc565043e 0xa1436f87850b5a)))) (q (q (q (w 0x1024206835b0752 0x191465486370c76 0x251c3d784bf07ae 0x12bc39d89df123e) (w 0x173e0fa84a50c36 0x12ba5f9c20f0635 0x31062528c03978e 0x2daa641c6631b01)) (q (w 0x8e42b7497d92fa 0x1d044f68b15185e 0x159425284af0e76 0x2b0e2df8ac28473) (w 0x322e25680df0989 0x15ba64bc61d081a 0xc6e18d8ca99b1a 0x243a661c3cf0cad))) (q (q (w 0x300249dc1331276 0x184c5d14ccd81d6 0x1b8c3734ce98c1a 0xcb216cc1f505b2) (w 0x15f21aec35b06ba 0xa7c14d86e395da 0x121c2d68a6c8537 0x2bb6206857a8dcf)) (q (w 0x3ac09a4cf18aca 0x89e01782269a23 0x349608581010e69 0x3606005800301ad) (w 0x1d5636b87550a31 0x363630e840d0989 0x374e07783090661 0x7d43398697019d))))))) (q (q (q (q (q (q (w 0x142428288e4819f 0x20c4281883c8ce7 0x3f43c146738ce6 0x6f440146978206) (w 0x6c43e141bd8f8a 0x1e5a0dec1bd034e 0x1f6c00780090026 0x317662e855c9bdb)) (q (w 0x37d62a28971121d 0x157e24b84ef0abd 0x179a6fbc3bb0671 0x2f926fec299054a) (w 0x25d42e34dff8786 0x380e1bc863a92eb 0x5c415d829306c9 0xd960cc89b302de))) (q (q (w 0xcbc196803301f5 0xeac07a832a9367 0x39428684c29c0b 0x1ec438e83e09c0f) (w 0x126424980089c13 0x21e0fa80869c17 0x2f9a03ac1f500e9 0x7d45d54be783ea)) (q (w 0x1ed60fa87b49757 0x2572c1f515c9 0x7d433b400183ea 0x27060fa89c08cef) (w 0x19e2340c1f50d01 0x7d433f467983ea 0x1b760fa86dc8cff 0x1b6236fc1f50dbd)))) (q (q (q (w 0x7d433e46d983ea 0x1a3e0fa868e8cfb 0x26e231ac1f50c69 0x7d465c49b983ea) (w 0xb6e0fa82da9973 0x992643c1f5190d 0x7d45f6426583ea 0x34be0fa8d2e97db)) (q (w 0x1ea2539c1f514e5 0x7d468c47a983ea 0x346623b85fe83eb 0x1c2591c6071645) (w 0x19fc36e4e0d869e 0x3846208857e9c1f 0x384e28483a11215 0x29f61a880c714f9))) (q (q (w 0x19c036817d0ead 0x2d463c4e1589b6 0x136c0868e150296 0x185c30c88dd0ff2) (w 0x14245918e1314fa 0x185c45183a10366 0x29d253ece130c36 0x6cc2848a7d1c1a)) (q (w 0x1bc12b4a7d8742 0x38564978c629c27 0x10b253ecd5314f9 0x161455d4e1783ea) (w 0x56255dc5650b82 0x19fc33c86dd0d52 0x3866037814c82b3 0x121c2f34e1b83c2))))) (q (q (q (q (w 0x387e033814c9c3b 0x4c004800f0f05 0x2ddc3db4e2191d6 0x38962528a4f1c47) (w 0x32e2713c4a51c45 0x38a61f183e90722 0x38ae23c84090839 0x2f7a716c1bf0a91)) (q (w 0x159c5fe4bdf97c2 0x292a717c611063a 0x88c2e683a91bce 0x38c608984d09bcf) (w 0x12e43a08c2f14a1 0x97c01182589c67 0x2d365a687fe8047 0x38d60f884d90ac5))) (q (q (w 0x38de5d3860d15c5 0x2825f5cbeb0ad5 0x1ee03482eb00f6 0x24ea07cc67701f1) (w 0x1cc271cc1ab01ca 0x2d1271dc50109f6 0x2d1649789c70196 0xcba71ec3751b05)) (q (w 0xc04310834701d6 0x145407284c29c7f 0xeec47f88390c32 0x247c71f88a7077a) (w 0xe3c3a2873b0e02 0xbcc43e4e41896a 0xef447f4e4391f6 0x8241264e45914e)))) (q (q (q (w 0x18b428185ce9c8f 0x33e41e1853a9c93 0x392e21f843b11fe 0x39360a680af029d) (w 0x87c5258b530495 0x13c12a887d068a 0x2d4e30f85830582 0x42c4708c0111e5)) (q (w 0x393406c80b50882 0xe3c5a9814d029e 0x18ac44988f307d6 0x4242204b5387da) (w 0x9541174e4f81fe 0x393c0a6833f007e 0x9cc3158b53114e 0x1e725a9c3ed07d6))) (q (q (w 0x393e61880d90412 0x37b440d81a30d5d 0x393c43e82f1142a 0xeec086883911c2) (w 0x23cc21f843b086a 0xfac5a98c311126 0xe042d68a9c9c9f 0x9742c18565153b)) (q (w 0x206c0a780b50052 0xbcc50a806d11f6 0xc139823107d6 0x23cc727889316a6) (w 0xb042c18a629ca3 0xcbc37e86cf043e 0x36430f8301068a 0x394443e862b1862)))))) (q (q (q (q (q (w 0xe3c5a98e4f114e 0x224c47983ed07d6 0x2d4e10f8a4a87d7 0x23842528a7b1c95) (w 0x10d426e84db1c42 0x392e1c7843f0876 0x2afa727cbab0c8d 0x10ec21a85a905ee)) (q (w 0x137472588fb0b4e 0x2afe1f588f307da 0x238402f84891881 0x21f426e84db1c42) (w 0x23ec17b82f31bda 0xfac21f843b086a 0xfac7258abf0b06 0x24e21f5c8f307da))) (q (q (w 0xbc443e43ed8c5a 0x245c0d4879f0fb6 0x1be4063892b138e 0x38c1c783471b32) (w 0x10ec21f83eb1aee 0xef44538893086a 0x351447f83c31072 0x16b4479838f0582)) (q (w 0x187c30b8e449273 0x242c2878baa957f 0x2b5c126450f8c8e 0x224c1a98ad78412) (w 0xbcc6f6887d00b6 0xb0449c88fb05ee 0x10ec21f83eb1aee 0xfae4798abf086a)))) (q (q (q (w 0xfac2c285891c85 0x6a409b43eb91e6 0x366606381349273 0x23fa66accd50b01) (w 0x198432a4e438caa 0x39461f585a91c8b 0x394e36489ed15d1 0x357619d8d5d0679)) (q (w 0x91a1f5c3eb04e6 0x87c1a28e559ca6 0x224c10483eb114e 0xfae43e85890582) (w 0x7e272bc40d0839 0x122c2f38789125e 0x37b416085c10b16 0x10d421f843b05e2))) (q (q (w 0x23fc1f582f311f6 0xd4c44943eb9ca2 0x396610488929ca3 0xfac4794e5b849a) (w 0x3976069814487d7 0x1c272fc0ef0985 0x11c5fc4e618096 0x2fe6086814c808f)) (q (w 0x398e1f381b31071 0x141432d83cf1071 0x1012732c5a909f2 0x7840a380d301a2) (w 0x39a608283389ccf 0x2e42735c3150971 0x6340b84e6d8b52 0x152405a8839033e))))) (q (q (q (q (w 0x10d42788aad1b46 0x206c1bb8541087e 0x1c6c4c884f91c5a 0xe2c1c7837707c2) (w 0x9b432a86531126 0x22e416082770b52 0x2a8c449438b87d6 0xfac737c8b91c5b)) (q (w 0xfa41bb88929ce3 0xb042a787670e3a 0x2db2739c3eb1172 0x224c1bb8aad016a) (w 0x1bc2438e73033e 0x23ec17f8e710ffa 0x9cc136838b0cba 0x38e21c5c3eb1172))) (q (q (w 0x18ac26e87fd018e 0x13e429488e11072 0x197c3298e6d1126 0x22e42d4838b11d6) (w 0x4343fe4b6d87d6 0x135c6d74e39867e 0x1874470838b11d6 0x1ff21c5c8f316da)) (q (w 0x36bc26e889306a2 0xd444494b6d9172 0x39ce1f588b90716 0x6cc41c83cf1cd1) (w 0xd0c4538e65131e 0x1874252840d1126 0x39cc3fe84db11c2 0xe2c5b688eb11e6)))) (q (q (q (w 0x31321c5c3eb1172 0x224c5b6c5850aca 0x23cc315865d11f6 0xe2e1c583eb1172) (w 0x23cc26d8cc711c1 0x1b7a732c3eb1172 0x35121b5c36b06e6 0x385438b4d458b0a)) (q (w 0xddc1cd834307c2 0xcfc08283d49c2b 0x39a613b82730676 0x22e41608e151125) (w 0x1ff473488a707d6 0xe2c47f83eb1ce2 0x185c1608d448717 0xe6c19d88a69cd3))) (q (q (w 0x82472a4e73871e 0x224c72ac589043e 0xd2447982c11ceb 0x39de43e83eb1172) (w 0xf540828aa30ff9 0x9dc6ae833f1126 0x190413983eb1172 0x39de1c58e77114e)) (q (w 0x26e2716ce2d0ff9 0xf3c7314e7986f2 0xfac45c82c1071e 0x414086853a9cc7) (w 0x17d221fc43f0876 0x169c2d4849d0cc6 0x21ce20688728a77 0x87c30f853511c2)))))))))) (q (q (q (q (w 0x9dc13988a707a6 0x23cc2c784f907d6 0x224a1e9c9ed123e 0x1c741e98e63069e) (w 0x22e42a287670eb6 0x194c27c865507d6 0x19742fa84770b52 0x14ec47585a90b4e)) (q (w 0xbe417d8e7711fe 0x9cc136838b10fa 0x10fc19f438b87d6 0x91a29dc5a90ca6) (w 0x396a2fac2c11cb2 0xd5416087190d9a 0xf9c03083eb1172 0x22e41608355038a))) (q (q (w 0x17d2366c38f07d6 0xf4c10f83490d92 0x1b343fe853b114e 0x22e42d486550ca6) (w 0x15041c5858311e6 0x7141f343d387d6 0x283c06884408a77 0x6fc3fe881b028a)) (q (w 0x64c20b804d038a 0x1ff441c8dcd0322 0x22e40cf81c50366 0x16a4329865504aa) (w 0x9b413983eb05fe 0x150421a8599093e 0x10ec1c583d310fa 0x1d843c68cf4809b)))) (w 0x13e4243804d0a9a 0x21f42cc865311f6 0x160c16085a907a6 0x4d8716)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,1044931881915957381),(28,84929621543246900267909127),(35,972869339471618183),(37,15099961385),(38,9445881512848765796449),(43,89464347826477860678475781),(56,11274756136),(57,463899901429055517),(58,571691990604855458332577273115799808278545),(61,38883833842328280688153713251624009861),(65,4462669916623847844076646281920645),(67,389300641935207681905832873525591345864708),(68,1477237857751212049),(69,1153027618216861757),(78,1720444882482896927),(85,10404224882845128286229),(103,163423802254450952530827460612),(124,163424406791147737239764647940),(148,35667148993250546554183700),(168,140754602934335),(172,1753254225954763819422961832527388271059811970501207703556),(176,4503234731599910820776388678795406),(177,544759509646406076895413289100),(185,66497856775238581375606917),(190,118761685434515),(191,7969714103204348756103),(193,1153027619761283232),(194,9445881489759759950000),(222,711654512695975969),(250,1842008535035191302),(251,208914457567285),(252,25502408817),(253,7969754636150751002757),(264,10773132750418941878276),(265,8560068465856640852101),(266,11544076420),(275,10846928735012546469897),(276,10847144912193109417990),(278,100616656593031),(279,95668787273862),(280,100067236438150),(284,57181517570089),(285,1491011),(289,38386604798998067085049887),(290,633902377769191254640641196191),(306,311992928795602618697247981598),(312,1603343596999467044),(319,39555880037955102833183513466938091224204889587716),(320,14020966683637904154656),(327,6383316631413488566420),(331,7748766872050519959116362566647870),(333,59489240650537402473218025833338626086),(334,1477237858891931665),(337,93696104703966975552249871),(342,128452426897000134244352014),(364,18610368442077862137924355328336510980),(365,277330607695589446404865884176),(373,8633945523490613641361),(389,4685932415216370892853),(397,31435687124049525161099284),(402,5903665252851260727429),(405,11437260579666835849238),(409,6715326459403781218327),(427,12618104422856248451103),(430,93696104726487173115076646),(433,544751652698575308123723169932),(434,318541185977412686956187226029941211709588),(437,15089914069593136472110),(440,53332622852176),(449,972865490711117959),(453,129208186970278),(454,12685009052),(472,25501900859),(474,8633945526239057166495),(486,77380661348778229930229922),(491,1720444882952839230),(494,572010484829044801),(501,15772164273),(502,14093884494345543671870),(503,972864940955279495),(510,80273342496835),(514,896305396087570564),(521,12618036870511105556559),(524,13826056326),(534,15053020595190753755202),(536,923326993851793540),(539,932334193106534532),(542,986377388634980484),(543,8670978643567848923287),(544,129202415255684),(546,229255154376781),(549,77380144857965164930400428),(553,108203214755541699263078479),(555,14462814868921438027822),(557,1860056472676393039),(560,103669742959008987713650758),(574,123314603042287727034376258),(600,436900846404632596),(603,548888),(608,1540282755446259734),(611,12618009843414641926169),(625,186923352809492),(627,15385134048311459332122),(633,15034196124),(635,104465886920727),(647,519972560624373214338937947006833887903775),(669,96717644530288698027540505),(687,77380144799411770892746909),(696,77380624486822979772481710),(734,180324604911641),(739,14093884496544566927454),(740,8438116297492583911527802901028946),(743,572024229194293303),(744,13503584177088541343790),(747,131957436039342),(748,139654017433774),(751,188573492772962),(761,15975623494759893843988),(778,15790962431127678763058),(794,4259615214973086965939501976721855834537443372),(805,1720444884026638398),(806,15975132591953740505093),(825,1144031963700273247),(826,15347983836291233349664),(827,1769950938648330244),(828,1787965337157812228),(829,35737685008404),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,9924825742699498405954),(834,1878034033720860692),(835,22885122161),(836,925732),(837,22885007420),(838,11843318661460032880688),(839,1769972931565568044),(840,56631157776466),(841,14315015698960621871108),(842,124825649627337670324174870),(843,8264857501485405077600),(848,3449113),(850,3514649),(851,3547417),(853,3318043),(854,3416349),(855,3800421121490954739741),(856,3547421),(858,108203214782563847118708774),(859,3514655),(860,3547423),(863,3252517),(865,3252519),(867,3350823),(871,3481897),(872,257515709270547788052012777480),(873,3547433),(874,14352044320389790793794),(875,14499618272979467206722),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,1842030525603495980),(880,15385134061506068627506),(881,59489240650539215899052608955766726694),(883,62128917020704),(886,257515708754034441591753744392),(887,20737130516),(890,3547445),(891,2924855),(893,3449143),(896,3547447),(897,13826056329),(898,6198813158030546354216),(899,140202632290494),(900,7121298993149721706653),(901,117268165960611931365933084),(904,7969961814377993674887),(905,80273342496875),(910,3547457),(911,3318097),(914,819742000445841431),(915,7261394823392441142168785078640663),(916,2941257),(918,15532708014095745040434),(919,756685010740740136),(920,14610298737421724516418),(921,864771401797632064),(922,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(926,118761685434439),(927,572004985794428959),(929,972895729294311577),(931,2924887),(933,1153061707239137455),(935,4685765759488022192166),(937,819735405523927094),(938,2555846082366163931527589801771038),(939,80273342496870),(945,23690428529),(946,684627416702812184),(949,67102393539577835217404049),(950,3449189),(951,45083533844509),(954,3837386685926659637256),(956,3449191),(957,3481959),(960,14462751817976295047214),(961,1008886589873487968),(965,77379886400846562447302801),(966,3481969),(967,80273342496820),(970,15237560108916392214578),(971,657604719426961424),(972,572019281995726886),(973,1022569908321486752807813324855),(974,56630687596566),(975,881506399244266207247021187092),(976,7084373967159050666048),(977,15385052964824119943209),(979,209464549187678),(980,419245489656327940694835022079388746301444),(985,3137877),(986,419245489656327940694835022079390155702278),(995,1337628469937061924),(1000,1585320400987086873),(1001,508942495779299369),(1010,77380144799411771630887057),(1016,13208440776058102145091),(1017,93694961046367352297766943),(1031,1612358493171146822),(1032,103669742742809814099181590),(1040,1153027619291398205),(1046,118761685704857),(1047,711649014467035166),(1055,202317723344913),(1057,93696104744499372198453273),(1059,12617964804669589348377),(1061,10330568524685056933913),(1063,999917878962143366),(1065,1148550411701723343),(1067,572019281995890755),(1069,180325276000281),(1072,9408893420521534013590),(1073,4501442438887274643485),(1075,77379812613877415105822880),(1081,886468435639809360010068811814),(1092,53331682893849),(1101,972878135094837383),(1102,5839052852),(1111,131949919068212),(1120,10469515325),(1122,6752265019837868179496),(1124,314472436758544954498627330070),(1125,14429905049),(1127,824242854582845492),(1128,27985281084),(1130,9445881489758954578080),(1132,633896029395852146353091379345),(1153,1540287703718486098),(1154,113260906135695),(1155,2892057),(1156,29319919365771333220900886),(1157,1720444884563509310),(1158,1720444882952577055),(1159,1540295950055694358),(1160,25504153708),(1161,9408893426020367302818),(1162,1589840493758890004),(1163,3416421),(1164,13171484235866900856880),(1165,1387141674270367769),(1166,1148536666665377990),(1167,3383639),(1168,188573224058888),(1169,186922815430681),(1170,3383607),(1171,153521491862174761383691993096),(1172,2393477854722759352341153754300436),(1173,35665599322623819349434390),(1174,1720444883153903647),(1175,3416445),(1176,508960089374687264),(1177,549498534677430352),(1178,549498534677430304),(1179,84628017358724685541613588),(1180,84626873547985631519580168),(1181,292182262238096376660257587220),(1182,106692389477358200485765142),(1183,3984789486886149554208),(1184,93694961032856553415680031),(1185,22817726484),(1186,999917878961758361),(1187,3383679),(1188,3137917),(1189,572004985593102367),(1190,689133764974657566),(1191,1540278906014588959),(1192,3121521),(1193,4501514520123631337520),(1194,4501514521223411597392),(1195,93089501971846011145134105),(1196,11363568183911840456729),(1197,8302007698110253547656),(1198,7969862721992052097160),(1199,13208400242012188368966),(1200,314472437459624835183314337840),(1201,2810197),(1202,140753059455191),(1203,531476438915268628),(1204,3121473),(1205,12950091770787864870978),(1206,869283249036984350),(1207,65287639638491247896166430),(1208,2892119),(1209,3137889),(1210,314473646385412920766806753312),(1211,3800281511002621902856),(1212,15680241429891399680048),(1213,1153061706769375391),(1214,187473645461542),(1215,2941271),(1216,2548021),(1217,1148518521434792086),(1218,195720049745956),(1219,140200014766230),(1220,3416405),(1221,2892117),(1222,3579091736498750619668),(1223,35666890770368059538980896),(1224,3514721),(1225,176478126587936),(1226,1445708813008764960),(1227,62126769184776),(1228,13208400243661388660815),(1229,7084117225690567483415),(1230,3449173),(1231,1013428677843869846),(1232,12282150975),(1233,14093884496543291547703),(1234,3137857),(1235,65287639638491245748404252),(1236,7121168378863580069916),(1237,115154538245347964873359430),(1238,160949132097932082328365162518),(1239,57429843203460139597349006),(1240,8633945523490613698722),(1241,421996328048354498179238603032272612556818),(1242,314473646385435442613838397520),(1243,13171484234767120597040),(1244,262470492037476332793191841836),(1245,118209782292615),(1246,9445881489758954447001),(1247,9408852893621573304462),(1248,32039596730626465721270276),(1249,1148536666664984729),(1250,6198831174628346757150),(1251,3416373),(1252,2793781),(1253,3025518258807913086996),(1254,2924885),(1255,1711427239008501780),(1256,468428242819514388),(1257,140202632290463),(1258,855784546259771542),(1259,140754602672239),(1260,113260906021007),(1261,1013428677843796105),(1262,53331682918420),(1263,3514709),(1264,725163659089150004),(1265,7895931627206777421888),(1266,8892375584755768656008),(1267,725165861937872926),(1268,127554691555464),(1269,8302007728899599098006),(1270,3383655),(1271,2941285),(1272,4686004472810677190688),(1273,107900983300638041969311782),(1274,633902377769060657947357741201),(1275,77380661308242536426627225),(1276,38387748713333109763326000),(1277,139654017376430),(1278,9445818439365110866080),(1279,10939973686),(1280,2393485284176568275008929151631392),(1281,3121461),(1282,4501257784704677158937),(1283,3121509),(1284,20737638460),(1285,4501275800752655466516),(1286,38385793119740826197835814),(1288,4685765762786892644384),(1289,38386973693346595209527327),(1290,7969754636151019479173),(1291,89765140462371964467937312),(1292,4501275800752655581220),(1293,11363568181163262910484),(1294,711652310518341665),(1295,3449175),(1296,3137879),(1297,14130737436900431904838),(1298,96718751334929821528752159),(1299,96718751479049957943935007),(1300,3449161),(1301,2892105),(1302,3837359660480604667912),(1303,3137847),(1304,38386973693346595008200735),(1305,83572547723273),(1306,22817251353),(1307,229255154516004),(1308,111527244034444843116969992),(1309,27985395772),(1310,23690428476),(1311,549492486222348320),(1312,11363464596172743024676),(1313,572010484829044756),(1314,1612349146650828841),(1315,2793801),(1316,187473712513094),(1317,93696104730989123407880230),(1318,93696104744503220824875046),(1319,1720444884026662999),(1320,1603338648861188137),(1321,38387896309796550079922208),(1322,1603468391569227796),(1323,27985281128),(1324,210562987049040),(1325,572010484359159839),(1326,3121495),(1327,3514711),(1328,2810167),(1329,89464347826480609927438374),(1330,10920981434131632431142),(1331,7583735849),(1332,186922480082973),(1333,1585329197751713824),(1334,486442091439161376),(1335,195719646847017),(1336,633898146528692003996467200157),(1337,2576128490155799620174094440783916),(1338,29319919406308679548862496),(1339,1540282755446259767),(1340,131953610039350),(1341,38387564200849228427837502),(1342,4685909879624235917343),(1343,193521630584864),(1344,549492487161872416),(1345,9445818464106941382829),(1346,4685909891720340357152),(1347,1400671166997774358),(1348,93694961032856003525468185),(1349,77380144857965164930662604),(1350,215426352397754669868924583958),(1351,1711434936193916973),(1352,3514697),(1353,77379886400854259230040221),(1354,30408199935129675889953671086860345352),(1355,10469187605),(1356,3121493),(1357,3121172),(1358,4169432588899231965204),(1359,208930026782740),(1360,2531348),(1361,4362510361),(1362,486445939864076308),(1363,9445602264933595340957),(1364,22817447961),(1365,28253503508),(1366,32989107363860),(1367,11363446580124630458388),(1368,15347943288499343622152),(1369,25502367857),(1370,67077793267732),(1371,1153049062989807768),(1372,9445818439364976550033),(1373,4685981958111276548134),(1374,7932964725840985636894),(1375,1058452028122914919),(1376,9445818464107210014801),(1377,9445818460804647608401),(1378,67102393593621030745907350),(1379,84626873593025476285349905),(1380,118761684983831),(1381,1711434936193818669),(1382,2785429),(1383,79171347423284),(1384,11275149364),(1385,141300197097524),(1386,141294559559732),(1387,31435871591490262122438664),(1388,14094388937636923261046),(1389,12101573072442370629640),(1390,1387138925356941337),(1391,62871263824369476659413128),(1392,468427692929449992),(1393,30789882757149),(1394,2150190453584585897409895756611588),(1395,105564390883353),(1396,13208332658327675117609),(1397,14093884491596093440062),(1398,108203214782563847118798935),(1399,67077457723412),(1400,7986839572),(1401,27649736724),(1402,14021128839615989948469),(1403,1477237857080123417),(1404,1477242807164608520),(1405,3416124),(1406,34156213156237183216386080),(1407,34156139369260888378179616),(1408,468427692929761312),(1409,180327490912326),(1410,122060287959063),(1411,2531609),(1412,2924873),(1413,2924841),(1414,100059920670745),(1415,105565330546713),(1416,4828598637445691263816346489817705039756820489),(1417,4685720721840937361433),(1418,3481929),(1419,72845455256526777146785932),(1420,71333560125763489279221905),(1421,12138209819673881640968),(1422,22079488020),(1423,10367362937489166041120),(1424,92368640614409),(1425,1720444882952634419),(1426,2793753),(1427,2109509262572796326225276819390472),(1428,1153061708312879287),(1429,1157531218381619240),(1430,15975132598552018321433),(1431,3025518247261363159060),(1432,7121298999746992791697),(1433,11843061914494528831496),(1434,1540300898059345990),(1435,93696104703966975753502742),(1436,12618104419006816870422),(1437,4685765761687112572960),(1438,208915397484604),(1439,1148548761762848927),(1440,62870636653085369849487502),(1441,25501859891),(1442,1878034033720860701),(1443,9371909852130196578344),(1444,1927573629621936148),(1445,176478126473248),(1446,1080947483116970008),(1447,7896071247040891789365),(1448,62870046267194771252543621),(1449,767558491468922935149192454185),(1450,972865490711134229),(1451,7969709598505209872532),(1452,93696104744499372399837215),(1453,193521630584926),(1454,572008835561209876),(1455,35737685008413),(1456,160950945671164982053786910752),(1457,4501442454829589061661),(1458,188572754493520),(1459,115759333232568055993253919),(1460,228706002673696),(1461,196819494297638),(1462,62129319714869),(1463,14093884496544566927422),(1464,25502294076),(1465,508951841896570909),(1466,4169401057654526443549),(1467,3416146),(1468,2891858),(1469,96716463916146682937737233),(1470,864776894657568821),(1471,314463067140644518311135330335),(1472,226506375299142),(1473,140200014766233),(1474,999917878961954969),(1475,549492487161913373),(1476,28723593329),(1477,963862685005815845),(1478,38387564223371075929227312),(1479,140753059455129),(1480,1153061708313141463),(1481,3121234),(1482,7248429116),(1483,886454532439265270390128451620),(1484,67073967824925),(1485,104465886863513),(1486,252219172996694036),(1487,252219172996677640),(1488,436879952126877704),(1489,67075712712724),(1490,67076048257044),(1491,67076048199709),(1492,123709487833241),(1493,314470321470415540720478142508),(1494,89464347826477860678582297),(1495,89464679867871187450511385),(1496,13356163207),(1497,999917877820309556),(1498,633896029395852148002358796433),(1499,14093884496542821785631),(1500,3137893),(1501,633898146528692006745246269599),(1502,7969961801734012739732),(1503,3137895),(1504,104464745152564),(1505,1153027620231028896),(1506,633897844481704544924962390160),(1507,187473712513032),(1508,7969817686545936883860),(1509,91269531877428),(1510,38387564200834382403084296),(1511,196271013724220),(1512,1013431976714576025),(1513,633893309312767023936848658604),(1514,572004985458630681),(1515,1013430327178879174),(1516,972895730301067411),(1517,2924626),(1518,531476438914875412),(1519,633896030576466281221154160797),(1520,8633945525139679756445),(1521,69824491782164),(1522,1153061707440439455),(1523,21103786607845173499510295188161822761),(1524,486445940937998356),(1525,486445940937900040),(1526,14647012062339038109700),(1527,631416522539732422639724716072),(1528,69824827285535),(1529,11363446580124630286341),(1530,1720444884563640382),(1531,869298093987987519),(1532,7969961814378463568008),(1533,972895730301067417),(1534,59380272168980),(1535,4353823459647709954068),(1536,56630687481876),(1537,57180108226568),(1538,14027382918),(1539,118209782243481),(1540,2785379),(1541,77380144799408473029337248),(1542,187474920702012),(1543,633896029395829624506663829661),(1544,28790374420),(1545,4501473982225467121693),(1546,633896030576466281221019943071),(1547,187473981145186),(1548,77380144799411771631329440),(1549,77379554463065167451390111),(1550,1585320401255530527),(1551,1144014369366417449),(1552,77380144799408472357863581),(1553,77379554476576516559077533),(1554,64877494984726),(1555,140754603065439),(1556,233100022153245),(1557,20737310740),(1558,12281241623),(1559,3481957),(1560,972865490711134341),(1561,140200686108767),(1562,855787295844065437),(1563,1477242807163953160),(1564,140200686051494),(1565,14362132563),(1566,1080981565830127687),(1567,1153061705091522735),(1568,57180443770888),(1569,77380144848943669407244448),(1570,633902378027301561432032952454),(1571,16040517807),(1572,96718234826097957221507104),(1573,13208400242012188368934),(1574,508963939074711605),(1575,468419445921054728),(1576,100615380787239),(1577,1080943079768596521),(1578,572004985794191389),(1579,38386604799000266108305439),(1580,8191178623676855869590),(1581,9445602261084432236694),(1582,9445746396616225054880),(1583,3023129),(1584,4685864852974146412566),(1585,25502408764),(1586,12986944724889504325663),(1587,16108036137),(1588,140753596252201),(1589,210562987048992),(1590,93696104730989123407626259),(1591,93696104730989123407650835),(1592,106115154305174),(1593,572016532814282784),(1594,869299739899117598),(1595,10330428900450748276755),(1596,4685909895567288565780),(1597,981897982156210240),(1598,62870636594536924620849285),(1599,1477237857751212057),(1600,59488916131983744046680402108340305926),(1601,77077913344508114605703313),(1602,1585329197751574560),(1603,983009018435187404163063734297),(1604,10330428905398617710614),(1605,12618104419006816657427),(1606,767558489956262898957153460249),(1607,4686004479957905686560),(1608,108203214755541697383784486),(1609,11437233557518913232918),(1610,767558489734897463724165423142),(1611,1540287703248216083),(1612,2109509262572796317218077564633096),(1613,27985248333),(1614,108203214755541699262603271),(1615,59489443474633438989962801551258279968),(1616,10330428905398617710597),(1617,108203214755541699263193167),(1618,93698798207825464135139366),(1619,195720318353511),(1620,169881526616100),(1621,11806488200064876871712),(1622,11806208973589243494431),(1623,968378385771577503),(1624,7121262964898364047376),(1625,9371815281487770419216),(1626,96716463898127886784397343),(1627,1148550411030372511),(1628,14905446628855839596585),(1629,981902380337037398),(1630,468427693869367304),(1631,2785371),(1632,17282053194344027993389681465626984456),(1633,1153061707239055519),(1634,124826276771579287373799446),(1635,572013784035156033),(1636,154488363679752),(1637,77077913403061505019486370),(1638,463918594066161684),(1639,732891939128536614101445804040),(1640,209464213700706),(1641,67077457903714),(1642,59487456041162078251922754660907933734),(1643,1153027619290603581),(1644,1400689309610598431),(1645,4686004472810878517280),(1646,572010485298724896),(1647,572010483016794143),(1648,2941239),(1649,1153061707238989983),(1650,122408425186410819356295234),(1651,119688342092277903713206338),(1652,4026949652),(1653,14093884496544365264951),(1654,12581228962302216781874),(1655,1481737610027728928),(1656,13208400242012188368983),(1657,140202162446495),(1659,8892384591956164354210),(1660,140753260757118),(1661,240188780329855988082560630792),(1662,27985322088),(1663,229255423000674),(1664,1080983771162443888),(1665,2393485284176568275008928950255638),(1666,279807093712985205292776423456),(1667,25502253147),(1668,2891796),(1669,25502916716),(1670,15237582629114894729278),(1671,1153061708447334606),(1672,84628017358724685071810568),(1673,578539513939236769778528472925482716512297),(1674,38387896309803697107091488),(1675,1720444884563640414),(1676,9445818463007429492817),(1677,1153061708514058399),(1678,2941249),(1679,7895918079571503816727),(1680,12987985065750416711712),(1681,195720049868877),(1682,9371914347487110922366),(1683,122060287959111),(1684,3416141),(1685,93695551342177711003418671),(1686,767558491468895913001336619015),(1687,28317776302989068642133190450579977017154502541316),(1688,93697322468302865973043250),(1689,15347943288499343638548),(1690,1148538315999994054),(1691,22817218565),(1692,1711434935858372661),(1693,16040648838),(1694,4685981960860727042128),(1695,557139212270719285252192338054),(1696,436879952126877718),(1697,127558449897625),(1698,4686004481607575519280),(1699,6198822165229935296552),(1700,1585320400517308441),(1701,35666890770368059538669590),(1702,633902377769191265085330546845),(1703,59380607713300),(1704,572010482547023901),(1705,25703735356),(1706,4686004471159463518237),(1707,1153061707239186566),(1708,131957436178606),(1709,9445818464103182475345),(1710,104465886986408),(1711,56630352052244),(1712,7969714102104837202053),(1713,140203907678424),(1714,9445881502955711504567),(1715,9408708776785840767129),(1716,1855540226450571272),(1717,3416084),(1718,579414276066963901515499298961),(1719,17614096554156082120610028742137651204),(1720,3837359660479732252697),(1721,508963939074850836),(1722,13245334269154263154750),(1723,981897982155882520),(1724,111225344864159681416273961),(1725,792726454291046533),(1726,9445881516150320775343),(1727,35666890738840111556059165),(1728,10470203527),(1729,11363464596172608782365),(1730,7969862721992052097172),(1731,9445881514501254660255),(1732,208915732537373),(1733,77379554490087314904318097),(1734,1540287703248683030),(1735,118761685901462),(1736,1013416029299327124),(1737,2474746155116483258299711521964052),(1738,210563725328482),(1739,767558489956258394258014412822),(1740,10330428911995217690632),(1741,6235715653377287422097),(1742,3025536274855891451924),(1743,3025536274855891451933),(1744,7969862720892540469396),(1745,1585320401457127455),(1746,1585320401456848921),(1747,96716463925153882192478225),(1748,27984928821),(1749,1720444882952658999),(1750,233653200797704),(1751,140203303641304),(1752,1711434936193916981),(1753,197367035142169),(1754,126035018231857714196570165),(1755,93696437024583479422345241),(1756,1044931881915711525),(1757,122060287959175),(1758,140753663361193),(1759,96717644530285399425548319),(1760,208915396993069),(1761,77379554490089514531528857),(1762,1585320401456848913),(1763,8302034750497363517593),(1764,16108085391),(1765,14093884482798926438455),(1767,1720444884228038750),(1768,11363487116369903132692),(1769,93696104843579114092019731),(1770,226505905651792),(1771,767561212105432901075004178454),(1772,463922444504449046),(1773,132506252411049),(1774,4169432588350617026568),(1775,28992069692),(1776,96716463925156082222358557),(1777,65289927183388373549236359),(1778,9445602264933595340953),(1779,314473646569880338961296433199),(1780,14094316844858177626215),(1781,2474746155116667824827337135243289),(1782,981897982155816976),(1783,193520556310545),(1784,84626873538978432130621448),(1785,77380661380287484403196064),(1786,4353868502242194751510),(1787,869295344537821334),(1788,140200686051478),(1789,20737564732),(1790,13577312602188096593959),(1791,1153061707440464031),(1792,20737679420),(1793,208915397091373),(1794,93696436884972440863948831),(1795,103367511418527590241263641),(1796,14056711752231344865328),(1797,8634089656273022886021),(1798,92363339276341),(1799,262463237744553761983627837444),(1800,108203214755541699262726151),(1801,6494015113553259995281),(1802,571992890495377456),(1803,262470492037476332792856092678),(1804,7969754636150751019153),(1805,7969754634501483577489),(1806,13577312605488242499632),(1807,7969754636150751019143),(1808,1008926177124515936),(1809,3137618),(1810,69826371133527),(1811,3137623),(1812,8194885793539350061414647989608480),(1813,1477237858892439631),(1814,15771828289),(1815,1387163115082653716),(1816,999917878961954963),(1817,468430989652467732),(1818,77379554481079565961142425),(1819,47832514338845),(1820,1058464122214334488),(1821,119687567288493311217205314),(1822,11363487114170745634845),(1823,11437373172956055117849),(1824,581890156181973229468431622164),(1825,1153052362262691966),(1826,140203706032318),(1827,89464347826480609927438344),(1828,69825498636343),(1829,633896332512773287944022532199),(1830,972865490711109768),(1831,519972560624373214339454500879093320859692),(1832,129196441804825),(1833,10957829881335109820457),(1834,3800281511003427307561),(1835,1477237859295092816),(1838,5903665252851260653701),(1839,103367511432038389123571731),(1840,15100870713),(1842,8670947093079676412001),(1843,4381493223491685054086858595696774),(1844,797206960617087038),(1845,186921070796837),(1846,1153061708111814871),(1847,15772155929),(1848,15772033049),(1849,1058437180420530239),(1850,8670433616195125379113),(1852,2150158270771006118245676865765422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0424385ad15fd 0x1342f888fb0b06 0x285422041918716 0x206c3148e4d07de) (w 0x6cc0df87fd1072 0x64445c819f038a 0x17c417f82fb04aa 0x9cc1f5838b009a)) (q (w 0x10fc32d404d84da 0x64e1c7833a8323 0xbfe026865f11d5 0xcb21e9c3cf17c9) (w 0x105e38089ed1922 0x15ac58185dd19e1 0x1d3448b8b150ef6 0x103425284bf0e92))) (q (q (w 0x160c2cc88fb0aca 0x294221fc8f30c3a 0x129444984bf0e8e 0x21f4470840d0c3a) (w 0x238432984f9087e 0x13447582ff1cda 0xe2c2c188f30b52 0x21f42c18238809b)) (q (w 0x224a17fc8f30716 0x31c5cf443f9c1a 0x11060e280611126 0xbfc470887d1c72) (w 0x229a2fac3eb1172 0x23cc16085f51cea 0x43419c45f590fa 0x39541ea88a70d9b)))) (q (q (q (w 0x9dc3f288930a4a 0x21f402688f30582 0x17d447584d705f2 0x9b417d85f1087e) (w 0xfac45c838b04e6 0x2b5a17fc2ff11c2 0x10fc2c188f30582 0xbfc3fe80611172)) (q (w 0x224c1c583eb10fa 0x166473488fa85ff 0x13447f838b05fe 0x32bc45345f191e6) (w 0xe3c1d0839b1072 0xfac45c85f10beb 0x12ba2f8c04d11fe 0x16b42f14719894a))) (q (q (w 0xb0457689ed0f0e 0x17042b286170b06 0xe2c17f859911f6 0x136479804d11fe) (w 0x238217fc11909a9 0x932026c04d0be2 0x1c0c0a3438b80c2 0xe3c27b45f189a6)) (q (w 0x11c086823089ef 0x93c1174747829a 0x27b4439424f807e 0x17144dc4873923e) (w 0xb041bb83e8941f 0x2b5e1f588b90686 0x734648c625008d 0x9cc1188e3d1036))))) (q (q (q (q (w 0x20e438b89c70642 0x2494479861f16b2 0x13410b83010e2a 0xfac45c88930686) (w 0x2b5c0cf8c9096b3 0x9cc190823116b2 0x300256bc893009a 0x53c0a680b501b2)) (q (w 0x93c47988e10c4a 0x2d660cf804d04e6 0x67c5ac84db0e8d 0x1d1e0268273049e) (w 0x1344328818907a9 0x43426d814d067a 0x9cc12783eb04ee 0x93e56b88a7009a))) (q (q (w 0xe3c1f28d1d16d5 0x85c47982c1067a 0xddc12788e10e8e 0x224c56b88a7009a) (w 0x6421f2c3eb1172 0x20e462b88ff1b5e 0xddc1f28105066e 0xfac45c82c10b52)) (q (w 0x229c449804d04a2 0x93c470874715ae 0x93e18a83e88323 0x23fa0c8c6250321) (w 0x247c59a8903184e 0x129420684af0e76 0x137426d88eb11c2 0x23cc2d481910c56)))) (q (q (q (w 0x1ff20c8c04d04a2 0x298a0c8c1911ce2 0xb042c18a511616 0x21f4026821711e6) (w 0xfac45c81911c1a 0xfac55188b884a3 0x29f41f7883887cb 0x19a447f88eb1cca)) (q (w 0xddc11782f90cba 0x9cc0c8826d05f6 0x1361f588b9009a 0x2384139c58f0471) (w 0x1ff4026862b09b6 0x21f4479825107ca 0x2eb2026c8930322 0xe6c721419186aa))) (q (q (w 0x2a12128c5a9071e 0x39141fc88ff033e 0x238472584a5081a 0x350c26d88f311d6) (w 0x16a402685f711f6 0x20e217cc62b0b4e 0xfd40e8838f191a 0x2bcc1b4892507f6)) (q (w 0x16b4063881b155a 0x187c449830115c6 0x1342fb88fb11e6 0xbe43fe85a70b52) (w 0xf963b4856a85f7 0x194c27c8b6514ed 0x23cc2068a7b11fe 0x23ac47084a5090e)))))) (q (q (q (q (q (w 0x17dc47d84dd09b6 0x18ac2d385a9009a 0xbec45c82511c5a 0x38fc34286f884a3) (w 0xfb415089b885f7 0xdbc2be848508a6 0x27b44a384a706fe 0x16142b285c11a7a)) (q (w 0x2bcc5778af1155a 0x16b4466859d11e6 0x169c02685f711f6 0x16a459488ff0c5a) (w 0x224c17c87fd018e 0x39021f5c251114e 0x7ac47083f9094a 0x206c1f588eb09ae))) (q (q (w 0x1ff431680c71732 0x16a459482f911fe 0x229c449862b009a 0x2db4479425184a2) (w 0x23ec44982511172 0x169c2d4804d0bee 0x9441a3889284a3 0xfbe2438d3c87d7)) (q (w 0x135c470840d0251 0x161430b83ef11d6 0x23fc2d680c711e6 0xfac45388931652) (w 0x17dc47d82f90ffa 0x18ac2d385a9009a 0x12945ca412984a2 0x16b43fe84db11c2)))) (q (q (q (w 0x22e4449835106ee 0x1342fb88fb0252 0x94431585a70b52 0x9462e08e248253) (w 0x16b42c2848712a9 0x23cc17cc5c10c5a 0x19ac47d866d11d6 0x4a41f5c66111fe)) (q (w 0x1d1e2d68b94890b 0x2b5e1bb881b894a 0x194619e865109a1 0x224c2428b6d1171) (w 0x23cc094865d11f6 0x67c5de88e095e7 0x2ab42a78503016a 0x318c3d789910a8a))) (q (q (w 0x19c42fc84770c4a 0x16a402681290a82 0xddc53e88390b4e 0x2bcc47f84851172) (w 0x13444704b0b9126 0xe3c32484f90a06 0x1e944a38625067a 0xd0c453810518c6)) (q (w 0xddc53e88391616 0x23fc31686171126 0x121445c812915e6 0x18b46d8483991e6) (w 0xe6c1f687b7125e 0xfb410b8e7295e7 0x251c47986170f32 0x23fc3168b3d0f4a))))) (q (q (q (q (w 0x22e444983770cbe 0x23ac33488fb090a 0x1d72094c1291072 0x19fc362479999fa) (w 0x39ba585cc811073 0x4a609487fd090a 0x344a1f7c5ad07dd 0x1eac3d689ed0eda)) (q (w 0x2d4a242c5650f4a 0x166443e8a510dee 0x1bde094858311f6 0x121c3ccc7990a89) (w 0x229c1c78abf0dee 0x33e45948e4509f2 0x188c2c185a911fe 0x1bde44988f30252))) (q (q (w 0x1ff413f8743114d 0x238406380cd13da 0x8e471987730ed2 0x166443e8a510412) (w 0x160c466859d11f6 0x8e647985650252 0x224c47986f707de 0x9fe09485830c4e)) (q (w 0x229c3fe8bfb11c1 0x25dc42d8407081a 0x1dc402f8a910842 0x127452882090fb6) (w 0x16642fd887d08ee 0x1342d385a911f6 0x23fa210c1290b06 0x129420685c9101e)))) (q (q (q (w 0xfb447f459d8aca 0x2afc2ce88e11cda 0x251c4f68917071e 0x15942d6856b0ed2) (w 0x9b45e983f48b3b 0x10842ce804d04ee 0x19b4313889311e6 0x4a42c1827f11d6)) (q (w 0x240c3078aec84db 0x293c3dc8a1f0ef2 0x25d213bc6170a06 0x224a13fc509035a) (w 0x16761de88a7068a 0x1ff237bca671125 0x167443e47db9ca2 0x17ec25081ed07f2))) (q (q (w 0x398421d85a70b52 0x4a421a826d0b32 0x18ea2cec04d0cd6 0x160c4498a51140e) (w 0xfec1b4887d11e6 0x16a42fd84a103da 0x13421a843b0b4e 0x167447f862d0cd6)) (q (w 0x9b409485991cc2 0x166443e87db11f6 0x10d6136812911f6 0x10ec68784f90f31) (w 0x4a424385db0b06 0xfbc47f459d886a 0x10d447985830b3a 0x1e6c1f243ef8252))))))) (q (q (q (q (q (q (w 0xef447088a7081a 0x343c7228e6d09f2 0x9b42c1843b0b52 0x23ac47985650bb6) (w 0x10d409485ad07de 0x23fc3168cd284db 0x160c2b285ad04da 0xfac21a88f30252)) (q (w 0xf96281854484db 0x13e45ad43eb890e 0x1dc44c8843b1a1e 0x166447d85ad0ad6) (w 0x4a447985650b06 0x187425285c887df 0xfbc4758e6d11c2 0x15942c1856b122e))) (q (q (w 0x166447d85ad11e6 0xf6c5b743ef8252 0x1e1c3dd8b3d0bc6 0x1ddc4f6877b125e) (w 0x10d631685c10b5a 0xd4421dc0c70d09 0x17d46ca83ec8b3b 0x33c462588e1042e)) (q (w 0x23fc30b85c1086a 0x22e42c185ad07de 0x15942cc88fb04da 0x10721f7c12911e6) (w 0xfba2fac56b1612 0xfbe094887d0c46 0x1c8c48b8a511125 0x160c470840d083a)))) (q (q (q (w 0x11dc09488f307de 0x169c47d85a90bf6 0x8e4449404d809a 0x10fc22087fd09b6) (w 0x9b445c83ef0466 0x10844494239809a 0x10fc11c88eb09ae 0x8cc13688b9009a)) (q (w 0x4a431188f307de 0x4a64c983e8809b 0x13602686f707dd 0x8e62d885af1371) (w 0x171a136cb930c6d 0x2bb21f7c6171446 0xfbc3dc860f0ef2 0x10342e086170b8e))) (q (q (w 0x10fe031814c8843 0x2bca220c209062d 0x382459e45a78c2e 0xfb44d283e08b53) (w 0x11420c45af8c2e 0x16c65f686d8808b 0x36e2311c0dd0265 0x1bde213856f009e)) (q (w 0x19123ccc303062d 0x35ba322c5070b96 0xb24126479b8b72 0x82c2b747db840a) (w 0x1b6410e86788ffb 0x21f616883e090b7 0x224e06f80e90d01 0x229e1cf83950db9))))) (q (q (q (q (w 0x17ea45cc4a516ed 0x18242be48cd893a 0x23ae2e085c711c3 0x19e2479c06d1cb9) (w 0xaa42be48fb81ee 0x8d418b48ff8542 0x1c0437a83e11496 0x434d49758e3a)) (q (w 0x2c4412440019366 0x19e234dc2090aca 0x11542f34993819a 0x3dc340445588ba) (w 0x1a0420a84c49367 0xadc1174a239126 0x260c1e7819d0086 0x8a215bc52903a6))) (q (q (w 0xa66124824d0532 0x20ca55fc0370491 0x225a579c1d103d6 0xc7a584c827130e) (w 0x312a588c20906ea 0x7fc13c4235846a 0xcf419f83b30772 0x168c3ca4b59809a)) (q (w 0x1b0414c45a38b4a 0x1e661b787988533 0x2dbe1c9839d0db1 0x1e52247c71f091d) (w 0x29c21afc32d06be 0x207c455890103c6 0x1c7e026880110d2 0x200a021c043045d)))) (q (q (q (w 0xc455f4bad83b2 0xcc0168248957f 0xcea016cabf098a 0xdf418f4abf83fe) (w 0xef432b437d8406 0x2f4e10f8580977b 0x244a613c0ef18d9 0x13413c4913809a)) (q (w 0xed602683b484f3 0x112a549c04d1525 0x1345f0444b809a 0x2a2e0268a8a97c3) (w 0x2eea607c04d181d 0x13460a4bbb809a 0x9160268244982b 0x22430c04d10c1))) (q (q (w 0x13446c4009809a 0x27d602689f491b3 0x3a175c04d05d5 0x134009400f809a) (w 0x315e0268cca8027 0x29c2636c04d19ed 0x1341e64a71809a 0x32460268d6c879b)) (q (w 0x35323c5c04d0f15 0x1345da4caf809a 0x26c602689b0976b 0xd92665c04d1c15) (w 0x1345ef4365809a 0x136026807a97bf 0x3e203dc30706bd 0x1f8a1afc4b70152)))))) (q (q (q (q (q (w 0x25b64b687f703be 0x334e0f181f11029 0x17a267ac0090f1d 0xe5c36e4cf785a2) (w 0x33e661c8752872f 0x1d5233ec67d0e15 0x1c2e53989b90746 0x344e00480130ea5)) (q (w 0x24009800f0ead 0x22ec0e8881c9a3b 0x35b610b8c4a9a9b 0x200a6b7c9631b19) (w 0x3656579881503be 0x4c67ac00f19e9 0xfec17289129b63 0x19c1184db987ee))) (q (q (w 0x340ff8cf89b9b 0x1d5267cc011000e 0x139630484e51946 0x10a6214842b0a31) (w 0x10ae1da89b107e5 0x146600480130e5d 0x328e48989b107f1 0x26c24d4c1d71351)) (q (w 0x38261fd83f70766 0x35f268dcd1b0489 0xf4413c4d7d87a2 0x1f8c063882687a3) (w 0x38b664e8c809c17 0x2232719c60d062d 0x18ea71cc7f7018e 0x103c2624e339c66)))) (q (q (q (w 0x390e2b2856e9c83 0x1964725cdc90339 0x1ffc06388949ca3 0x1f8406587ea9cb3) (w 0x3dc7204a97952e 0x279c5d688149c83 0x7340ea87c293cf 0x200c0f087c4975b)) (q (w 0x1bc0a74bad975a 0x27164e288069cb7 0x328a2b9c5ad0ae5 0x199c6dc83870712) (w 0x34406987829947 0xb7c17482789cbb 0x74c0f5882a9cc7 0x39a60f58ca29ccb))) (q (q (w 0x39b60f881e51019 0x39be1e583c504f1 0x12d2640c5651901 0xb943844a499492) (w 0xd7e066835e8e13 0x223444288451cd1 0xd960ad83649ce3 0xc5a273c62f09cd)) (q (w 0xcf2739c373041a 0x3644cd8e7598ea 0x7bc3e14e7781ca 0x3c28c4e7b83ca) (w 0x344e0078d128a33 0x179a73ec3b304f1 0x48c2a44e7f8b8a 0x57421541238a06))))) (q (q (q (q (w 0x212215c17102bb 0x5b41f9844f05e2 0x2160ae83b50856 0xed20aec0fd06c9) (w 0xd966f283fb05ca 0x2faa215c3b91cf9 0x3143404e7d8b56 0x440ae4e818172)) (q (w 0x32c4f3814482bb 0x19bc5384e83816a 0x39bc56282789d0b 0x2f40668e0e9d0f) (w 0x103449084be9d13 0x1b0e36187309d17 0x303c746c2dd17c1 0x3a460f18e8f9c12))) (q (q (w 0x303653483811819 0x522749c4dd0291 0x209c74ac10503b2 0x3a664468e9789ba) (w 0xda474dcb9318c5 0x39bc0c5808102da 0x454087878f0676 0x36344bf8b6a8103)) (q (w 0x85c08ac88f021f 0x129406c80811d3b 0x1c8a040c1d3108a 0x45409284231172) (w 0x85c44784a5081a 0x3a643f58081067e 0x45605a85030a2a 0x2a5a092c5790c8d)))) (q (q (q (w 0x145474c8827022a 0x140c44680b50a06 0x225c32f8cc2822b 0x137450a88ce9d33) (w 0x25fc6c64e9f83ca 0x223c44e861d12be 0x36432985bf12ff 0x15942ef8d8c9d43)) (q (w 0x129475045df8b5a 0x7947494ea18cbe 0x39474e833e9d27 0x3a8474ece930fd6) (w 0x129474c8897104e 0x223c252810e9d33 0xcec751c0d9042e 0x225c41383cf1612))) (q (q (w 0x13e474c888d0a0a 0x18ac1298bca9d4b 0x197c26e8ea10296 0x2f2e54b80b50642) (w 0x3a9e2828b83104d 0x225c54b8bcb111a 0x2d427c81151d4a 0x31840408826822b)) (q (w 0x12fa5e5c4a501b2 0xf5c3dc8a1f113a 0x2f2c30c833d071e 0x287e08a80b5094a) (w 0x243a5e5c89d07b9 0x186452f89910246 0x2f2e5e5888c8247 0x315474b4a1f943e)))))))) (q (q (q (q (q (q (q (w 0x2f2c54b8809016a 0x20e41134a1f943e 0x43c74582a500a6 0x221c447897f0c3a) (w 0x3a7c3f580b9018a 0xc8411984a501b2 0x209c05a84a51d3a 0x225c05a8e990a52)) (q (w 0x2f2e30e888e844f 0x41441381b31a96 0x21ca62ac4a501b2 0x85c3ad88738c3a) (w 0x2c2419f8da3111e 0x89c584c88d18aa 0x3a5e5bc854898ab 0x1fac0e28e99894a))) (q (q (w 0x287c113888d18aa 0x16b444a4227822a 0x23043158599172a 0x2c2454b865f09ba) (w 0x287c44b8227152e 0x382208ac4a5022a 0x19b41dd83f91d1a 0x1454446882715e6)) (q (w 0x3a7c6c842278a06 0x18a44828022943f 0x28460780a708d2 0x37143e582f100f2) (w 0x2854413891f0eb6 0x233c082890f00da 0x2b4a579c1e301b2 0x223c1c78c0f14f6)))) (q (q (q (w 0x2bcc5ac833d05ca 0x12940f18a1f111a 0x3a3a50fc2270c32 0x19f253dc1eb0cda) (w 0xd6c1548ad3850a 0x242c68b863b0c6e 0x48c3d787bd0c5a 0x287c3f58a7b111a)) (q (w 0x186405a8165044e 0x4146c84123910a 0x140c28a888d104e 0x7c40fd88ce844f) (w 0x209a50fcd9109ba 0x3640828d4b034e 0xe3c71383d695e7 0x287c4468af3067a))) (q (q (w 0x48c4048a97044e 0x21142528619110a 0x141474c4123816a 0x3a3c0cf81d1104e) (w 0x221444b86611ce2 0x223c30e8af2844f 0x287c4468ea71bf2 0x22141138809152e)) (q (w 0x211408a8123112e 0x2e8a08ac4a5016a 0x265a091c62d06f6 0x2efc2c0422780ba) (w 0x287e2818b5c932f 0x31844138081111a 0x2bce6e4819a8103 0x223c584c61d17b9))))) (q (q (q (q (w 0x36425280809747 0x2047528b088103 0x20606c8115111e 0x35ec73188af12fd) (w 0x209c08283c501aa 0x21141908bc118c2 0x20425280af01b2 0x1414750888c8103)) (q (w 0xf3c4138ba309f2 0x225c06c83211782 0x20675181150102 0xcfa057cb670139) (w 0x25f44a140818102 0x20410b8115111e 0x35625281228103 0x225432e85c9111d))) (q (q (w 0x18fc30086090b5a 0x26244ef87af0c76 0x225c25288c10966 0x454040880901aa) (w 0xfd456c85f68103 0x22541b482f30b32 0x16ac56a85ad0c76 0x277c57789470f5e)) (q (w 0x2214259862d0e76 0x2c2206ac4a50c32 0xcf427c888f01b2 0x35444b83bd0e0e) (w 0x20608a8081110a 0x24da06ac9511679 0x37ba08ac4b5164a 0x141448743c5838e)))) (q (q (q (w 0x352a4bfc0f512fb 0x26e256ac5050366 0x14544644ad98446 0x35bc2574b0981ea) (w 0x10246b44b67894a 0x79c1f9445b88b6 0x2f0607e87529747 0x18aa5c9cb930c75)) (q (w 0x19e471d4c558cd2 0x35ee5f888349adf 0x15ba6e2c71d0f25 0x12942b28bdb97b6) (w 0x35fe3108d7e9bdf 0x18643ff862d1bd5 0x1ddc31686e09bd7 0x159430c8deb101e))) (q (q (w 0x39c610b825c9bd7 0x2b0274ecb6711e9 0x1034678841d0b7e 0x393e5398e4e9583) (w 0x3a7e45a866111ed 0x1f2a750c1ad1a95 0x2d4245814f03de 0x2fac5f485f5009e)) (q (w 0x1294447889d0aca 0x376c44a85ad09ba 0x395a751c88d09ba 0x166444a888f090e) (w 0x3a9e15782309d4b 0x223a6f7cdef111d 0x3aa612e821716d6 0x13c0378acf1881)))))) (q (q (q (q (q (w 0x37bc1008ea89d57 0x1d0458a8ea513da 0x3aac25284af0e76 0x37be3f58ea30fd6) (w 0x166444a85df111d 0x305414683fa8bbf 0x24846c6428d83be 0x2486027888f113a)) (q (w 0x1e7408782011ce1 0x3ac2ef888f094a 0x129404088831bde 0x13b42778012821f) (w 0x3ac490810e8bbf 0x129404088831bde 0x43e60b84ae8103 0x43c4ef86091711))) (q (q (w 0x209a3cec5ad095e 0x1414750492193a6 0x12bc4b18e409713 0x1ebc31b4963894a) (w 0x12bc08789df0c12 0x4da6f7c5b7182f 0x332409b4b1f963e 0x338e67182449993)) (q (w 0x43a738c4dd1bb5 0x27b42b28ac10b56 0x12bc3a08b150e76 0x17542254ea1894a) (w 0x2482751cbe10712 0x33d2490c4f90a0a 0x15ba67ac4ed0bbe 0x245c37084b5061a)))) (q (q (q (w 0x288453b430d9312 0x102628884091b56 0x3182752caa30101 0x207441d8e9301b2) (w 0x129405a80cb1d2a 0x19c39b4c6189ba 0x41474a814d01a2 0x12d2754c1e5142a)) (q (w 0x20ec5db87b71312 0x3184091881d1d52 0x1cda5dbc4dd094a 0x1374749838301fa) (w 0x1cdc033817e98c3 0x207450a8c6101a2 0x2fc45cc883b13ce 0x24045db88a90686))) (q (q (w 0x2020bfc4dd0a82 0x2040bf8b9995ae 0x18b456b890082ff 0x1ffa0bfc08102fe) (w 0x2043348ad79546 0x19a432f817f1732 0x3186206880e976f 0x3432754ce6f0679)) (q (w 0x40c5e04d0d871e 0x1c8c715842c9783 0x258c57d862f03ea 0x3aae2528def1726) (w 0x29766318a5d121d 0x3aae1a18eab1559 0x23b252ec50314b9 0x18045c94ead9732))))) (q (q (q (q (w 0xddc75588a89d5f 0x206c09084b70102 0x3ac6757808106ee 0x3ace30c861d11ed) (w 0xddc2528e9b11dd 0xa945b54eb58102 0x38ac47b89b915da 0x2bec2dc87230eee)) (q (w 0x1824316862f0c62 0x37bc7598b93172a 0xd7c5554eb7894a 0x29f463180350f56) (w 0x2aae1bb84a507ba 0x3ad409084b71d6d 0x3ad65db808106ee 0x3a7275bc65d1d59))) (q (q (w 0x197404083771036 0x23d461e8e2c9d73 0x1ddc715842d0d8e 0x2bec304862f0e46) (w 0x8cc25d8b930f3a 0x12946f783210cba 0x3aee2828da29bdf 0x3ae275ecb831069)) (q (w 0x12dc04083771bde 0x12947578eb70242 0x2c0a6f7c08106ee 0x24bc0fb4eb78e46) (w 0x37bc7588eac9d73 0x2edc2528eb50cba 0x1fda6f7c08106ee 0x37bc0408bb71546)))) (q (q (q (w 0x3ab63ce87fe976f 0x29761bb8aab14b9 0x200432e87470ffd 0xddc252832114ba) (w 0x1fb23a3c0811546 0x12dc1bb87471d56 0x2edc75780811546 0x20425283771bde)) (q (w 0x1a4625286908e8f 0x131464e8c6506bd 0x247c4f68761096a 0x1c8c3908b151312) (w 0x1294243840d1606 0x272471e4aab8aca 0x121c2068a489607 0x7344794a49894a))) (q (q (w 0x1cfe1bb873e976f 0x319640a89e71429 0x29a47368a151019 0x186448787491312) (w 0x1e8441588bd0a2a 0x129433684dd0cbe 0x239a3d0c10501b2 0x243c52f87bd0b8e)) (q (w 0x23b430c862d0a2a 0x20cc330866b11de 0x36408287a11166 0x1ccc068880c8b8f) (w 0x30c403387a1974e 0x256e0ec895b1d2a 0x20ac6f7c5150841 0x22f445a862d12b6))))))) (q (q (q (q (q (q (w 0x137432f86691176 0x37bc4194eaf8cda 0x23b431688e718e2 0x22cc330866b11de) (w 0x171e04085c71d5e 0x203405a838117c5 0x1ccc0368a15029e 0x20ac0ec810301fa)) (q (w 0x197c44c88bd17e2 0x37be252866d09ba 0x3192757c4a50f39 0x1e0c3168ba70c4a) (w 0x2fc4419810301fa 0x2284459866111de 0x2043a385c71bde 0x19c3d0814898cb))) (q (q (w 0x20ac4b781d900da 0x226445e862d17e2 0x1e8633684dd0cbe 0x25746c280671cb9) (w 0x18b45d388150c4a 0x19844778bf11066 0x31943d088a11166 0x171e04087470b8e)) (q (w 0x170420686951ad1 0x31c2528ab48f43 0x197c45e8c658c5a 0x2043f786691176) (w 0x35a62e3866d0e8e 0x23bc476862d1569 0x22cc71c86610cd6 0x171c3a384a51ad2)))) (q (q (q (w 0xeec3848ea88b8f 0x35a623980928e13 0x9925fbc36917ed 0x140c6124def8542) (w 0x247c2448dd4984b 0x366c01a87cf166a 0x1fbc28180b506be 0x290a59ac17501b2)) (q (w 0x252a59acb35081a 0x15224a5ccdf02ee 0x251c3ae890b02ee 0x334259873b1312) (w 0x38942e686dd0cfe 0x3cc4a5836f06fe 0x22d459a882b01da 0x22b404084a50642))) (q (q (w 0x226259ac8bd0a06 0x22f46128b351c92 0x11dc17485f8966b 0x293c2a28ea90b7e) (w 0x251c3ae88991056 0x16ac06c80eb01ca 0x2bbc5ee873b1312 0x140c59a80c70966)) (q (w 0x19c445e85990c5a 0x21342a08081094a 0x37d22fcc5c70e8e 0x1e7445d4671890e) (w 0x240a426c4a50cba 0x17e259ac48716ca 0x31f22fcc747109a 0x1b440e87dd05e2))))) (q (q (q (q (w 0x32c0cf81b108ee 0x352c6fa883b0e6e 0x41408480ff17ba 0x1f72426c4a501b2) (w 0x67c0a2848900de 0x2f746a58df5016a 0x173413b4b65894a 0x20406686790db2)) (q (w 0x9dc61e8a4284ef 0x3cc4a5836f06fe 0x2d94638883b01da 0x2404281884d11ea) (w 0x198404084bb0ffe 0x19c213bc4b70cd6 0x36408288010a06 0x21343398670909b))) (q (q (w 0x39d2338c4bb01b2 0x213619085050a06 0x252e252848706e1 0x18b452785dd15dd) (w 0x252c2e345dd894a 0x198413b8671109a 0x240213bc5c70bf2 0x9dc75788a91c92)) (q (w 0x171c2fc86610cd6 0x19c62d6893284ef 0x251c3ae85dd0a89 0x1294259873b1312) (w 0x118630484608bbb 0x36407587091151 0x36245ee8d4d103a 0x2194480883b0a06)))) (q (q (q (w 0x31c25989df0f5e 0x140c2ee4709894a 0x70c246854e8bbb 0xfcc1b48b70909b) (w 0x246a499c32118ea 0x24cc4558e3f17ee 0x21343ef82f103b6 0x1f4438485dd107a)) (q (w 0x1c0437a875d0f5e 0x12cc3a2898913be 0x9dc384c0c7094a 0x2042fc86610cd6) (w 0x3a7a13bc5c70e8e 0x1d1c13b86190c3a 0xddc2528b9284ef 0x2ddc37c45c78c5a))) (q (q (w 0xd0c25283991282 0xd0c5818a688bf3 0xf2456247478602 0x12cc4c585449267) (w 0x15142df8d5a9297 0x18b42818a4f0c6e 0x5ec3808a889317 0x12cc5ee8b2f0e8a)) (q (w 0x2a2607280c7094a 0x1fbc40083771d35 0x22d2562c081094a 0x20455185991d42) (w 0x9dc6ed84dd158a 0x2b0447b4b038c32 0x181c3088be90b56 0x16746ce87230eee)))))) (q (q (q (q (q (w 0x129445e837706a2 0x2b1458180c70b32 0x9dc0408ddb09ba 0x2c0e1808d9c958b) (w 0x3940d5859d1a65 0x5c4149816e8b3b 0x57c6ce8d1b016a 0x1f9c4298d7709da)) (q (w 0xd0c2cc85290abe 0x1d1c3f083770602 0x129404083d30fda 0x39c43f782771ce2) (w 0x2b04451416f958a 0x181c3088be90b56 0x10ec6ce87230eee 0xf4c2cc80c7094a))) (q (q (w 0x31c13b84a51606 0x5c604083770102 0xc0406384a51b39 0x2f765b388b496cb) (w 0x2c3c0b8889901d6 0x2b1413b83d302de 0x5c630e8ea082df 0x39c42cc82770ff2)) (q (w 0x20d40d5813297ef 0x31c21d8b670d3e 0x2daa612c35106ee 0x20d410b843b0eee) (w 0x309406c80e5067e 0x10ee040835106ee 0x190421d899b17b9 0x266e5fb816f158a)))) (q (q (q (w 0x31c5b2859d1051 0x1884544459d86ee 0x2c3c2ce88991056 0x2040b78bf71336) (w 0x2641c783de82df 0x1ac409c816917ca 0x29a43a2871d0d4e 0xddc063880b0f9a)) (q (w 0x212c583891a8133 0x12941bb809907bf 0x26408a88988133 0xf4c0e981dd161e) (w 0x266063819f094a 0x129441480e5165d 0xd4421d83df018e 0x2f7208ac08106ee))) (q (q (w 0x26408a882b01ca 0x5bc0cf8ac517ee 0x2fa204cc2770102 0x4562b28ac10b56) (w 0x5fc0b7cb990ffd 0x1374082895a82ff 0x5fc45e87ef0c5a 0x108445a41dd8102)) (q (w 0x20ac45d862d0a2a 0x2640ee817f117a 0xf4e2528eac83bb 0x3fc0368b670ead) (w 0xf7e0a4814f01b2 0xf7c0f28eaf1039 0x226c04080cb016a 0xf4e05a83d309ba))))) (q (q (q (q (w 0x2bd447a85650b91 0x26244ef8c2f0f5e 0xf7e25284b50e82 0x10ee0a68253067d) (w 0x9dc04083d307bd 0x3a4c07f875687a7 0x226c40b81e5142a 0x334459e459d89ba)) (q (w 0x32c2ce87ff0b5a 0x23d22cec377016a 0x18742ce895b9ae6 0x12941e986010c06) (w 0x33fc2e443d38102 0x16b445a861d0aca 0x12940ee83d31176 0x3a4a0eec09904ee))) (q (q (w 0x23d440e8b6701b2 0xddc40d80cb016a 0x188445143d38102 0xf4c1ef459d8c3a) (w 0x5bc04082770b3a 0x13c741416f82fe 0x3d40bfcbe917d6 0x10345b3856501b2)) (q (w 0x22ec44c88b50b5a 0x12940ee816f0fde 0x5be04c85410102 0x7764a78a610fe5) (w 0x22d21e9cea502dd 0x22ec2d68be90aca 0x31c04c84a507a6 0x30aa04cc08102de)))) (q (q (q (w 0x1704678416f894a 0x171c04043d38c32 0xf7c75088f687bf 0x1d7475d43df9d66) (w 0x5c4473883515f6 0x12ec55b83df1706 0x9dc2cc808106ee 0x23b421a83d282e3)) (q (w 0x23da1e9ca5d11ce 0xf4c47789011556 0x1e7447a43d39d66 0x172675788ec87bf) (w 0x2aac34885051075 0x2d9c06c89870b92 0xf7c30e83210102 0xc8404084a507a6))) (q (q (w 0x348c361417182e2 0xf4e28084fb1c5a 0x103434889ed185e 0x1d0430e8b670aca) (w 0x22cc25788b50e76 0x8cc25284b702e2 0x22ea0b8c3210132 0x12ec5248ab70b32)) (q (w 0x3a9445a81211166 0x9dc0408171018e 0x27b427241718132 0x1c8c3908429061a) (w 0x1d6402784231d16 0x3dc6ce81f51d06 0x17e42b280d90b8e 0x2d9c20683430602))))))))) (q (q (q (q (q (q (q (q (w 0x12943fb88a111ce 0x167404083770476 0xf7e1bb8eaa861b 0x22a445185991581) (w 0x16ac391877707be 0x12943ce8b9515f6 0x2041bb823b04ee 0x204551830d0b3a)) (q (w 0x19e2186c1710132 0x2f6c0778e3b041e 0x15945b386911a46 0x1d04617862112c6) (w 0x22d41efc4a5095e 0x5c444c823b0102 0x26618680991166 0xda42d680cb1549))) (q (q (w 0x29ec70488f5102e 0x1fe442e81f11ce2 0x7c421d417191ce 0x3a82186cd4309ba) (w 0x2a743ff84298b32 0x1f9c53d8a970fc2 0x2d9c06c8565061a 0x334c7478814861b)) (q (w 0x10a4476443b90b2 0x10ec0658a9d09cb 0x5c42b2830d0fee 0x18740b8430d894a) (w 0x2a4a0b8c4a5061a 0x35ec40b83651d1a 0x2174252862d181a 0x32c5fe895a861b)))) (q (q (q (w 0x36e46518369102e 0x23d42d6830d11ee 0x21744518e7103e2 0x5c425288e70ff2) (w 0xed41c38c34861b 0xd9654982e51362 0x36e215ec2bd0895 0x2ff454e443b97c2)) (q (w 0x13c627444b8702 0x7c46c8814d016a 0x39a454b45c789ba 0x37ac2d6880117d2) (w 0x10342b284a50ffe 0x1fb418084290fce 0x10340b884a50b8e 0xc3430e8b6701b2))) (q (q (w 0x5fc2d684e48853 0x10a43fb88a101ea 0x12942068b6701b2 0xc342b2861d02e2) (w 0x5c604c82770102 0x23dc6fc813d1be5 0x1664179898b0c56 0x166447a413d91ea)) (q (w 0x20d4392897c82ff 0xfea186c8f7137a 0x3462214c1e317c2 0x171e37b84e58b56) (w 0x262c45186210619 0x1ebc09e891f05e6 0x251c4c4875d13be 0x12943ce84af0e76))))) (q (q (q (q (w 0xc360f1843a827b 0x26413b813d11e9 0x4f625281710f3a 0x10345b383d30d21) (w 0x8cc30e856507be 0x30bc39d89ed0102 0xf4e25284af0e82 0xf4c0bf813d156d)) (q (w 0x9dc25284bb0f3a 0x4f60b88541096e 0x5c653483810d15 0xc341e082dd07f1) (w 0x2ca41158d58861b 0x1c1a1e9cc39177a 0xb744898e451ab2 0x38bc2e343df85ca))) (q (q (w 0x1d1437a8381181a 0x12d43a08c2f162a 0x217453d88168877 0xaf613382bc8b8f) (w 0x17260f58bdf07f2 0x1b0e0fe81ff04b1 0x1294316843b102d 0x1bde2cc82f3018e)) (q (w 0x2ef430084f9121d 0x171c47b843b1cee 0x1cec48f83d90642 0xbcc06384a5096a) (w 0x12ec2cc862b09be 0xe0440b443b8242 0x1bdc21d88a31236 0x129425a87450dea)))) (q (q (q (w 0x187408a443b818e 0x137c36185c90876 0x12ec2cc82f30c56 0x2c5439d89ed0242) (w 0x31c25284b50e82 0x39a463288f6822b 0x16b43048c0d102e 0x239c47a895b10ba)) (q (w 0x4f408a80c7094a 0x10ee04082770132 0x16b453c8df71075 0x211c06c80e5042e) (w 0x10345b38b6b17d2 0x1cec4f6891f0aca 0x171e06384a5096a 0xa840bd837f04c9))) (q (q (w 0x212c48d890f0662 0xc0407583471c7e 0x1bd435387010c42 0x99639d891f0e8a) (w 0x9dc08a85c70875 0x456040813d0132 0x17fc62384910bb1 0x166455b443b8bee)) (q (w 0x150409082770976 0x1c222e3c13d022a 0x172632083d90c32 0x24042d68af10e11) (w 0x1bde2e480c707b2 0x1f34414878b1015 0x22a442687d102e2 0xf4c1328a791092)))))) (q (q (q (q (q (w 0x1d742e385c90dee 0x31c08a84b31312 0x9dc04084a5027a 0xc3204cc09907b2) (w 0x2524559411583c6 0x71c16a83e6827b 0x99634683e082e3 0x107213bc811121d)) (q (w 0x1054546430d88ee 0xd0c6eb4415844a 0xe441cb45c78602 0xd067378340872f) (w 0x172607e81030e65 0x12fa346c4dd0ac1 0x170420683ef08c2 0x32c40f43ef8c32))) (q (q (w 0x1bde4f68b9688c3 0x1c2610485650635 0x1052392c3450602 0x103c546441581ee) (w 0x12240444759843a 0x1da436986f68f3b 0x1594104856d0ee6 0x1fce2f68c568def)) (q (w 0x2c2203dc92500f5 0x1f3a408c6190756 0x70c563481b80be 0x212e1a980709093) (w 0x39428a81a11275 0xeac13b493b8c32 0x30bc3cf42778a2a 0x1e7e3a287410dea)))) (q (q (q (w 0x2bb21bec37d0f69 0x77c41247b58c3a 0x9de07a827692b7 0x26c412f49638602) (w 0x1d742a2497d93d2 0x1b3c3bd8b969317 0x175a4cdc2090dfa 0x251c47545d78566)) (q (w 0xabc2fb49e993da 0x29264cd8b52855f 0xae41574a5d8736 0xae67378b9a855f) (w 0x6721e4c3c907a1 0x162439243d19cde 0x9c648c82708e4b 0xb248cc1050299))) (q (q (w 0x2282016c6cb0e92 0x14bc28c4a619792 0x2d4c5178aea94f3 0x2a260288136945f) (w 0x2aae26e81e50ac5 0x2b6a560c3011c79 0x170c5074ac580aa 0x4147258b3e8b87)) (q (w 0x80c18b4a0f879e 0x5ce0698172958f 0x13523acc0f70eb1 0x4145e04adb8a56) (w 0x29462c48a5095db 0x374a578c6671bfd 0x18846134af58c42 0x171e30d85c69613))))) (q (q (q (q (w 0x381a4e0c4011381 0x12dc0674b3d8956 0x2cfe30e8cf0819f 0x35123a7c3430e9d) (w 0x161421a4b658c2e 0xfb630b83ec886b 0x3e25a9c61f16a5 0xd1472a40f9896e)) (q (w 0x2f0630f8bd29733 0x3a12322c6170c89 0x19946f94bd383d6 0x2fa63108e4097bb) (w 0xa321afc0c706bd 0xd14574428d83fa 0x136003804c95d3 0x379a5fbc3451ca5))) (q (q (w 0x167c11c4c258c36 0xf7e17983de8473 0x258a13bc62104ed 0xd144cd49638c32) (w 0x27a630b89e89337 0x173a2e1c5a10b85 0x88c14d45cf8c5a 0x2a760658a9c8537)) (q (w 0x23aa613c3491c51 0x162c21048eb8c2e 0x30e61908e768843 0xfba37bc5890ded) (w 0x11ec22d43ef8b16 0x9c62c2827088b7 0x12125cbc209172d 0x187451144858b1a)))) (q (q (q (w 0x2160e880849447 0x3a8a464c6191191 0x186c5174c4f8cca 0x2cfe2c38b3e945f) (w 0x2d4a3e9c34f0fa5 0x7b40264b53868a 0x2d161c08b44809b 0x24ea0aec0d102b9)) (q (w 0x187c14d493b8182 0x30e63208c388537 0x2e5a5c4c0e51711 0xd145174b97868a) (w 0x315e0308d10945f 0x31962cb858f11e9 0x328e0e0805d0271 0x2e5e4f686cf172d))) (q (q (w 0x1dae737876b1d0d 0x105e3a284170e75 0x4ca678cce10afd 0x70458f41b7836e) (w 0x1e8c36541c180b6 0x12345a58170963f 0x1a40a34171838e 0x1fa40608806828f)) (q (w 0x10342e08bc09a23 0x346e065880a9a33 0x1b62699c0cb102d 0x7946c04d4584f6) (w 0xbe01782289a9b 0x383403883550fd5 0x35660f38c0e8453 0x33ee030848719f5))))))) (q (q (q (q (q (q (w 0x356e75481ff067d 0x8526b9c0910339 0x85612c80230522 0x1782158c2b104f1) (w 0xc0c18c4d7b8902 0x3676167824c9b37 0x2a2214cc6770531 0x93c1264a8981d2)) (q (w 0xcce0758332849f 0x93e38e86d3049d 0x397a421c7011085 0x86452544ad895a) (w 0xb543e44db98752 0x17c1254dd385a2 0x28e04680a29bab 0x2ba26ebc3010881))) (q (q (w 0x12243ec4ae993de 0x3d454389409bcf 0x12ac2164a878756 0x37ce1a280709bd7) (w 0x37d607a80eb0fc5 0x37de45583471001 0x2a34198860f19e1 0x33c610f8b6a951b)) (q (w 0x2daa6ffc1530db1 0x247c4f684c1185a 0x14545434c2d881a 0xc1e1838e0e950f) (w 0x21e2703c5d90bf5 0x3826632887f0b16 0x97a712c6131b19 0x87c34d4e2985ea)))) (q (q (q (w 0x149c2b0469b8da6 0x11fc23c842c9c5f 0x205c0dc87f89c7b 0x392e23f854e9c83) (w 0x3672729c2c307cd 0xe7c7294d9d80be 0x3e60bb80f89ca7 0x5de1ff8401097d)) (q (w 0xfbe210860b07dd 0x512200c21f13d1 0x12b44d9442180c6 0x184c220417782ee) (w 0x26ce1e7886c895b 0x1e5a4f4c19f07f1 0x340fe81ff1c26 0x23ea709c011000e))) (q (q (w 0x2cfc47840ef81de 0xa9422b45a18b42 0x168459f8b6b0dae 0x30c05b868088af) (w 0x30e2068af6816f 0x37822d0c95b10dd 0x20e471648fb86ea 0x256e221842c9073)) (q (w 0x2c2a57bc0590845 0x1602585c40d192e 0xca64f686950652 0x1faa598c2f11661) (w 0x2cfe038834d1be6 0x2c2e48f89ed1615 0x3786440839b10d9 0x33f233ac7a30ce9))))) (q (q (q (q (w 0x19845944cfd8b22 0x397e26d84d29cab 0x165418d861313a1 0x36ec6ab431b8412) (w 0x39de32f8e75899a 0x3a1625c89cd194d 0x3a1e2c380c70b3e 0x135c73bc5231ced)) (q (w 0x23c474388909d17 0x13e43254e878ff6 0x3a3619c84d1071e 0x1332747c8cb1149) (w 0x6040994e9b88c6 0x3a3c743417b82f6 0x464638418191be 0x3a3e06381329d0f))) (q (q (w 0x216a750c3811501 0x165c70e485b8432 0x1de22380769d47 0x134426985330831) (w 0x3a962cc8d62888f 0x3aae2d685930bc5 0x200c41780d11b41 0x13e43384ead9056)) (q (w 0x1224724873909a2 0x350c3cb87830e6e 0x269c6c2825501a2 0xbcc1d5839b0c5a) (w 0x392442a4671976e 0x21433684db10b2 0x392439c40858282 0x34433684db1cba)))) (q (q (q (w 0x2edc3388085028a 0xfcc1728de51662 0x2161c783ab1352 0x30c406b80b106cd) (w 0x392440984db1b0a 0x201433689b1102a 0x26a46f283f3010a 0x22c20a0c3ab071e)) (q (w 0x136c1b3c8b31c92 0x1ccc06881491d26 0x50440681cd176e 0x392441841418736) (w 0x3ab433684db1066 0x200c4d488f307ee 0xe6c1c781411056 0x13741b341418756))) (q (q (w 0x344399436789b6 0xd9c4d3814900ce 0xeac40681cd176e 0x134c29c43678736) (w 0x10f420283f90cda 0x11cc049826f05ba 0x3440b58199135e 0x36141c78641010a)) (q (w 0x1bc1b389a91862 0xe6c1d589a700ce 0x6541c68d688a73 0x5405881410332) (w 0x30c46c2838f0a72 0x19c03783671352 0x2c61cd83ab134e 0x26bc239803b0125)))))) (q (q (q (q (q (w 0x18f209fc13f0332 0xe0406583191406 0x65630d8db68283 0xd5e30d851506ad) (w 0x10621b3c529195d 0x245c65344739b76 0x24e231ec7230a73 0x32c392467180b6)) (q (w 0x1d4c3c780150eae 0x1c96080810b0e5e 0x2016231800f0831 0x34da479c5211b15) (w 0x395a49cc75d1312 0x6409949a98b16 0x8d42b64b31826e 0x1edc3dc89170ef2))) (q (q (w 0x15946e785c1171a 0xdfc56342358b5a 0x2bec1d88e78958f 0x10142664d69925e) (w 0xe6c31685a89b17 0xf8475c87168b53 0x1cd4291865f02a2 0x29c20a8c5ad0b52)) (q (w 0xddc53e45a98cd6 0x17c50b824c9b6f 0x78c2d44a17859e 0x226c6a680469bcb) (w 0xcf419f82b5045e 0x8d244dc4dd1ce2 0x170c2f042358b1a 0x395e16885ae9a9b)))) (q (q (q (w 0x7ac73ccbe107ed 0x1df45488af69d5b 0x135c6ed4eaf9c5a 0x247c4ac8d8c9bb7) (w 0x6dc34f869d138e 0x27920dbc351017e 0x2b4463f49598b32 0x183c25a49e590d6)) (q (w 0x14ac6d84c7f8636 0x16643614eb18a62 0x3ad617986c29d67 0x16241048ca90881) (w 0x3a9442e872f0aca 0x32a600680070022 0x17a429cc5390f11 0x440a88859090e))) (q (q (w 0xddc1a1800d000e 0x384a0a8c5ad0b16 0x21040a882c105aa 0xddc65488650fa6) (w 0x301c3a983010686 0x4439984db0f1e 0x54642e800d000e 0x1cdc7388a5d0e5d)) (q (w 0x1e3c1a1861b0b4e 0x21740088007001a 0x29f436688590ea6 0x9bc0ff882f07aa) (w 0xddc0a8886904ea 0x1c00887330f1e 0xb0470a43d5801a 0x1d3c10f88411d66))))) (q (q (q (q (w 0x27fc42e85a70e6e 0x1ccc3c783d5020e 0x21a400680070022 0x3384678415182a2) (w 0x1b36139872e87ab 0x3442f85870132 0x54442a8011000e 0xddc1f0415190ba)) (q (w 0x5460a887e694bb 0x145a654c4d90ac1 0x102c20e451792d6 0x2229c45312d7) (w 0x338618080bd019a 0x264a75cc4591371 0x13e42004993817a 0x21940ce88690d92))) (q (q (w 0xbdc04f86610496 0x13c1f983f70582 0xda4556409f843e 0x386c397858f013e) (w 0x35c05a814d001a 0x1f9c0a881d70292 0x24a04fc0070022 0x344d781990a66)) (q (w 0x2c417e409384de 0xfdc330866b10d2 0x27c049816b07e6 0x136c0a480d702ca) (w 0x75c1378269071e 0x4439c81511046 0x1f9c003894d001a 0x19845b28868813f)))) (q (q (q (w 0xb0417988650163 0x1f9c0eb83f307ee 0x634268426f82a2 0x4406b816b04de) (w 0x4943ca416b800e 0x12a4259873b128e 0xdbc347869901f6 0xc0430f8aad06fe)) (q (w 0x217c3168223044a 0x5ac04983c310d2 0x54441181d70e72 0x35c00687e7129a) (w 0x1ce426d80070022 0x3400380110fce 0x24c26d8d848127 0x54441187391082))) (q (q (w 0x3400387e7129a 0xbc470940938022 0x3384049809701f7 0xcbc5258841044a) (w 0x1f9c428809f16a6 0x24e180861f02a2 0x122c2d6863d084d 0x3acc36188650b06)) (q (w 0x19840428868813f 0x219431580b107e2 0x27c16082f304aa 0x13c03781650f2e) (w 0x136c6c2814d01ae 0x3400380111be6 0x2160a887e703ae 0x534027873d0849)))))))) (q (q (q (q (q (q (q (w 0x21942c5848b09b6 0x2c63f3815105e6 0x2c412b804f013d 0x1e5a04fc1ff03fa) (w 0x1c008809f01f6 0x27e0a887e7001a 0x2c5404f899b0e5d 0x75c04280930dfa)) (q (w 0x4439c81511046 0x1f9c003894d001a 0x187c4cd8330810b 0x1b32049c21f0602) (w 0x214008800d000e 0x162c2438c40813f 0x3ad442c804f10ca 0x9d40ff8d4312fa))) (q (q (w 0x262058c1510fce 0x2c642f80b10b06 0x24a042c085013e 0x1c008872f1be6) (w 0x24e07a80b1001a 0x1cd475286e710c9 0x216400a8d510702 0x5440cf81f103c6)) (q (w 0x4400680070fce 0x21a42438a5a813f 0x2c6335866110ca 0x101c2a284f90999) (w 0x33f424385f50eba 0x166443285650b5a 0x544058862b0b06 0x1e5a058c7e709b6)))) (q (q (q (w 0x44027806f186e 0x53a06bc00d000e 0x2a444ef80d7159a 0x21942d68ca70ee2) (w 0x21646a18e710b06 0x136c0a8809f0162 0x1c04280930e72 0x2163f3800d0022)) (q (w 0x1cbc049cae914a1 0x340038011010a 0x27e27c8d26810b 0xf5a058c41909a9) (w 0x297c3de8abf071e 0x9a45ac80d90982 0x5446038855081a 0x2bb441785150fce))) (q (q (w 0x33e4434826916b2 0x1d4c0a88c0710aa 0x1f9c008800d000e 0xfb427b869481af) (w 0x35a07dc9470b82 0x32a2042c845010a 0x262a06bc6670a46 0x1512092c48719fa)) (q (w 0x31c63f41519a12 0x6362d9891082d7 0x7f63758b970de1 0x3a120ffc40d17d5) (w 0x16443c78757018e 0x4400680070b5a 0x216042885c84ab 0x272456e425584aa))))) (q (q (q (q (w 0x306a134c20902d6 0xeac517426f83be 0xbf6224855c84eb 0x170431680d50bc5) (w 0x1daa06ac5ad0b0a 0x135c26643f18232 0x136408389ea8983 0x95420284c089ef)) (q (w 0x1c042e3878e8bc7 0x4343a98dab0f7e 0x35dc26c84d301b2 0x149439a882f0356) (w 0x10f42f184f90a46 0x9542188437080a 0x9542028e5e8bc7 0x7140d98d77129a))) (q (q (w 0x10dc21e85e31c42 0x178e25d82550862 0x13022fac4db1aed 0xde41cb463d8a46) (w 0x1a66202863c8d2b 0x2a8c3b246c384aa 0x152239ec4db0d9b 0x264439e84cd09f2)) (q (w 0x1e3c1bb83e30e36 0x1b0c71085e3080a 0x954218843d086e 0x1e5e5fd87528d87) (w 0xd441a1873d1aee 0x10dc20286c30f1e 0x1b0e12a843d0862 0x1b32411c5b30c6d)))) (q (q (q (w 0x95420284d3021a 0x1b363c7873d0f1e 0x20bc29a873d1b15 0x95436687530732) (w 0x329a361c78f0d86 0x21462c1873d8b5a 0x251c42ecaeb0ead 0xe6c1f3871510bf)) (q (w 0x14c18348658696 0x4dc5988c6f065e 0x1e3a183c6a10df6 0x13e426a80d91256) (w 0x186c2f18255080a 0x1d4c36187350736 0x36418346a18d9a 0x135c5358e2090d3))) (q (q (w 0x1ef44c8886909a6 0xb34163885d0f72 0xe6c1a586a110ca 0x1c4c36687530c36) (w 0x10dc202843d07fa 0x1cd42f182550862 0x10c42fa82c78d86 0xb3612a843d086e)) (q (w 0x1c541f183770f1d 0x21443ab45f5998a 0x17d41a1878e8d43 0x134c06c810d0ea6) (w 0x1b0c39a85e3080a 0x10dc21882c71aee 0x13e41668255087a 0x101416684cc8bc7)))))) (q (q (q (q (q (w 0x38822f1c5e304aa 0x362c4a684d90a12 0x10dc202843d09aa 0x134a2fac4bb0862) (w 0x178c1d0894d059a 0x1b0c39a82c71aee 0x10c421b8405087a 0x1d4a163c4bb04aa)) (q (w 0x12ec086894d0756 0x95420284d2859b 0x19fa166c4db059a 0x9a22f1c0b9018a) (w 0xbe43ab4269869a 0xcec3bc8d6c8d87 0x373c08e85850f72 0x135c27c852509a6))) (q (q (w 0xb341c784050982 0x38843ab86170b82 0x10f421884370d86 0x163420042cd84aa) (w 0x10060308d988677 0x121c2a6885f0eb5 0x1d944178509035a 0x1536166810d0232)) (q (w 0x153426a8c710a79 0x31ec32084050a82 0x10c421e8437058e 0x1e7c0b5454d84aa) (w 0x31c2d685830096 0x544c48a348d87 0x1cbc42e8a7b0f6e 0x1e3c08687650d86)))) (q (q (q (w 0x135c27c84d30c56 0x153471084c10cda 0x10dc1638c7b080a 0xb3412a8431087a) (w 0x1edc48b86a0802b 0x134c08e8d431216 0x130426b84f90a4a 0x10dc1638c7b080a)) (q (w 0xb3412a8431087a 0x153600a87530c36 0x1e3c350c3011b2d 0x1d9448587bf0e02) (w 0x101426980d9129a 0x1d4c30d82cd0976 0x1512361c255002a 0x1e3c0638487122a))) (q (q (w 0x5d436184db0eca 0x388416686410a7a 0x10f421884370a9a 0x1efc42e454d84aa) (w 0x1d943c786a10e02 0x13546c580d909b6 0x186c16684050a9a 0x153612a80150ea6)) (q (w 0x31c3508d6b0df1 0x17d406c87650f1e 0x186c2a684f909aa 0x95420280150ea6) (w 0x6b47474015859a 0x148c0928e20859b 0x10c421e843709f2 0x153600a873504aa))))) (q (q (q (q (w 0x10142a684db0999 0x4bc2a7454d84aa 0x33f4391875d15f2 0x1d942fac591090e) (w 0x10dc34c8e210a9a 0x1cd412a8431087a 0x38c484454d802a 0x13e429a882f035a)) (q (w 0x3640cf89088d33 0x2ef419e83f709f2 0x2ab41b48661077a 0xf0c08e46c3818e) (w 0x1d4c34c84d50e0e 0x1534202878f0d86 0x31ec00a87350242 0x10c421e8437058e))) (q (q (w 0x13e4092411d84aa 0x35dc26d8d8b058f 0x101431e8e21023a 0x954218843d086e) (w 0xf4a00ac0150e6a 0x3164117411d8cce 0x1a6604c872e8a9b 0x1b0e2438cfd1d6d)) (q (w 0x1e3a200c3530801 0x1c4c2c8869914ce 0x10c421b80151976 0x36ea00ac255087a) (w 0x6bc12142558a36 0x180430584c48487 0x12bc52389a88d33 0x182408746cd894a)))) (q (q (q (w 0x38c424410f8c16 0x1d4e08786368e27 0x1e7e07f81090e71 0x214603480630e71) (w 0x108c22284111381 0x17446254445884e 0x159447f8c9e8ba3 0x3404004801490bb)) (q (w 0x18fc4b48c4890bf 0x1bbc674831c90cb 0x24bc5a184408ddf 0x71c5bd4441938e) (w 0x271c4978e3290d3 0x24561c08d9e9223 0x2614257492b894a 0x26164c4891712fb))) (q (q (w 0x164029861d1615 0x27ae10f8b36935f 0x2d82517c2e117c1 0x2d2c4344a6786ee) (w 0x103454648698912 0x2972535c621043e 0x1846674a5d85a2 0x2afe1b7885a94f7)) (q (w 0xfa20aec1cd02b9 0x13420ddc37b0376 0x19a42ad4acd8a36 0x87c4f94ae98922) (w 0x187c2c4856514a2 0xdec1a18b3a93e7 0xe641a1894095db 0x2c2e0d78da69283))))))) (q (q (q (w 0x14ea432c8c110c9 0x321c36c8b6f0586 0x1a9c4978cad0502 0x209c3b3875d0e3a) (w 0x221c27c85350a92 0x32fa598c1c51122 0xb0c6b48b379312 0x2a5423f84790d3e)) (q (w 0xd540308cc91912 0x398c11388948587 0x21ac10980230f96 0xcdc44785870586) (w 0xf34442838f078e 0x221c4228bbd0cae 0x209c0d680d91122 0x46c08981190f1e))) (q (q (w 0x1fac745888d0992 0x32d2011c62b09b6 0x11e436d89b91972 0xa042a78c1d08fe) (w 0x24bc38d87670762 0x46e34f86a50d4e 0x11fc23c8cbf0e61 0x2dbc1f342139312)) (q (w 0x153c3b3871d0502 0x24bc1d88cb90426 0x153c60e8e3c8427 0x19fc34082130eba) (w 0x31dc6508c8901c2 0x46e0e2811b190e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,28317910084321058956377862563986749229162681122820),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(17,77380661339767182384619572),(22,8437774580403647658882075254358023),(23,10847144912193109417993),(28,84929621543246900267909127),(33,95668787273871),(34,13826056335),(35,972869339471618183),(37,15099961385),(38,58337533764408135539343493),(43,89464347826477860678475781),(56,11274756136),(57,463899901429055517),(58,571691990604855458332577273115799808278545),(59,9887945740058032709636),(61,1022574139377333904683198504998),(64,761166618121920564),(65,4462669916623847844076646281920645),(66,1335320),(67,389300641935207681905832873525591345864708),(68,1477237857751212049),(69,1153027618216861757),(73,56628540252201),(76,92915846938711),(78,1720444882482896927),(79,118761684983879),(81,62870046294216368882516103),(85,10404224882845128286229),(87,38387748596224124007227423),(88,999917328601890950),(91,15089733919008555704326),(97,12101532543345400029209),(103,15717068780756244143063044),(106,572019281995726896),(107,77077323003654061233012889),(119,14647106643980540108804),(124,155996766666115920032627212292),(125,8377088302537625830236600247443526),(135,8255275112),(138,77380661164101506740494489),(141,262472607214889255530618150937),(142,9408920465210451878057),(145,572002237015105556),(146,7584096350),(148,29319919406307579768733728),(158,25703694449),(159,36059163474342033440765002573530923145),(160,4501491973534769365021),(163,65287897906426778783719557),(168,53332622835732),(172,1753254225954763819422961832527388271059811970501207703556),(174,8191345248066774179987),(176,4503234731599910820776388678795406),(177,544759509646406076895413289100),(181,1531254663188652057),(183,20737351700),(184,4169401045560502714385),(185,66497856775238581711151237),(187,1012738319646873103254794985476),(189,84628312538155611974737940),(190,118761685434515),(191,128104446951526),(192,7181353014),(193,1153027619761283232),(194,9445881489759759950000),(198,208930027216973),(200,89464347867010257324916761),(201,12282282047),(202,11437553313092724842521),(219,31133049881308641494245398),(221,11806208971939439157265),(222,711654512695975969),(224,160950945523554994068343930897),(238,26296719413553269683142687),(250,1842008535035191302),(251,208914457567285),(252,25502408817),(253,7969754636150751002757),(254,1391668913397735465),(255,3984965150913935892488),(264,10773132750418941878276),(266,1067480666848174246),(275,62126769250321),(276,92369177813049),(278,100616656593031),(279,95668787273862),(280,100067236438150),(282,4686004481607575781417),(284,34156176199688194714189870),(285,1491011),(289,38386604798998067085041681),(290,77380661294708645384437919),(295,71946574803406483418787755334601711624),(296,572019281996030039),(298,1013430327178879111),(306,2292179711696147481845634343305264),(308,30240126869529),(310,8188166226),(311,77379554463065167451660447),(312,4169459615997909925924),(313,6912925737),(314,314470925933343350887830331423),(315,4685864838679824318495),(316,102266259734690),(319,314473646385412920765866827801),(320,14020966683637904154656),(326,9445746381770133381279),(327,6383316631413488566420),(331,7748766872050519959116362566647870),(332,3300651863796167059305211869282711465090924548),(333,886458763716739079472035536943),(334,1477237858891931665),(337,93696104703966975552249871),(342,128452426897000134244352014),(343,9445818463007429484711),(344,860289795288826018),(347,77077322859516880642875542),(348,824253300681728153),(350,9445818460805654773935),(355,14966202465),(358,84628386293605060153909270),(364,18610368442077862137924355328336510980),(365,277330607695589446404865884176),(373,869296994543485073),(380,69826572509281),(381,215420307399721715249061240852),(382,77379554490087315038904480),(383,999917328065290399),(387,4694467495181492590953491597641408737154637846),(389,4685932415216370892853),(390,180333933559878),(397,441383553364992020),(402,5903665252851260727429),(404,8376927353406708660923319938703415),(405,11437260579666835849238),(409,819741999438700567),(413,124826276857168573564903465),(416,6752283041383941660822),(427,1540300897387995167),(430,93696104726487173115076646),(431,1992487067235100303366),(433,544751652698575308123723169932),(434,9445602253386978418845),(435,77380661308229888955900061),(437,15089914069593136472110),(440,53332622852176),(446,419245489656327940694835022077740082954246),(449,972865490711117959),(453,89464347826477860678565913),(454,12685009052),(459,14905446628856175190060),(472,25501900859),(474,869299742987010207),(482,193520556580881),(484,1148522919883980959),(486,9445881505702342918306),(488,549700692145365843807275499662),(489,9445881515598618747049),(490,1400676114799976489),(491,1720444882952839230),(494,572010484829044801),(495,1148524019731210402),(498,1585336894333050960),(501,1585336895406874711),(502,1720444884228038718),(503,572019281996005463),(504,4503227301542266204636248473313425),(510,80273342496835),(512,1261037035473543190),(514,896305396087570564),(516,572004986733994039),(521,12618036870511105556559),(522,31133049957871486172020743),(523,6916593860130362618856494126784550),(524,13826056326),(528,5903647236803349586055),(532,77378373691277921869865113),(533,869299743725289634),(534,15053020595190753755202),(536,923326993851793540),(538,1616862092798517313),(539,932334193106534532),(541,633902075796053850299458576560),(542,986377388634980484),(543,7969714099905612619911),(544,1878034033720860713),(546,8458576925428889382717738914480132),(547,972895727683551366),(549,4169450606596276330516),(553,108210962451103602149441615),(554,13577312602189103489072),(555,7261414632850921311462992053370946),(557,4685981958660562739208),(560,1144000075715223573),(569,999917878962143431),(574,123314603042287727034376258),(578,115154538258862062625939497),(583,122407871739043814562168848),(598,11363568181163262910505),(600,436900846404632596),(603,548888),(608,123709958054086),(611,12618009843414641926169),(625,186923352809492),(626,9445818460804647592017),(627,1878052727767580698),(633,15034196124),(635,1013428126947205273),(647,519972560624373214338937947006833887903775),(651,2150173131189928875084353894891550),(652,981897982156013608),(668,202867143934055),(669,96717644530288698027540505),(678,549700691997814409215735939206),(687,77380144799411770892746909),(696,77380624486822979772481710),(697,195720653897764),(718,12214788183),(720,8301791526421677801502),(721,1860051524471373874),(723,4685981958109330333749),(724,8892199938872273272989),(727,314470925933212750347397169200),(728,2150098843603716468584700197396484),(734,180324604911641),(737,279808000370424893023302664236),(739,11437553318590417379350),(740,7084265880767993774144),(743,69825297309751),(744,60819442221794565827494510461289087014),(747,131957436039345),(748,139654017433774),(750,572019281593294868),(751,1013431426018943123),(753,1823994134646661126),(760,65289927286971164978757780),(761,15975623494759893843988),(762,62128916996121),(764,391848905400557599),(778,15790962431127678763058),(785,84626873656075871068520467),(794,4259615214973086965939501976721855834537443372),(798,140202833797318),(802,14093884496543895789647),(805,1720444884026638398),(806,15975132591953740505093),(808,9482774990553374711958),(824,84626873593024926529536017),(825,1144031963700273247),(826,257511175429789354467665453088),(827,1769950938648330244),(828,1787965337157812228),(829,35737685008404),(830,262462633392378466706752110620),(831,1823994134176776196),(832,1842008532686258180),(833,9924825742699498405954),(834,1878034033720860692),(835,22885122161),(836,925732),(837,22885007420),(838,9445746397715199426713),(839,1769972931565568044),(840,6912983127),(841,14315015698960621871108),(842,14905446628856175239223),(843,8264857501485405077600),(844,1540298698364862486),(845,8783169755489673232302543932399657),(848,93696104730988573517619222),(850,3514649),(851,3547417),(853,3318043),(854,3416349),(855,3800421121490954739741),(856,3547421),(858,108203214782563847118708774),(859,3514655),(860,3547423),(863,3252517),(865,7584096326),(867,3350823),(870,62129319895120),(871,3481897),(872,257515709270547788052012777480),(873,3547433),(874,14352044320389790793794),(875,14499618272979467206722),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,1842030525603495980),(880,15385134061506068627506),(881,59489240650539215899052608955766726694),(883,62128917020704),(886,257515708754034441591753744392),(887,32988905898004),(890,3547445),(891,3984960621472899309609),(893,3449143),(896,3547447),(897,13826056329),(898,6198813158030546354216),(899,140202632290494),(900,31435871591490262256656404),(901,144295676237479092629783422816950273032236),(904,7969961814377993674887),(905,693275740517221665478040297489),(908,2785367),(910,3547457),(911,633902074024670957282156314648),(914,64986478175819657991348356),(915,7261394823392441142168785078640663),(916,2941257),(918,15532708014095745040434),(919,756685010740740136),(920,14610298737421724516418),(921,864771401797632064),(922,1143994578694602878),(923,1080944183911415920),(924,963850593599782998),(926,195720653897831),(927,572004985794371615),(929,972895729294311577),(931,369330907263705117),(933,1153061707239137455),(935,571992890495377446),(937,25502253160),(938,2555846082366163931527589801771038),(939,80273342496870),(940,26297162094878091974615047),(945,23690428529),(946,684627416702812184),(949,4503148070054836992469201363058833),(950,3449189),(951,45083533844509),(954,3837386685926659637256),(956,3449191),(957,3481959),(960,14462751817976295047214),(961,1008886589873487968),(965,9445602249538486378641),(966,3481969),(967,80273342496820),(970,15237560108916392214578),(971,534855084039688349279874744374),(972,1387141124581662756),(973,18112881600840249774432609724950421508),(974,1477237858892062737),(975,7896030706402270937174),(976,314470925970277389025893597192),(977,15385052964824119943209),(979,209464549187678),(980,419245489656327940694835022079388746301444),(985,3137877),(986,13208364209916567371863),(995,1337628469937061924),(1000,1585320400987086873),(1001,62126769479721),(1005,89464347867014655639887880),(1010,77380144799411771630887057),(1016,13208440776058102145091),(1017,9408924973208125710498),(1022,1603338648525545477),(1026,119860794851527),(1031,1612358493171146822),(1032,572004985190408223),(1037,864770297587638281),(1040,1153027619291398205),(1041,208915397484621),(1046,118761685704857),(1047,711649014467035166),(1052,32702415020820246538978403044664498968936233091076),(1055,202317723344913),(1057,130870573697649219320668185),(1059,12617964804669589348377),(1060,84628386293598462681464849),(1061,92362802372633),(1062,1585329197751148561),(1063,999917878962143366),(1064,7895895594564756512854),(1065,1148550411701723343),(1067,572019281995890755),(1069,2150098843603716459575852614696964),(1070,7261894955399589720454443146010656),(1071,8855419053362740609158),(1072,1148518521837469846),(1073,4501442438887274643485),(1074,47152276415555693814554656),(1075,77379812613877415105822880),(1076,29318849472631106447867921),(1081,15237479035876493942822),(1086,96718234826099057001693225),(1092,53331682893849),(1097,15089828501747556081668),(1101,1085491217536589974),(1102,5839052852),(1107,14905541226988472623148),(1111,131949919068212),(1116,3416151),(1120,10469515325),(1122,6752265019837868179496),(1124,38386863152497589892866070),(1125,14429905049),(1126,77380144857966263972266129),(1127,824242854582845492),(1128,27985281084),(1130,9445881489758954578080),(1132,77378373745326065200660625),(1136,108203399286036679835312166),(1141,945894393560867997995703713830),(1145,77379554463065167384281233),(1149,96716463925153882997776413),(1151,108203214755541699262930991),(1153,1540287703718486098),(1154,113260906135695),(1155,2892057),(1156,29319919365771333220900886),(1157,1720444884563509310),(1158,1720444882952577055),(1159,1540295950055694358),(1160,1878034033720860708),(1161,1148524020670759074),(1162,369325959327137821),(1163,3416421),(1164,7969817686545936883848),(1165,1387141674270367769),(1166,1148536666665377990),(1167,3383639),(1168,9408708725652643831860),(1169,186922815430681),(1170,3383607),(1171,153521491862174761383691993096),(1172,2393477854722759352341153754300436),(1173,391843957463990301),(1174,1720444883153903647),(1175,3416445),(1176,508960089374687264),(1177,77077212197062438848536726),(1178,549498534677430304),(1179,84628017358724685541613588),(1180,23689633797),(1181,4685864838678213533721),(1182,106692389477358200485765142),(1183,3984789486886149554208),(1184,11437373174605322559519),(1185,22817726484),(1186,999917878961758361),(1187,3383679),(1188,3137917),(1189,436900846405025812),(1190,689133764974657566),(1191,1540278906014588959),(1192,3121521),(1193,4501514520123631337520),(1194,4501514521223411597392),(1195,93089501971846011145134105),(1196,1085473624411111560),(1197,15053466460350761779266),(1198,7969862721992052097160),(1199,13208400242012188368966),(1200,314472437459624835183314337840),(1201,4685864838679824343071),(1202,140753059455191),(1203,531476438915268628),(1204,3121473),(1205,1477237859295035471),(1206,869283245211238424),(1207,65287639638491247896166430),(1208,2892119),(1209,3137889),(1210,71946858757142748189193566066825379881),(1211,3800281511002621902856),(1212,15680241429891399680048),(1213,1153061706769375391),(1214,195735887609892),(1215,12618104424505515892767),(1216,2548021),(1217,1148518521434792086),(1218,27985248292),(1219,140200014766230),(1220,3416405),(1221,228704928907344),(1222,3579091736498750619668),(1223,35666890770368059538980896),(1224,3514721),(1225,1787965339506745350),(1226,1445708813008764960),(1227,115759001155155279460483110),(1228,13208400243661388660815),(1229,1400676112652476457),(1230,3449173),(1231,1013428677843869846),(1232,12282150975),(1233,14093884496543291547703),(1234,3137857),(1235,65287639638491245748404252),(1236,1477242807097417808),(1237,115154538245347964873359430),(1238,160949132097932082328365162518),(1239,68623504908040331697782761135473369097),(1240,869296994543542434),(1241,9408699757490346573864),(1242,314473646385435442613838397520),(1243,13171484234767120597040),(1244,262470492037476332793191841836),(1245,118209782292615),(1246,9445881489758954447001),(1247,9408852893621573304462),(1248,3911083585281550499844),(1249,1148536666664984729),(1250,6198831172421740118044),(1251,3416373),(1252,2793781),(1253,3025518258807913086996),(1254,2924885),(1255,1711427239008501780),(1256,468428242819514388),(1257,140202632290463),(1258,855784546259771542),(1259,140754602672239),(1260,113260906021007),(1261,1013428677843796105),(1262,53331682918420),(1263,3514709),(1264,725163659089150004),(1265,7895931627206777421888),(1266,1477273042123391001),(1267,725163659088871452),(1268,1153027620231053345),(1269,767558491468895913001538101270),(1270,3383655),(1271,2941285),(1272,4686004472810677190688),(1273,463909248217554985),(1274,77380661164111952100982929),(1275,77380661308242536426627225),(1276,38387748713333109763326000),(1277,139654017376430),(1278,9445818439365110866080),(1279,10939973686),(1280,2393485284176568275008929151631392),(1281,3121461),(1282,4501257784704677158937),(1283,3121509),(1284,20737638460),(1285,4501275800752655466516),(1286,38385793119740826197835814),(1287,77077876437487723801206937),(1288,4685765762786892644384),(1289,38386973693346595209527327),(1290,7969754636151019479173),(1291,2109531549725444889065969911332881),(1292,4501275800752655581220),(1293,11363568181163262910484),(1294,711652310518341665),(1295,572010484828651540),(1296,3137879),(1297,8296352310013454361379438493581316),(1298,96718751334929821528752159),(1299,96718751479049957943935007),(1300,3449161),(1301,2892105),(1302,3837359660480604667912),(1303,7121294490099111927953),(1304,38386973693346595008200735),(1305,83572547723273),(1306,22817251353),(1307,229255154516004),(1308,111527244034444843116969992),(1309,27985395772),(1310,23690428476),(1311,549492486222348320),(1312,11363464596172743024676),(1313,572010484829044756),(1314,1612349146650828841),(1315,2793801),(1316,35667111987164711735435305),(1317,93696104730989123407880230),(1318,93696104744503220824875046),(1319,1720444884026662999),(1320,195719982391337),(1321,38387896309796550079922208),(1322,1603468391569227796),(1323,27985281128),(1324,210562987049040),(1325,572010484359159839),(1326,96718234826099056733233193),(1327,3514711),(1328,554662425497783813180622635062),(1329,89464347826480609927438374),(1330,10920981434131632431142),(1331,19647332217233583619997728),(1332,186922480082973),(1333,257522661221199874524786794518),(1334,486442091439161376),(1335,195719646847017),(1336,77380144655275139454468253),(1337,2576128490155799620174094440783916),(1338,29319919406308679548862496),(1339,1540282755446259767),(1340,77077249176143169047486504),(1341,732891939128536614101445804057),(1342,4685909879624235917343),(1343,193521630584864),(1344,549492487161872416),(1345,9445818464106941382829),(1346,4685909891720340357152),(1347,38386604821516065691836447),(1348,84628017358716988960219143),(1349,9445818464106941382860),(1350,19608222563468233711216601605433770006),(1351,1711434936193916973),(1352,3514697),(1353,9445602257235269116061),(1355,10470227989),(1356,3121493),(1357,3121172),(1358,508963939074613277),(1359,208930026782740),(1360,2531348),(1361,4362510361),(1362,486445939864076308),(1363,9445602264933595340957),(1364,22817447961),(1365,9445746396615687774361),(1366,32989107363860),(1367,11363446580124630458388),(1368,15347943288499343622152),(1369,25502367857),(1370,67077793267732),(1371,1153049062989807768),(1372,9445818439364976550033),(1373,4685981958111276548134),(1374,7932964725840985636894),(1375,17613609734229285804612571495567343620),(1376,11363487114170879877149),(1377,9445818460804647608401),(1378,12101573072442370629639),(1379,11363446580124630491177),(1380,118761684983831),(1381,1711434936193818669),(1382,1013430327178879126),(1383,79171347423284),(1384,11275149364),(1385,269902967459890680502558244892),(1386,35666890738840112227147798),(1387,1080947480969355317),(1388,17614360255192095367082413535133007911),(1389,1148538315932745878),(1390,1387138925356941337),(1391,62871263824369476659413128),(1392,468427692929449992),(1393,30789882757149),(1394,2150190453584585897409895756611588),(1395,105564390883353),(1396,8892344075504718643407),(1397,14093884491596093440062),(1398,4685765758938131988509),(1399,67077457723412),(1400,140202833617055),(1401,72544367720448565267652762),(1402,11437373169657520111635),(1403,1477237857079992325),(1404,1477242807164608520),(1405,3416124),(1406,34156213156237183216386080),(1407,34156139369260888378179616),(1408,468427692929761312),(1409,3025536274856025694228),(1410,122060287959063),(1411,2531609),(1412,11437373172956122243091),(1413,96716463925153882192470033),(1414,100059920670745),(1415,105565330546713),(1416,93089686439286747636670484),(1417,4685720721840937361433),(1418,3481929),(1419,72845455256526777146785932),(1420,71333560125763489279221905),(1421,12138209819673881640968),(1422,22079488020),(1423,10957834387133827555369),(1424,92368640614409),(1425,1720444882952634419),(1426,2793753),(1427,2109509262572796326225276819390472),(1428,1153061708312879287),(1429,1157531218381619240),(1430,15975132598552018321433),(1431,3025518247261363159060),(1432,5172566635172039003110537475465241),(1433,11843061914494528831496),(1434,4169428084752600719442),(1435,3416155),(1436,12618104419006816870422),(1438,12618104421206980812825),(1439,92369177747511),(1440,62870636653085369849487502),(1442,229251932921885),(1443,9371909852130196578344),(1444,1927573629621936148),(1446,1080947483116970008),(1447,7896071247040891789365),(1448,62870046267194771252543621),(1449,11437445230550093045801),(1450,972865490711134229),(1451,7969709598505209872532),(1452,106115154411670),(1453,193521630584926),(1454,572008835561209876),(1455,35737685008413),(1457,4501442454829589061661),(1458,572019281995743280),(1459,6912925718),(1460,228706002673696),(1461,196819494297638),(1462,62129319714869),(1463,14610298723676822274079),(1464,25502294076),(1465,508951841896570909),(1466,4169401057654526443549),(1467,3416146),(1468,2891858),(1470,864776894657568821),(1471,314463067140644518311135330335),(1472,226506375299142),(1473,140200014766233),(1474,999917878961954969),(1475,549492487161913373),(1476,4353868498393568108569),(1477,963862685005815845),(1478,38387564223371075929227312),(1479,140753059455129),(1480,1153061708313141463),(1481,8187953212),(1482,7248429116),(1484,463901001746087977),(1485,104465886863513),(1486,252219172996694036),(1487,252219172996677640),(1488,436879952126877704),(1489,7121298999746992775313),(1490,67076048257044),(1491,67076048199709),(1492,123709487833241),(1493,314470321470415540720478142508),(1494,725163654659670032),(1495,89464679867871187450511385),(1496,13356163207),(1497,999917877820309556),(1498,77378373745327714468077713),(1499,6235715655576512020613),(1500,3137893),(1501,77380144655277888233537695),(1502,1153061707239137463),(1503,3137895),(1504,108202919607636518030991401),(1505,1153027620231028896),(1506,633897844481704544924962390160),(1507,187473712513032),(1508,7969817686545936883860),(1509,7986667572),(1510,38387564200834382403084296),(1511,196271013724220),(1512,1013431976714576025),(1513,8892344059559316570269),(1514,572004985458630681),(1515,1013430327178879174),(1516,972895730301067411),(1517,57181181984804),(1518,9408924951217222000800),(1519,77379554359460933263442077),(1520,869298643609600157),(1521,69824491782164),(1522,1153061707440439455),(1523,21103786607845173499510295188161822761),(1524,1540278906819895303),(1525,486445940937900040),(1526,14647012062339038109700),(1527,631416522539732422639724716072),(1528,69824827285535),(1529,11363446580124630286341),(1530,1720444884563640382),(1531,1337625717869289513),(1532,7969961814378463568008),(1533,972895730301067417),(1534,59380272168980),(1535,4353823459647709954068),(1536,56630687481876),(1537,57180108226568),(1538,14027382918),(1540,2785379),(1541,77380144799408473029337248),(1542,549498533670461469),(1543,77378373722804218773110941),(1544,28790374420),(1545,4501473982225467121693),(1546,77379554359460933129224351),(1547,7248609362),(1548,77380144799411771631329440),(1549,77379554463065167451390111),(1551,1144014369366417449),(1552,77380144799408472357863581),(1553,77379554476576516559077533),(1554,38387896242220013063675951),(1555,1000352269719158943043713048608),(1556,233100022153245),(1557,20737310740),(1558,1860087258330939479),(1559,3481957),(1560,972865490711134341),(1561,140200686108767),(1562,855787295844065437),(1564,9408663684156731105303),(1565,14362132563),(1566,1080981565830127687),(1567,1153061705091522735),(1568,57180443770888),(1569,77380144848943669407244448),(1570,633902378027301561432032952454),(1571,16040517807),(1572,96718234826097957221507104),(1573,13208400242012188368934),(1574,508963939074711605),(1575,631422266376334270451305169053),(1576,100615380787239),(1577,1080943079768596521),(1578,132506722246872),(1579,84628017358724686145593364),(1580,8191178623676855869590),(1581,9445602261084432236694),(1582,9445746396616225054880),(1583,3023129),(1584,1612358493171146839),(1585,25502408764),(1586,16106987561),(1587,16108036137),(1588,140753596252201),(1589,210562987048992),(1590,1085473625552068770),(1592,106115154305174),(1593,572016532814282784),(1594,869299739899117598),(1596,4685909895567288565780),(1598,62870636594536924620849285),(1600,7261830582517546880682897036345350),(1601,77077913344508114605703313),(1602,1585329197751574560),(1603,983009018435187404163063734297),(1604,10330428905398617710614),(1605,12618104419006816657427),(1606,767558489956262898957153460249),(1607,4686004479957905686560),(1608,58337681405932862709162129),(1609,11437233557518913232918),(1610,767558489734897463724165423142),(1611,1540287703248216083),(1612,2109509262572796317218077564633096),(1613,27985248333),(1614,108203214755541699262603271),(1617,10330469446041131450385),(1618,93698798207825464135139366),(1619,195720318353511),(1621,11806488200064876871712),(1622,11806208973589243494431),(1623,77380661294719090073788573),(1624,7121262964898364047376),(1625,9371815281487770419216),(1627,1148550411030372511),(1628,14905446628855839596585),(1630,468427693869367304),(1631,2785371),(1632,17282053194344027993389681465626984456),(1633,1153061707239055519),(1635,572013784035156033),(1636,31435023041251325067313160),(1637,1013429776952729733),(1638,463918594066161684),(1640,209464213700706),(1641,869283249036984348),(1642,59487456041162078251922754660907933734),(1643,1153027619290603581),(1644,1400689309610598431),(1645,4686004472810878517280),(1646,572010485298724896),(1647,572010483016794143),(1648,3456776133339973017135969551281424523145158662),(1649,9445881505701604638879),(1650,122408425186410819356295234),(1651,119688342092277903713206338),(1652,4026949652),(1653,14093884496544365264951),(1654,12581228962302216781874),(1655,1481737610027728928),(1656,1612345297286389801),(1657,140202162446495),(1658,8302030241950336262196),(1659,111225344855152482161532969),(1661,279803768797861706863353208852),(1662,3416177),(1663,229255423000674),(1665,2393485284176568275008928950255638),(1666,279807093712985205292776423456),(1667,25502253147),(1669,25502916716),(1670,15237870862240094011502),(1671,1153061708447334606),(1672,756690509506084885),(1673,981897982156128310),(1674,38387896309803697107091488),(1675,1720444884563640414),(1676,886403455692537632954362814505),(1677,819740897712709653),(1678,119860593524838),(1679,7895918079571503816727),(1680,12987985065750416711712),(1681,195720049868877),(1682,9371914347487110922366),(1684,3416141),(1685,93695551342177711003418671),(1686,767558491468895913001336619015),(1687,28317776302989068642133190450579977017154502541316),(1688,93697322468302865973043250),(1689,85768752504853),(1690,1148538315999994054),(1691,22817218565),(1692,1711434935858372661),(1693,16040648838),(1694,4685981960860727042128),(1695,557139212270719285252192338054),(1696,436879952126877718),(1697,127558449897625),(1698,1783520567308533806),(1699,6198822165229935296552),(1700,1585320400517308441),(1701,35666890770368059538669590),(1702,500914421643819640010504582637496452988972),(1703,59380607713300),(1705,25703735356),(1706,4686004471159463518237),(1707,1153061707239186566),(1708,77378373722804218773086353),(1709,100616857968790),(1710,104465886986408),(1711,56630352052244),(1712,7969714102104837202053),(1713,140203907678424),(1714,9445881502955711504567),(1715,9408708776785840767129),(1716,1032474032618992192763525079086),(1717,3416084),(1719,2150175607069896720337864199553028),(1720,3837359660479732252697),(1721,67103020796430335752716433),(1722,13245334269154263154750),(1724,111225344864159681416273961),(1725,13577312605488510992461),(1726,9445881516150320652447),(1727,3579060208550902226973),(1728,10470203527),(1729,11363464596172608782365),(1730,7969862721992052097172),(1731,9445881514501254660255),(1732,208915732537373),(1734,1540287703248683030),(1735,118761685901462),(1736,1013416029299327124),(1737,2474746155116483258299711521964052),(1738,869283245211238428),(1741,11363464597822077575188),(1742,89464347867014655371411473),(1744,7969862720892540469396),(1745,1585320401457127455),(1746,1585320401456848921),(1748,27984928821),(1749,1720444882952658999),(1750,233653200797704),(1751,140203303641304),(1752,119860593524788),(1753,197367035142169),(1754,126035018231857714196570165),(1755,572010483352510495),(1756,767561212105392368128467787817),(1757,122060287959175),(1758,140753663361193),(1759,96717644530285399425548319),(1760,208915396993069),(1761,77379554490089514531528857),(1762,3023169),(1763,8302034750497363517593),(1764,16108085391),(1765,14093884482798926438455),(1766,6715398562085380235401),(1767,1720444884228038750),(1768,11363487116369903132692),(1769,756683909819277361),(1770,89464347826477860678582289),(1771,11363464596172743024681),(1772,463922444504449046),(1773,132506252402857),(1774,4169432588350617026568),(1775,28992069692),(1776,9371765736939972976680),(1777,65289927183388373549236359),(1778,8892199938872273248409),(1779,79171683098705),(1780,14094316844858177626215),(1781,123314344702294604793872450),(1782,981897982155816976),(1783,311992928795602618697113722910),(1784,84626873538978432130621448),(1785,92362802389045),(1786,711652309847171095),(1787,9371765728147973546037),(1788,140200686051478),(1789,20737564732),(1790,13577312602188096593959),(1791,119687567058781688916320283),(1792,20737679420),(1793,208915397091373),(1794,93696436884972440863948831),(1795,633902075796053837104043917486),(1796,16107503721),(1797,86871619387413),(1798,92363339276341),(1799,262463237744553761983627837444),(1800,108203214755541699262726151),(1802,571992890495377456),(1803,262470492037476332792856092678),(1804,7969754636150751019153),(1806,13577312605488242499632),(1807,7969754636150751019143),(1809,3137618),(1810,1540287703248429078),(1811,3137623),(1812,8892375571561427640456),(1813,1477237858892439631),(1814,59488916131983744046680402108340305943),(1815,77380661308242536427020448),(1816,999917878961954963),(1817,14020912637693596704804),(1818,77379554481079565961142425),(1819,47832514338845),(1820,123155503644693),(1821,119687567288493311217205314),(1823,11437373172956055117849),(1824,702645111599407137),(1825,195720049909796),(1826,140203706032318),(1827,89464347826480609927438344),(1828,69825498636343),(1829,193520556679200),(1830,972865490711109768),(1831,34894767854672817187228721417342538835635474980908),(1832,633902377990552192320443506838),(1833,96718751334929821461717024),(1834,140203706032311),(1835,314470925933212750347397169193),(1836,131951596797973),(1837,7969754636150751002769),(1838,8264848494286016135264),(1839,118210788794518),(1840,15100870713),(1842,1013398437381013534),(1843,4381493223491685054086858595696774),(1844,9408852893622244491421),(1845,186921070796837),(1846,1013398437112578076),(1847,860288145685758111),(1848,132506252026009),(1849,11363487114170745634861),(1850,1153061707239325911),(1851,140202833805527),(1852,77378373754328316653076637),(1853,1013398437112283152),(1854,1067410292868694024),(1855,111225344837137533896097839),(1856,1842008533156143110),(1857,46246947236024008235532309),(1859,118210453495967),(1860,262463237744585288282276012038),(1861,17114603735),(1862,945851479941213921694813511790),(1864,77378373722800370482389145),(1865,1013396238090027156),(1866,8302007711304795758740),(1867,53332622852128),(1868,53332622893088),(1869,999917878962168015),(1870,131948912238614),(1871,141295700721728),(1872,4501442454829589069853),(1873,13577312605487772336169),(1874,140203907547305),(1875,100067437764742),(1876,824253300681728150),(1877,1657386792661680169),(1878,77379554359468629844836509),(1879,400191671721587104591185749866147811090437),(1880,1148540514956050484),(1884,2150170653798176453410861072367660),(1885,1585320400987365407),(1886,1148518520561909790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3372109c27310d5 0x11246d842c38a06 0x209a19bc4e908ca 0x274441838f1736) (w 0x186431689a30c92 0x3540458b64813b 0x18e44a483ec8117 0xfec1fc8369071e)) (q (w 0x18b42d6808b0582 0x356620888a8117 0x17c23b8ba915a2 0x39c4435849d0f96) (w 0x23046a98daa878f 0x18e6139888e88cb 0xf1c60d89499116 0x76426e8e7110d6))) (q (q (w 0x3a5405a8ab4878f 0x129426e85cf1106 0x27dc27c88970c5a 0xf1c44a81d90d1a) (w 0x173e5d4888b09ba 0x225431685ad04d9 0x2ea444584a5078e 0x13b44608264952b)) (q (w 0xe3c4428db105a2 0x194c5f28af108ce 0x14a42ae84490b5a 0x173c23b8a95112e) (w 0x2244040886b1cc2 0x160c1e3889503b2 0x2ea444584dd0c56 0x173e468878884cb)))) (q (q (q (w 0x2a5624c84931b61 0x20e21984ef0105 0x224455ac5910101 0xa40f7814e9677) (w 0xb0416a82610f96 0xafc04a4b4380da 0x2d2e26e8dae857f 0x2d8630b8d751489)) (q (w 0xb44441819313f1 0x10d46258217043e 0x22542c28d43110a 0x185c26e862b0cd2) (w 0x974100827093f3 0x27e4435806d1686 0x161421a8c4b042e 0x19a444a88af0b5a))) (q (q (w 0x2d2c44b86170c56 0x223c6a1888509ba 0x6bc660888e84e3 0xe642c182cf00be) (w 0x34c0418cf493f3 0x940534083800a 0x1a424e8b43829e 0x21ac16787cb03de)) (q (w 0x2d2e16084dd1ce2 0x1eac5bdc76d194d 0x2854460863f172f 0x21ac3e581ef111e) (w 0x22542d682d105aa 0x9c42c184dd1696 0x34c4608d4e9697 0x1b42cd4be5816a))))) (q (q (q (q (w 0x2f942ed84dd029e 0x2f9613885830b5a 0x1f2c46085cf107d 0x2f942e7c1ef03ca) (w 0x34ec5d94be58b5a 0xc26e865304e6 0x223c738886b0cd2 0x30761d08a10980f)) (q (w 0x154c4608c07112e 0x39c4730819f03ca 0x225433483c7104e 0x23045084c3797ca) (w 0x12443e58083035e 0x398426e868d0fca 0xf1c41383a11ce2 0x35844604c6f8cd2))) (q (q (w 0x1c7458583e10f96 0x31bc27c86490f7e 0x137431683a10c2e 0x209c7388e6110d6) (w 0x31be4478669078e 0x148c63bc2731115 0x225c603cc0718f7 0x21ac4478c3718de)) (q (w 0x2d2c5f288951ce2 0x39c4603886a9697 0x21c3e54be5911e 0x1bfc04a86b716a2) (w 0x11341958c131886 0x87c1d58809089e 0x148444180831b62 0xc44888870e86)))) (q (q (q (w 0x3641388583002e 0x13742a089e11862 0x22143368265104e 0x15947388e6110d6) (w 0x2f9444b862d111e 0x13a419b84f91696 0x223c63b8c0b109e 0x19b40018e7110d6)) (q (w 0x15045a589e1110a 0x129460b408389ba 0x34d408f444f9116 0x285444b84f5023a) (w 0x223c2cd8c050116 0xc002868d0892 0x15044f08c3104e2 0x2214336826509ba))) (q (q (w 0x47604188951696 0x16b41388583089d 0x4f609e890c823f 0x225c441844f8c5a) (w 0xcdc08f80d7021a 0x20c44a811d09f2 0x19b46188265104e 0x15045a5888513c2)) (q (w 0x21944f0408389ba 0x35e2a081e5033e 0x1db42b5860f04d9 0x160c3168ab30f56) (w 0x310208ec5ad04e2 0x332c44587cb00be 0x158c28e852308ee 0x47444b865f0aba)))))) (q (q (q (q (q (w 0x160c26e804b01ae 0x35e2d6808304e2 0x222c2918d570c79 0xc448865f0102) (w 0xfb208ec2710b06 0xe6c653811f9772 0x101c4458dc71106 0x221421a880f18c2)) (q (w 0x16b4041858317a2 0x47444b8271111e 0x2d0a2b5c0d710d6 0x122c16087cb03de) (w 0x13e44da8b8d08ee 0x47444b862d0ad6 0x35c435806d111e 0x9c42c184dd0b5a))) (q (q (w 0x223c738821281af 0x307208ec0d7112a 0x20240cf89e106f6 0x36c424b8aab0ac6) (w 0x47444585210a36 0x398404184dd0a82 0x19a41e388271ce2 0x222a08ec0d7112a)) (q (w 0xb3c44182431b8e 0x221420c87cb13f2 0x4745e88ae90fca 0x9c4041800309ba) (w 0x209c7388e6110d6 0x35c44a8669078e 0x156c2f58652823b 0x223c08e889718f6)))) (q (q (q (w 0x2254738866910d6 0x1374138808301ae 0x35e5e286548107 0x21ac5c785830101) (w 0x197c291888b1292 0x21aa08ec891112e 0x224404082438c72 0xf5470242718b06)) (q (w 0x18aa1e3c04b043e 0xf5626e855104e2 0x1c942a8c9db0299 0x22522b5c4dd1ce2) (w 0x20c190856b027a 0x18b429288270aa6 0x36c427784f9023a 0xf5444584e90a42))) (q (q (w 0x220c0868550827b 0x154c1ea888b027a 0x10645ec413d89ba 0x1546388878f07ab) (w 0x52c6c0841909a5 0x20c46784dd0aa2 0x2722a8c8830a42 0x350c44288c11aa6)) (q (w 0x154444584f9023a 0x9c62a8888b04e2 0x223c28d83c71115 0x39c424b886b1b62) (w 0x158c413844f112a 0x27843368c5d04ca 0x15041388465110a 0x4f408e84f909ba))))) (q (q (q (q (w 0x146c02f80d484e3 0x12745688db10f96 0x158c62e8477092e 0x1374738866910d6) (w 0x221206ac1e5027a 0x209c13289a30cda 0x1e944a384f9089e 0x9c406a88951566)) (q (w 0x222a09ec11d0c5a 0x3443c787111286 0x233c749814d016a 0x1eac4ce813d1106) (w 0x79406a88951566 0x18b404184dd04e2 0x22c44740d5823a 0x160c2f4411d8cda))) (q (q (w 0x18fc3d6878d0c56 0x1f2c16a85ad1182 0x22140f781e508ee 0x13745e8855d0ab6) (w 0x278209ec89501aa 0x9962d685410b9e 0x9c63c4860919fd 0x16b416a85e912a6)) (q (w 0xf1e23b8583112a 0x113e32984670945 0x2214227811d112d 0x137431587cb078e) (w 0x2254132868d0892 0x343a08ec13d01aa 0x994346811d0926 0x223a08ec0d5112a)))) (q (q (q (w 0x11dc08e88971a7a 0x18ac2c182650d1a 0x22542d680d509ba 0x4f62338652823b) (w 0x36ec132c1010f1d 0x20c26e83c789a2 0x21ac4478c7701aa 0x99208ec11d1ce2)) (q (w 0x129413642658216 0xf1c445862d0b5a 0x19a444a865f112e 0x137404180d5023a) (w 0x3560688e928107 0x16b42f0827112a9 0x9c60308ba0823b 0x1f2a1e3c613095d))) (q (q (w 0x1de4371444f83ce 0x36cc2bf44658e02 0x36c2233c5650b1e 0x3262251c491092e) (w 0x2a522a8c20b018a 0x154e2ae85630a36 0x23cc2b5c4ef1b61 0x154e0f4855309da)) (q (w 0x302c2af8cf50ab9 0x158c28d84a28b9f 0x146c2b545e18aba 0x7ac60585cf0bc2) (w 0x173e3368b908ad7 0x28922f0ce8b1115 0x46426846398356 0x13346dd8d3a8c7b))))))) (q (q (q (q (q (q (w 0x173e26b85cf0a46 0x209c3e5849d04dd 0x1845cf81a1036a 0x21ac7308809152e) (w 0x1fac3368ddb0ad6 0x34f22b5c4d70106 0x22c0f987cb0916 0x160c2b588950b5a)) (q (w 0x135c315866d111e 0x161c040456b8cda 0x223c109863f9122 0x15ac35bc88b0427) (w 0x1b8e20884228ad7 0x223c2e7863f1115 0x15ae2b588968c7f 0x12ba31fce610c7e))) (q (q (w 0x191c4ce87258c0a 0x2bec31d87b70f56 0xfec1fc8369071e 0x2b3c44447798c5a) (w 0x17fc2d58ca68fcb 0x35c43a08477185e 0x136c3f58a350372 0x22442c380811116)) (q (w 0x223c432c5990c56 0x19ac179863f111a 0x35c45618c8e9113 0x222c26d87eb035a) (w 0x18ac30b85870d22 0x2a4c413888f0a12 0x166417988891012 0x18fc44688450cd6)))) (q (q (q (w 0x209c08384d49113 0x142420387eb1116 0x1b0c2fa808109f2 0x17d64488591024a) (w 0x1d8e316876307d5 0x223444485f51129 0x49444645f58c7e 0x12246b848898c7e)) (q (w 0x209c55c81ad0f96 0x21944048a93189e 0x22341798599108a 0x222c26d87eb0c7e) (w 0x223c2c388910102 0x15f2432cea50cc2 0x1dc43bb89df0e4a 0x8546538a57042e))) (q (q (w 0x17f42ff85bf0b56 0x151a10ac5650b0e 0x1c8c3ae8427025e 0x4ac67784268bfb) (w 0x17f44c484b9025a 0x136c3f5821508ee 0x223c2c380811116 0x22542cc82f31d4a)) (q (w 0x18fc44688911112 0x614118412b8cc2 0x964627874b007e 0x20242cc82f312b2) (w 0x261451a88950402 0x161c422898919fa 0x8042b745fd8cc2 0x25643a5cc2f0e4b))))) (q (q (q (q (w 0x12e444a87411113 0x13c097812d14fe 0x17f4391875d084e 0x15942c3812b09f2) (w 0x39d2096c63f111a 0x222c09687eb09b6 0x4ac27c88910102 0x4ae44786610b0e)) (q (w 0x4ac24388651129 0x18fc44685f5112e 0x174c01d80948257 0xa4c2fd80a5014e) (w 0xfe448983c1052a 0xbdc0f689bd07f6 0x4be1c68d5c825b 0xef42facd5907ea))) (q (q (w 0xbdc0968b3f1106 0x211423b84890f96 0x17f6330863f111a 0xef433082f70be9) (w 0x2f842ea8b288beb 0xfd40978661108a 0x3572097c3bd0cc2 0x220c1de812f05c6)) (q (w 0x2a44044412f967e 0x2914096877d0f96 0x219642285bf0bd6 0x233e2a38a2b0111) (w 0x202424d81a70f96 0xf042dd84290bf6 0x195427c8eb11226 0x209c3f988650ca6)))) (q (q (q (w 0x18ac3a189c31106 0x4bc139888b09b6 0x2114568888f0bfa 0x1984435863f111a) (w 0xb1e1638652825f 0x1a24087823d12a5 0x43e2d684870b2e 0x19845de423d90d6)) (q (w 0x1a2608788948bfb 0x21ac31f888d025e 0x192c0cf8c6a825f 0x209c17685090ef2) (w 0x21141c783bb0856 0x26d63028b7892ab 0x20224edcc8f0a92 0x276c0cf81a714e2))) (q (q (w 0x35724f0c8450a12 0x311c087889512aa 0x225c435863f111a 0x1de24aac5bf025e) (w 0x2d841d5882703ae 0x18ac44a85ed111e 0x392444584db047a 0x16fc4aa8883167e)) (q (w 0x4bc44b862d10d6 0x111211ec63f111a 0x1eec3fe82410c8a 0x245c4c286e11522) (w 0x1ddc3be877b0646 0x163c30b8a4516c2 0x10422343238aca 0x17b6083895d09a6)))))) (q (q (q (q (q (w 0x12bc3fe82410889 0x262448b89851452 0x209c49687b70f72 0x220c19185cb0bda) (w 0x18b444884db0e86 0x18fc446812f112e 0x223c2b2886b0b1e 0x1f2c17b85fa8483)) (q (w 0x31cc23b84890b56 0xc8e28481ad197a 0xc8c2f6ce87104d 0x1fac59f80611106) (w 0x8f408788950482 0x4bc44b863f111a 0x8f6435888f0b1e 0x1a42120c7290b01))) (q (q (w 0x4bc44b85818a06 0x2234447823d1116 0x1e2c413412f8c7e 0x1a2211ec7cb035a) (w 0x4ac435812f0cd6 0x329a095c63f111a 0x12c2097c5ad0b0a 0x175c1fa463f894a)) (q (w 0x27d43e545d78caa 0x20240cf81b10712 0x220c07a8d7f1a96 0xf0c48983bd104e) (w 0x342c2eb4389908a 0x195c2df8471090a 0x20443583890caa 0x24842d68585094a)))) (q (q (q (w 0x18742ed86611122 0x6e431f4471911e 0x16163f58809152e 0x2e241c48aa7104d) (w 0xe2625287eb0b0a 0x16160758c391105 0xfe423881eb1119 0x19542ea82b3112a)) (q (w 0x2232238c6610782 0x11c45f086610712 0x1f2a1c4c88b108a 0x21ac4fa88270ce2) (w 0xe2473481eb06ce 0x4ac48787510d4e 0x21142388be10cc2 0xf6444587eb0b0a))) (q (q (w 0x10b458486808713 0x154464d8925043a 0x164c34f869d124e 0x22540d4867100b6) (w 0x143443582c10f96 0x2f7c5da8c6d0a26 0xe3c1db88271cd2 0x195c657888d1106)) (q (w 0xe2427c8921177a 0x221c3f585851796 0x198409583d91122 0x2114445847117c2) (w 0x3d43108d4a8713 0xef441388830362 0xfdc49087cb0786 0x20c0f1888d13ea))))) (q (q (q (q (w 0x12942388be10712 0xe264458661108a 0x15a238ca3d0a89 0x223a02bc20b0f8e) (w 0x27b432a85bf148a 0x2124493869d071e 0x209c3e580e300b6 0x4ac0cf81d103ce)) (q (w 0xe242e7888d0cc2 0x143629a8cb680b7 0xe3c32a85d51cf1 0x19840958061124e) (w 0x38c2e7888d035a 0x21141c4850d104e 0x16e447821f00b6 0xef432a85d51ab9))) (q (q (w 0x1984119805b1106 0x17424486ec80b7 0x6142c387cb1106 0xbcc2cc8c4f1572) (w 0x4ac0d6805b10d6 0x209c2e7888d0cc2 0xe2444788450a1a 0x61646a842880b7)) (q (w 0x136c0f1862b0fe6 0x1984422805b0fd6 0x78c0c2405b8712 0x1c0469884d0830b) (w 0x1834300879309f2 0x6c44a985e91a0a 0xedc17587cb091a 0x25ec413812b071e)))) (q (q (q (w 0x220c2c185cf111a 0x136c31581150e86 0x16c44a83890b5a 0x211433081850582) (w 0xfdc1598be08a1b 0x78c0c2850d0caa 0x1792159c661108a 0x1d843c689d70b5a)) (q (w 0x79c3e5848d109a 0x19844228be107ee 0x1fac160805b112a 0xe242e7888d0566) (w 0x1c4a246c661187e 0x21ac3e5884d120e 0x26c417588271106 0x12341db83c3077a))) (q (q (w 0x16c44a812b108a 0x1fac1c485cf111a 0x33f45b442eb8566 0x2a4c41381ad076f) (w 0x225415987eb05d6 0xe242e7888d00b6 0xb1a02dc661108a 0x1644159c11d0b7e)) (q (w 0x13c44442c7890e 0x1fac51a8ba10e82 0x223c26d85650b0e 0x4ac16388951d4a) (w 0x20242e7888d0cc2 0x3ac432942c780b6 0x2114096849b0bd6 0x184c3808ca4825b)))))))) (q (q (q (q (q (q (q (w 0x2194601872b0caa 0x1f2c244805f0f3a 0x220c10f861f025a 0x1fac26d87430c56) (w 0x4ac4478ad104e2 0x21ac02d88090cc2 0x16e2e7888d058e 0x22542cb84870565)) (q (w 0x173c446866100b6 0x223a02dc2c710d6 0x16c35b412d8b0e 0x90e752824280b7) (w 0x19241d283a90cf9 0x2a043ad85b9128e 0x186c316854918e6 0xb1e20385bc8567))) (q (q (w 0x393a175c5b914e5 0x18ec2dc85b706ba 0x1c0449787bb0c6e 0x18b43bf87770ef6) (w 0x11943dc435d8c36 0xe2630d86470f7e 0x1eec65f864506b9 0x312c3bb877b1312)) (q (w 0x18b40958891110e 0x87c02d88970c36 0x1ddc59b835c88cb 0xc243fe8e0e86bb) (w 0x1e5403d8c2f0b72 0x129c39d874104da 0xbac653448d997e 0x1c04617832b1a46)))) (q (q (q (w 0xbae2b287450e82 0x34a4286c7fd1381 0x184c19886f9122e 0x36424682eb095e) (w 0x15fc203841109a6 0x18b4448888706ba 0xbae2b2821f0c36 0x348c48181771bd5)) (q (w 0x1df43b48a5f0ffa 0x140c67888731bb2 0x17342b282eb1116 0x221c10f84650b96) (w 0x225c30d812b1122 0x101c361417780b6 0x13e42818bb285d7 0x5de0bb888e86bb))) (q (q (w 0x13e4284863d104d 0x220c02d8897024a 0x1d8c445446582ee 0x119602d889708ca) (w 0x1844f085bf0645 0x1d0c74387eb104e 0x19ac44782731116 0x5dc4418465112a)) (q (w 0x5de119805b112e 0x18ac33585931129 0x2aca0bbc1770b06 0x223c2d6862d172e) (w 0xc8e2c8805b112e 0x2254232c66b1b79 0x5de0bb886b0646 0x16ac191cb970ea5))))) (q (q (q (q (w 0xbcc33585f7111e 0x1f94404448d8b32 0x14244138a9303b6 0x16fc3bc819f13b6) (w 0x222c26d87eb091a 0x225c42288910102 0xbcc335817700b6 0x122411e4081825a)) (q (w 0x21144488cbd0566 0x222c26d87eb07b2 0x5dc02d88971c92 0xb8c5f0412d9012) (w 0x2a4c0e8823d9776 0x4b428488270567 0x2b4403082711012 0x392444584db0fd6))) (q (q (w 0x16c44b812b108a 0x204435866b02ee 0x14242f6888a825b 0x220c02d88970a06) (w 0x113c2d442e3825a 0x9c465e88090912 0x21ac095884500c2 0x4b4441808115a2)) (q (w 0x136c4a4412b85c6 0x21ac0bb812b0fd6 0xb2c2f440818102 0x3ac464412b8b2e) (w 0x18b4343412d8a06 0x9c63078cd082ef 0x16b42c884af1566 0x22540bbc1770c5a)))) (q (q (q (w 0x16c44b808105c7 0x303c51788d88103 0x223402d856a889f 0x2c944a1405b8102) (w 0x11cc69a408198ae 0xafe23a82be88e7 0x11d602c80530cf1 0xdc6252850306e1)) (q (w 0x65a246caf30cb5 0x144e6028049011a 0xb542c885ad12a5 0x128c54a88950f96) (w 0x16c442862d08ee 0x230454b8ba48947 0x18b404184a309da 0x213a251c05b110a))) (q (q (w 0x15ae21c85519b76 0x222c2b58e9b1b61 0x155c22483370946 0x39434c863a8947) (w 0x211c44183cf104e 0x247c44680830fd6 0x12cc4ef87af0e76 0x230454b889d094a)) (q (w 0x221419b84ed0cae 0x225c2ac808300b6 0x36c22b5c88d0946 0x112419b856b027a) (w 0x223425188970ab2 0x118e231891c827b 0x36c46dd8c051a69 0x225c09e888b08c6)))))) (q (q (q (q (q (w 0xcdc44685570946 0x17ac24f413d8892 0x10e431584638ca6 0xcdc224813d0a82) (w 0x2e464982d88947 0x8c0998c891106 0x101c2088adb01b2 0x155e26d86b68047)) (q (w 0x10746b8802307cd 0x2bec44783790b0e 0x222c2508cfd012e 0x28a469b83b10e32) (w 0x1c043538989125e 0x1d9c3ae875f0e3a 0x155c3f581c50a9e 0x195c1c784630946))) (q (q (w 0x1504224833708ee 0x10e402d8885027a 0x118e1cd8cea8047 0x118c4418c470bb1) (w 0x166417a85f70b7e 0x16ac4f288970c5a 0x24bc4a38a290c6e 0x12843ae875b0ebe)) (q (w 0x112423b854f093e 0x225c31684390a82 0x221409e81c50046 0x8e43c044a380b6) (w 0xec431b8e030d1e 0x192c30b845f0556 0x24bc4a381871216 0x1d9c3ae875b0d72)))) (q (q (q (w 0x18b428483a10a96 0x1fac281809c830f 0x209a155c75b128e 0x1344441810714b6) (w 0xaac44584db170a 0x2512155c7eb0a9e 0xdc4445445f89b6 0xaac0d9882708be)) (q (w 0x8c44b84a30fd6 0x221409e833708ee 0x150422484f100b6 0x10e42784023827a) (w 0xaaa251c49f0557 0x4f42a084f18892 0x1504224849e8a97 0xdc444b449f827a))) (q (q (w 0x11dc2a5849f0cba 0x128a1b8c023027a 0xa7c1f3449f8892 0xe6c30d8463060e) (w 0x4643f588830696 0x3640c3882708be 0x18b42708891110e 0x251c3b3871d0ebe)) (q (w 0x144a251c54f0eb6 0x13ac25084f3039e 0x24bc70184a309aa 0x225c316854f0eba) (w 0x2214011849f0cba 0x13c46d8847700b6 0x112419b813d0a82 0xf9a26ac3711116))))) (q (q (q (q (w 0x49c07080c502b2 0x61c1d08c790152 0x1fac26a88270a12 0xec425184d109b6) (w 0x1c7435c892f1c06 0x221c2a787670eba 0x59431684e11122 0x127c32e889709e6)) (q (w 0x11242788db10046 0x16c44283711116 0x4f42a08477066e 0x1fac22f88268047) (w 0x8c054c1c50366 0x221409e83711116 0x3862011c33700b6 0x3274696412783de))) (q (q (w 0x5662968826827b 0x61e29685331b61 0x15ea088c1110f1d 0xcde30784cd080e) (w 0xfc2031c0630145 0x11e42a24371839e 0x1ac63e43f18a0e 0x1584011855c893f)) (q (w 0x3144e084ae8047 0xbdc33788cc89ab 0x13ae7588dba89c3 0xec42bf85b915b1) (w 0x24bc4f68ca71a46 0x161c3ae875b122e 0x14e2278c5650c3e 0x13ce2c3883f0b5a)))) (q (q (q (w 0x144e0f682f7014d 0x1afc2b785bd0421 0xdb436c89171452 0xa142e6875d0ebe) (w 0x24d468a85491502 0x159430b81c50c5a 0x44608b81108423 0x28a08bc5091b49)) (q (w 0x7cc56f40a38082 0x146c2908db08a97 0x2bac62888ea8a43 0x2bdc690879a8ab3) (w 0x1d9c653856f0b7a 0x1a8c3538917162a 0x15ae2b285870d3e 0x72204ac2bb0129))) (q (q (w 0x18b475041c980be 0x32c50d8a688577 0x1d744c487670dea 0xe6c1a583e68af7) (w 0x26242d68a548b0b 0x41c4ae45a9922e 0xd8414482b08b9f 0x363c38184d28563)) (q (w 0x1fd405f88128baf 0x17a60378e288bcb 0x17ae06d80e10cf1 0x2cca2f6c0150e6d) (w 0x33a231cc6390356 0x238a31ecae30196 0x268a325c81d1256 0x1d2232aca771442))))))) (q (q (q (q (q (q (w 0x129c27346719172 0xd6e1ad8ad28cfb 0x1082343c0bf1be1 0x7a464144218206) (w 0xf564dd83d48d13 0x345a26ac4d50971 0x246234cc3d70552 0x1da35bc1d909ba)) (q (w 0x4343cf4077850e 0x117e296845e850f 0x13235cc3b913a9 0x7840b9404d84d6) (w 0x9ae1a286f682e7 0x17a235fc10d1cbd 0xd146dc45e98b32 0x1bb61a78b108dc3))) (q (q (w 0x30a0b5c35302d5 0x4246f140c38b1e 0x18f61c0863c8def 0x105a1adc59f06b5) (w 0x73c3b544178c3e 0x1c0e1a68c568b3f 0x29ea17dc34705f5 0x162438447138b1e)) (q (w 0x1ca62c587a08e13 0x702395c61f1491 0x187c19441c1859e 0x1cde2c78a6a8653) (w 0x4f23b1c587172d 0x181419b413d8c3e 0x17c66c785f0866f 0x2a32127c34f049d)))) (q (q (q (w 0x162434d476b8c3a 0x1de603089ae8d37 0x46a3c0c1c710d1 0x12dc670411b86aa) (w 0x2a5c0e98e0a8f27 0x1e7e21784f48f37 0x3a02202c4050f2d 0x1e5e09c813701ce)) (q (w 0x141c673842d08ea 0x1a0474086228f43 0x188e3cb805900a6 0x1e5e18083470631) (w 0x2e00581130161 0x25b2058cc95048d 0x255a089c12117e2 0x13b46e142478702))) (q (q (w 0x8240fe8a408f73 0x309c34a83e68f8f 0x2a2449b85e31972 0x306a34ac6a70e3a) (w 0x29923f2c52505fa 0x13d2424cbf7043e 0x11242b0484f8872 0x11d437144498aba)) (q (w 0x12a422987311382 0x396a371c605094e 0x1654723486583de 0x21ce0828c7090d3) (w 0x158c274879f0a7d 0x3042274c4dd0d1a 0xfc19f453f8c1e 0x2c74061479f829a))))) (q (q (q (q (w 0x184459640c3894a 0x8240b5831b0e8a 0x18444e8416b818e 0x4644cf48899396) (w 0x224c32687449193 0x12360af848c8c9b 0x2aba06bc3bd01ad 0x14bc32b48cd938e)) (q (w 0x195e1aa8c868a5f 0x95a46ac1d50841 0x37cc38448eb8462 0x243e06589078602) (w 0x172c2058db312bd 0x6422e5c6170b2a 0x5aa0c8ccb910b6 0x14320b5c2331096))) (q (q (w 0x14362ca860f1a46 0x222a48ecc091a45 0xe4544492182d6 0x314740889300a2) (w 0x12cc3268b2e8073 0x14ec15082a70072 0x10b436d89b91972 0x14042528355038a)) (q (w 0x330c441403989f6 0x225434a88970cba 0xec441384f90a06 0x1ebc3e88549190a) (w 0x1d144c489df0eba 0xd540e288871122 0x14644584a5095e 0x139c3988413111d)))) (q (q (q (w 0x1d743ad8157123e 0x38ec29d8549073a 0x19e436e8cb90d52 0x1a9c1408a890bc6) (w 0x71444388910e3a 0x2e4060805106aa 0xec425284b3018a 0x288c44740c19116)) (q (w 0x152428084fb085a 0x224406087510ece 0x2e402881c5110e 0x222c25284b3018a) (w 0x2a246b785488183 0x1ec43d786a71322 0x12cc05c80c50182 0xd540e288871122))) (q (q (w 0x306028888b094a 0x12f42168e810265 0xec401c850109f6 0x1ebc1408a890a92) (w 0x277c38e86a70eba 0x14406087451312 0xd540e288871122 0x358c44b40399116)) (q (w 0xec43d8871d1956 0x24fa028c05b110a 0x30616483790b72 0x55e6d8841917ad) (w 0x15ca140c2d50375 0x2a3c10287ab0eda 0x2232102c62d0b26 0x43e1198e61021e)))))) (q (q (q (q (q (w 0x33da153c1c50a9d 0x20c4468593090e 0x14e42d6805b110a 0x139e2c985ad111e) (w 0x14e62e2821b0af9 0x341c22c88230db5 0x185c11a8485114e 0x81440788af16ca)) (q (w 0x176c44388910c5a 0x816168888f0b5a 0x1fac16881c515fd 0x7fc4454235890e) (w 0x8120ffc5651d16 0x348a102c88f086a 0x10d62d68481136e 0x170c5bd87ab1a0d))) (q (q (w 0xb442b28435110e 0x16b4447805b110a 0x1dcc65344358b26 0x1c740c983e088b3) (w 0x2ebc10f8883042e 0x164c2d684590da6 0xb4408784e70fd6 0x64e447805b110a)) (q (w 0x1e1c48f8c970bc1 0xdb421a8ae51d56 0x1b4c5d787db0326 0x18411a888d08b2) (w 0xb441028057112e 0x139c3f5805b110a 0x43c2d6888f0aca 0x15e44388910b26)))) (q (q (q (w 0x119c05c80c515c9 0x1874061810f8b72 0x222c447889d03fe 0x165444388911d16) (w 0x43c5f5419380c2 0x165444388910186 0x227430e856500c2 0x7fe4c484d4821f)) (q (w 0x119c2db87230442 0x1842ca8beb0b7a 0x123c66442058aca 0x18e40d582cf1972) (w 0x149406c8443104e 0x101c26084d30a42 0x222c26b85cb040a 0x16544488617021e))) (q (q (w 0x221402b854100c2 0x43e0c9889700b6 0x223a0c9c5b704d9 0x2ce4197410f821e) (w 0x8163108925123e 0x357211acab510d5 0x11b4545426d988e 0x19a426b8599099a)) (q (w 0x1fac58281c0886b 0x84c44584d70106 0x70602d88850742 0x225c22cc5d30ca5) (w 0x10d44358e610382 0x13b43e588271b62 0x156c011855303a6 0x222c26b86690a42))))) (q (q (q (q (w 0x213c2ad40238426 0x222c26b86690a42 0x55a011c0230426 0x222c26b8db104aa) (w 0x8e01181578426 0x7061098ddb1115 0x43c48589a51959 0x209c30b81ab0742)) (q (w 0x13e42918525112e 0x16c442888f0aa2 0x222c26b80830fd6 0x21ac011842f0426) (w 0x55a011c1c11cc2 0x8e01184970922 0x2024460868b1469 0x16b411387cb0aa6))) (q (q (w 0x20c3f5805b110a 0x2254109888b09ae 0x8c17140838046 0x8e041865f112e) (w 0x1d9c30686011085 0x20e0d98549126a 0xd2c08b85091279 0x99408887eb104e)) (q (w 0x16c442839b01b2 0x562087c023111a 0x225a054c0a90366 0x106469a41579d4a) (w 0x73c24f41598872 0x11dc24487cb05ea 0x284440483790946 0x117c3f5834b10c6)))) (q (q (q (w 0x13e428484d1104e 0x18b430d839b14a6 0x2a40018159112e 0x8c446805b110a) (w 0x134427c8a528357 0x18b430d839b021e 0x223402d88850152 0x13ac0ac41c18046)) (q (w 0x10cc0d581c1112e 0x22341758d3482b3 0x5dc44b41ab8046 0x5660ac88950356) (w 0x294c0e281070fd5 0x15441ae84d30a7a 0x19040ac842f0832 0x22141cd861b0c5a))) (q (q (w 0x6ae011888d00b6 0x7060d9850914a5 0x2e4725856b0f41 0x8444f88b9d09e2) (w 0x1fac20381c50696 0x363c06c8107099a 0x70441388871122 0x2234316861b0736)) (q (w 0x161c02d88850046 0x6ac6d8818708a2 0x5c0018159111e 0x186c1cd81c1104e) (w 0x2214011888d0c5a 0x41c5db415980b6 0x6fc3f588271012 0x16c44281c50366))))))))) (q (q (q (q (q (q (q (q (w 0x22320c3c023111a 0x3a9444a8023076e 0x5660c38159112e 0x111a0d5c3a10381) (w 0x26d40d541c18232 0x18b40e08827022e 0x2234315865d112e 0x166402d88850046)) (q (w 0x8c44683b7112a 0x56444181870006 0x225463181568383 0x23044ef84870f5e) (w 0x2d406984b913ba 0x1fac086806d0296 0x2214011888d0382 0x564441818700b6))) (q (q (w 0x38c423583d482af 0x55c4dd878f17b2 0x49404f86c282b3 0x197422c8550813f) (w 0x55c268810f112e 0x27c44a81591106 0x2252087c023111a 0x8c446809f1d4a)) (q (w 0x1fac70c87ca830f 0x294c0cf81c5038e 0x225c316861b0736 0x16c44284cb030e) (w 0x5644418023111a 0xc1a0c3c10f09f2 0x27b430f858710ba 0x1d7c2dc888f0e3a)))) (q (q (q (w 0x20c1cc87670eb6 0x209c50e834b0a92 0x36413281110fd6 0x43c27c818709a6) (w 0x22440ab81591106 0x2214011888d110e 0x16243fe408380b6 0x184405680f10cfe)) (q (w 0x187c10f832d0656 0x245c1f38cb9111e 0x1d741b6871d0e02 0x22446d18a750ece) (w 0x20c4358349110e 0xe64011888d0366 0x14d4413805b110a 0x41c26940ad89f2))) (q (q (w 0x152441381c50fd6 0x36ac3de89911b46 0x8c44680ad112e 0x43e27c805b110a) (w 0x195c413811909a5 0x1c743538e530db2 0x1524142836d0ece 0x8a40e28c731502)) (q (w 0x221c44886bf0fd6 0x16c4428023111a 0x220c27c808310d6 0x44644b862d021e) (w 0x223402d8b311109 0x55e3f582290046 0x2214088808310d6 0x43c4418bfb00b6))))) (q (q (q (q (w 0x2b43a18882821f 0x16c44281570106 0xb1a056c08310d6 0x7142a4875f1452) (w 0x2214011888d0fd6 0x13e4041886b00b6 0x2ac2584111821e 0x2eac35584a70cfa)) (q (w 0x1d741b68379114e 0x2a045c38a53191e 0x2ae30b862d0a92 0x108c2548055019d) (w 0x28a425784b90416 0x1d743af8989130a 0x22342ca8549170e 0x21ac02d88850046))) (q (q (w 0x43c20384f90106 0x48405688970c5a 0xda40b640cf8222 0x1c8c0ad80d115f6) (w 0x13c03484230f1e 0x28c20388451cce 0x202424d807f0b2a 0x6fc6d8853d0f96)) (q (w 0x33c0cf80a9038e 0x16c4428057112a 0x20c4358023111a 0x2b408784cb08d6) (w 0x6cc4d640a38222 0x220c4138349043e 0x223406c810d020e 0x2a602d88850046)))) (q (q (q (w 0x249c57d83db164d 0x220c34f821f015b 0x134406c8119026e 0xd54030811b104e) (w 0x22144438891038a 0x28c041886b00b6 0x223c2c18023111a 0x8fc2298444819f)) (q (w 0x261458a877b095e 0xcac37c86fd1312 0xd2430f821f0732 0x2a44418017104e) (w 0x3640868265020e 0x159402d88851122 0x33c3f584d10153 0x20c4358583111e))) (q (q (w 0x28c26840cf8146 0x44621782aa821f 0x43c56880a9111d 0x2a6041886b0fd6) (w 0x220c42d80ad0d3d 0x31405c8051026e 0x2e7c44a80d90232 0x2b4402b80c109a2)) (q (w 0x209c03081c5019e 0x224405183550236 0x2234443805b110a 0x20c43580a90046) (w 0x28a44d4888e80a3 0x22140e28a7f0ebe 0x121c028888b00b6 0x15e44a8023111a)))))) (q (q (q (q (q (w 0x225c25285031d2d 0x16c44281c51d4a 0x1444458023111a 0xe4435405780ae) (w 0x223402d888500ae 0x246201cc0510046 0x2e1c4138809039a 0x18b430c85030356)) (q (w 0xe43f5805b110a 0x2234028888b009e 0x90c44540578046 0x2cec445408380a2) (w 0x139c43540a380a2 0x225c04188950146 0xe43f5888300ae 0xe427387ea80af))) (q (q (w 0x1444458891046a 0x28c04188948147 0x223402b8e49112e 0x15e028888b0046) (w 0x28e0df837b0dcd 0x16c4428e270139 0x223428180390fd6 0xe6028888b0046)) (q (w 0x225424385911805 0xe444b84a50106 0x2234028888b00ae 0x182c51d40398046) (w 0x155c01c40518eba 0x20e3ae8e4a80af 0x1a9c69486230859 0x2c3423187bf0f6e)))) (q (q (q (w 0x71444388911106 0x16c4428023111a 0x7141db409d8c5a 0x16c4428023111a) (w 0x1a9438d85848153 0x220c04e8623053e 0x8c44681c5110e 0x85204ec05b110a)) (q (w 0x166423b82e90c4a 0x8a46b881191d52 0x137c2c38845161e 0x1fac0e283b7112a) (w 0x185c0d5882700ae 0x22343168039111e 0x2b602d88850046 0x2ec44fd8c051505))) (q (q (w 0xf2c17f86270c4a 0x190408c833d1cde 0x20e69480828173 0x220c6b4869f0c45) (w 0x2b421680b9013a 0x2ac27c850709fa 0x6ac44a88270106 0x224442284df076e)) (q (w 0x1fac0e28039110e 0x2214011888d00ae 0x223c30b862d00b6 0x11e42058b008073) (w 0x13ec255898e813b 0x2b63bc875a8157 0x2b843ae805303fd 0x852029c1c5054e))))) (q (q (q (q (w 0x12ba05cc59905ea 0x26244f68b150dc6 0x1a7c34e86a3018a 0x161c2b28c89173a) (w 0x1ec3698190819f 0x27042f187450e76 0x37407380c509aa 0x33c5cf861f043e)) (q (w 0x3044138cf31106 0x21ac11480610236 0x11dc24487cb0172 0x20c32e809d00a6) (w 0x84c44580a9112a 0x221c4488039112e 0x223402b87eb038a 0x159402d88850046))) (q (q (w 0x2c5a011c88f0b0e 0x34c0a3403980fa 0x15e22780d680a7 0x4aa02dc6671cd2) (w 0xfc118407b8b6a 0x2e602c84268153 0x112060c4391a1d 0x1b4c058404588de)) (q (w 0x3062058c2190e02 0xefc5f040c58a4e 0x29a43058a3e819f 0x153c3ae89890702) (w 0x3761de8d6681af 0x1f1a073c23d1525 0x43e5cc82c11042 0x274a08dc3010e11)))) (q (q (q (w 0x1d7408b412b8a6a 0x31c55641379312 0x168c0bd8dee828f 0xdfc50f83310986) (w 0x1e5c07586211c7e 0x1a9c38084a50602 0x1cec48f87450dea 0x2e720abc0c71286)) (q (w 0x56606381ad01c6 0x5ee1238b070d0d 0x61e5638a031b81 0x8c20c8c0c716b9) (w 0x33640ca41c1856a 0x21d40ab886c83ff 0x20c2105c84b10ee 0x227c4098b1303a2))) (q (q (w 0x140c31f4211833e 0xaa401a8e0e8427 0x334529837f06de 0xb0c6478d4b017a) (w 0x84c30c8a850c5a 0x2eaa109c4a50a06 0xa6c1564215894e 0xea415185cd0446)) (q (w 0x89e29584d08433 0xce2114c0c70045 0x381a01ec03f007a 0x10ac1dc8c6d0b76) (w 0x362201fc42f0766 0x1c3c1d742359532 0x1240ce423d8d1e 0x8fe52384b88093))))))) (q (q (q (q (q (q (w 0x90e2a489110eb9 0x34e2132c60d1a71 0x164460b42859406 0xa7e252829b8b5a) (w 0xa8e1bb81c50dcd 0x20a2153c4990ac5 0x140c28288ab13a6 0xa1418c42a989f2)) (q (w 0xa161bb86130c16 0xaae2d685911549 0xaaa132c2650631 0x7ac02d42ab850a) (w 0xad63e9880c855b 0x21a2161ce610c79 0x30bc4be42c7963e 0xb8e37989df0de2))) (q (q (w 0x27a175c1e10291 0x2654513430789b6 0x9c414d432b8a12 0x2e6a138c5ad0ea6) (w 0x198402b41898312 0xd2e3e988b080af 0xe0c07f80690029 0x22221aac149029e)) (q (w 0x262a18dc31b0c1e 0x5ac3f7435d930a 0x1bcc29f8a6e86db 0x32c614831f185e) (w 0x2ab21bcc2090702 0x5ac400437b86ee 0x109c02a850c8753 0xebe2ca8b15185e)))) (q (q (q (w 0x293a1d9c3770045 0x22f445889430f66 0xc6a1dccaa3018e 0x21d218dc5950412) (w 0x2b9c3f443bf9242 0xf560828b568797 0x1b62040c0c70101 0x1e643a28ac70162)) (q (w 0x165410484af05c6 0x2c63ac89930602 0x31c2d683770555 0xf6e4c88b488557) (w 0x19fa203c38116e5 0x39cc1cb80f7003a 0xcc457a83170632 0x8ec38086f5149a))) (q (q (w 0x18841a183010642 0x3de54d8d88803b 0xe5e3fa8d4311b5 0x18ec3d28bfd0f29) (w 0x340a219c0cb0702 0x264c71d44358732 0x11460198792888b 0x11662528e231b95)) (q (w 0x171a138c59104e1 0x318c3d8870108a2 0x186c1cd874f14fa 0xcb2231c3770686) (w 0xcb6180832f08a2 0x1ffa197c09f0ffd 0x2b24486427184e2 0xeac37c87b7066a))))) (q (q (q (q (w 0xbf434644518c36 0x371441f42fd89ba 0xd244ba42818502 0xddc30d8ddf0602) (w 0x8ec1bf8abe88cf 0x2c418d446b8642 0x188418083210476 0x261439140b1894a)) (q (w 0x824236c5950f3a 0x11741d787ac88df 0x49414d811d0ea6 0x47624385970b5a) (w 0x25fa058cdf30161 0xb6c53141258c42 0x1c8c23586e10f3a 0x375c3cc86f90d96))) (q (q (w 0x18b41718187130a 0x2f410485950602 0x61e30d831b019a 0x119a031c1d500c5) (w 0x18b40d542db8736 0x11761048a66875f 0xcaa1a4c34900e1 0x3ac68f432b8366)) (q (w 0x11ae007885e88cf 0x121627785df09da 0xa9a235c01308d5 0x135c45842a783d2) (w 0x5dc41d448f9166 0x12ae24487dc8947 0x132e37f86a50269 0x1f92266c3471251)))) (q (q (q (w 0x2a8c0ab44d583be 0x2fc25c4157868e 0xc0412386f313be 0x19ac0734247868e) (w 0x2fb435040e783a2 0x16dc253873114e6 0x18b41f886370c2a 0x1c04190823b0c36)) (q (w 0x277c3d789890eba 0x8341a3830117e6 0x12e43a286f515ba 0x262455444e7818e) (w 0x328a278c6f909d7 0x1e5a286c0c70d3e 0x4ce1a38133160e 0x157462e851d08d5))) (q (q (w 0xd1c0404521854e 0x149e2918e748103 0x169c011453b89ae 0x14fe0f5808a8a7b) (w 0x156c2b081e509e9 0x22a2a9c439085e 0x28422abc66d03e2 0x23422adc39b06ee)) (q (w 0x166c315455d8b5a 0x15ae06589428ac3 0x147c4408a871049 0x147e03887b90a3a) (w 0x146424886cd10fd 0x14a44fb82fd08ee 0x21e4206851f03ca 0x1fcc2b0457389ba)))))) (q (q (q (q (q (w 0x21bc31581850b0b 0x1c42b9882503ba 0x21e420684dd1082 0x36410245738602) (w 0x13c3c3896f0652 0x122c2e08bcd0bce 0x160c43f82c10f92 0x18ac0738a930f16)) (q (w 0x1034420807110de 0x1462102c82510f2 0x13e417e868d0922 0x8142d3865510fe) (w 0x15cc440862d150e 0x150426e80710a3e 0x8160f28879081a 0x226c17ec0d916cd))) (q (q (w 0x1374102886d0ac2 0x1e7c2f6420590f2 0x209408280d51862 0xfbc2d3851510da) (w 0x19a4437888110fe 0x1374102866d0cbe 0x35601181e510f2 0x1582102c63d0045)) (q (w 0x36444d432989ba 0xc04600886d0a3f 0x201c01189150196 0x129443c807101aa) (w 0x39415b88248ae7 0x129430e8bff01b2 0x1fa41148879081a 0xa9e27782a68453)))) (q (q (q (w 0x135c4798c230a32 0x73c0828324856f 0xeec5e18b588b27 0x300443680d90b47) (w 0x39522dec0c7199a 0x9b643683bd04da 0x2b8a2e2c07102b2 0x61443688070602)) (q (w 0x21dc2e287e901ba 0x1c43f986270a4e 0x2094011866b1082 0x136c31545c58256) (w 0x21b42fa8b208b97 0x6b40638159173e 0x14ec43b85cb0fd2 0x4ac01188250b8a))) (q (q (w 0x1716335884100e2 0x172e07580c71801 0x175472245df90ea 0x8c2ef88788bab) (w 0x177e2ef80228bc3 0x115a136c5e104d9 0x30bc28084fb1a46 0x1cec3a0869113da)) (q (w 0x15942c388770e32 0x21d413687e90ae6 0x19042ed887910e2 0x8d451a426d8b8a) (w 0x220442080e7100e 0x106c640423584da 0x27b43ae86c50a8e 0x1cec4c480590cfe))))) (q (q (q (q (w 0x28d45d080db01c2 0x1660d685871a82 0x1f245908b1b0539 0x1644038a7103ce) (w 0x7fc0d6850910da 0x1c44388235104a 0x220430b866b1082 0x31c43c858704da)) (q (w 0x201c038820480b3 0xeb402c835a81b7 0x294c66f89350fd2 0x185c1ec819f03c6) (w 0x14240b2862d10f2 0x210406d80e7104a 0x166136888110ee 0x2bec3e483691571))) (q (q (w 0x24b452d87b70912 0x209402c8a7110da 0x2204335884101ce 0x16643b80db04da) (w 0x1fa46888b21173d 0x67c0f881eb03e6 0x3572070c05900e2 0x125c4368183007e)) (q (w 0x146c37c8519032a 0x302c011855109d6 0x9b4440866b1082 0x2d9a01fc05901c2) (w 0x21e401f887501ca 0x21e428a8690807f 0x251c5d5864e8307 0x31b425386eb06b2)))) (q (q (q (w 0x17ec6c983190b72 0x176406583810282 0x11342778c43100e 0x146422184970ac6) (w 0x13e428d83ab0602 0x1d0c2a8862d10da 0x60c43a8c0b0046 0x1c4438803f0fd2)) (q (w 0x220430b866b1082 0x38443c856504da 0x2ea443a403f80b2 0xc6437989df0ad6) (w 0x1c4439886d0602 0x32c3358bbb06d2 0x209401180e7100e 0x210402c80e1007e))) (q (q (w 0x149460585508283 0x8142de8874840b 0x209401181410fd2 0x19ac43c80e1007e) (w 0x16f4011403f80b2 0x1fa4335887901c3 0xfc26b887509ba 0x2044436414180b2)) (q (w 0x1c449d880717a6 0x1fa413688811082 0xfc26b887509ba 0x16840a0403f80b2) (w 0xf6402c803f104a 0xca407087e8807f 0x21e40ef866d007e 0x201412a8c0480b3)))))))) (q (q (q (q (q (w 0x9bc29284d50982 0x19b402c887509ae 0x30628e80c080b3 0x7ac02d85df10d9) (w 0x1d244c48923100e 0x187420684a5098a 0x135c3f4887501ca 0x21e4420856109ba)) (q (w 0x164412866d007e 0xfc336856080b7 0x14fc40340e189ae 0x19b40388023168a) (w 0x21d428a8dcf0f6e 0x220402c882501c2 0x21e401f887f00b6 0x9fc26d87e880b3))) (q (q (w 0x21e4128848710ea 0x38652c8dce80b7 0x6e41318aa90709 0x38742a7884d05ae) (w 0x24bc3c689910c76 0x1edc3dd87bd1312 0x34f42da862d0b82 0x21b20a0c4870b16)) (q (w 0x5041f68a731d0e 0x13f467286e90e1a 0x16d42d980e10a0e 0x209426d87e91a7a) (w 0x162c243805b10ea 0x21ec438862d04a2 0x16443b887907b2 0x2fba02dc03f10fe)))) (q (q (q (w 0x220402c887709f2 0x21e42528b3500b6 0x16443b803f10fe 0x6b409588248283) (w 0x21d426d87e9076e 0x21fc02d88810282 0x16e02c8877007e 0x129c3d6847d12f1)) (q (w 0x12ca0a0caef0c6e 0x1edc23e8989094e 0x16cc6728dcf01c2 0x1a3c37282d70282) (w 0x18b461286df0dba 0x82c09588810b82 0xf6443d88710642 0xdbc1bf80c710f2))) (q (q (w 0x1c401f887f028e 0x32420a0c05910ee 0x50443683bb186a 0x2104038814706d2) (w 0x201c41280230f92 0x21dc0dc81ad0386 0xb840c2414180b2 0x6c444087c90cc2)) (q (w 0x21b443a882517e2 0x1cbc462810101fa 0x201c6d0884117c2 0x2ab405a83830c7a) (w 0x16443b802306d2 0x5040cf87e900e2 0x1b3443a414780b6 0x121c0d88825020e))))) (q (q (q (q (w 0x53c0a380690f92 0xda455680b51b42 0x201c0cf805b10f2 0x5043f480230c7a) (w 0xfc43f805910ee 0x3924595414780e2 0x62c43a886d07ee 0x6c44128107020a)) (q (w 0x1a400f87c902da 0x21dc0698c31029e 0x7e0cf805b00b2 0x220427c8661195d) (w 0x210425285dd1296 0x7c6a38149016a 0x8c31e8807028e 0xfc43f805910ee))) (q (q (w 0x1fa402d819f00e2 0x134c43a418b8282 0x34400a80410316 0x351c4d3819f0292) (w 0x16c4038147003e 0x1fa41ec80230c7a 0x1c401f887f0282 0x16443b848702ea)) (q (w 0x21fa00fc03f10fe 0x16443b803f090e 0x50633089f480b7 0x504440850901c1) (w 0x20940d887c900b6 0x21040cf8147003e 0x21dc01f887f10f2 0xedc43f401f80b2)))) (q (q (q (w 0x7c02c8877007e 0xfe3058d14803f 0x29e202cc1071b09 0x104602405b8a6e) (w 0x11403e8b410142 0x1f60f482b68083 0x20943ae84f91b45 0x136c4e18afb1cea)) (q (w 0x8c57383770fd2 0x51e32e801f10de 0x1cba0c5c53519c5 0x126c03f806302fa) (w 0x71c40387c900a6 0x7c437819f037e 0x3782029c10709b6 0x14c508838f1736))) (w 0xddc4128aa30fd2 0x7c43780711b6e 0x14e01181471102 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,28317910084321058956377862563986749229162681122820),(4,119860593524869),(5,999917328602161299),(7,119860593524871),(9,119860593524883),(10,80273342496881),(14,1072088113765385341526052610086),(15,12953387048),(17,52),(22,8437774580403647658882075254358023),(23,10847144912193109417993),(28,72845455256526777952116878),(30,104465886683271),(31,38387748699815163384717344),(32,7342596869989313257617),(33,95668787273871),(34,1630351),(35,972869339471618183),(36,67102725648525156399825031),(37,15099961385),(38,7121222419309793493125),(40,23690108988),(41,8892299030159105466408),(43,631421962705988281502581129373),(44,7969961819875954598036),(45,9408843892470236569640),(56,11274756136),(57,463899901429055517),(58,571691990604855458332577273115799808278545),(59,1207024624592855044),(61,1657386790648389673),(62,77379554458535725878091816),(64,391843407708102681),(65,6510190624),(66,1335320),(67,389300641935207681905832873525591345864708),(68,1477237857751212049),(69,9445602248436826906727),(73,56628540252201),(74,927846537203146886),(76,92915846938711),(78,468430992605569056),(79,118761685131361),(81,62128917061661),(84,100067236438153),(85,4353868500592927227936),(86,7159948112750666827515162131636233),(87,38387748596224124007227423),(88,6198583438159357845545),(91,15089733919008555704326),(92,1477237857751080965),(96,1153061708447359195),(97,463918593126637588),(98,77380661380305078804144288),(103,7121303503895436451997),(106,8301791524228627619880),(107,436893147877081117),(109,11275567144),(110,1148524020133855385),(112,4685981958111478136912),(115,1085473623941308573),(119,14647106643980540108804),(123,69822545371156),(124,155996766666115920032627212292),(125,8377088302537625830236600247443526),(135,633883636688333111744723853353),(136,15034196175),(137,58336611337118160574406711),(138,77380661164101506740494489),(139,1585336894332592153),(141,3800281511003427250196),(142,62129521303593),(143,1607854893543776318),(145,572002237015105556),(146,1540284404713578527),(147,8302007703607811686545),(148,29319919406307579768733728),(149,140202162528415),(150,38386973832962032150175769),(151,23891681383),(153,18135916674775919785852948),(155,1535797298431516697),(158,7261870192367526728186649626689543),(159,36059163474342033440765002573530923145),(160,9408708775684919787665),(163,9408924963310842683432),(168,53332622835732),(171,436896996302168089),(172,3578920582118912548889),(174,8191345248066774179987),(176,4503234731599910820776388678795406),(177,544759509646406076895413289100),(181,3557105689),(183,20737351700),(184,4169401045560502714385),(185,8117414155484079988869),(187,1040497),(189,16926917054672547623346184),(190,118761685434515),(191,128104446951526),(192,7181353014),(193,756674562225405983),(194,77380661164105355031191705),(195,2576143350272675245422017268588585),(196,1004403333023391897),(197,9445881501853313941663),(198,208930027216973),(200,4685896380919511719958),(201,8187953229),(202,11437553313092724842521),(213,4686022498754461442079),(219,31133049881308641494245398),(221,11806208971939439157265),(222,711654512695975969),(224,105015575634054),(228,713072806954274521735130972169),(238,26296719413553269683142687),(250,1842008535035191302),(251,208914457567285),(252,25502408817),(253,7969754636150751002757),(254,1391668913397735465),(255,4685909874126207836185),(264,4340913555048686843572619994955801),(265,38387305919405099762229280),(266,314470321470384015523086549036),(268,578539513006268212442194661313869657817135),(275,1148538315999994006),(276,631417428865162285126588751912),(278,100616656593031),(279,95668787273862),(280,100067236438150),(284,34156176199688194714189870),(285,1491011),(286,262462633466165444101101944862),(287,2695188),(288,99438502590357785601949734),(289,29319919383787382407200800),(290,77380661294708645384437919),(291,30240126771225),(295,8782540869556344792471200375939080),(296,572019281996030039),(298,1013430327178879111),(306,940927521129788822255936380948),(308,30240126869529),(309,486445388296265769),(312,16107372568),(313,6912925737),(314,314470925933343350887830331423),(315,4685864838679824318495),(316,102266259734690),(320,508942495779102737),(322,3984870554428221333524),(323,824242854582845526),(326,9445746381770133381279),(327,6383316631413488566420),(331,7748766872050519959116362566647870),(332,3300651863796167059305211869282711465090924548),(333,925778),(334,1477237858891931665),(335,925783),(337,508960088569323545),(339,9445746394416463192209),(340,7121262920916758356022),(341,508942495779299353),(342,77077876451004021784985757),(343,9445818463007429484711),(344,105016045478050),(345,9445818439363231735965),(346,7084252347972301692956),(348,824253300681728153),(349,4685909895566684586013),(350,9445818460805654773935),(351,131402243891334),(353,123706332848157),(355,31434285171499923100999688),(358,84628386293605060153909270),(364,18610368442077862137924355328336510980),(365,571992890495377449),(369,20737490980),(373,7969700589106730533009),(380,69826572509281),(381,26296424243129542303227924),(382,10134282327),(383,999917328065290399),(387,118207768567905),(389,4685932415216370892853),(390,180333933559878),(397,30789882683412),(401,7248609383),(402,5903665252851260727429),(405,38386973801438484025966623),(406,51509978373943148145705046770419171349),(407,8855410051107798130712),(409,819741999438700567),(411,886432171481282662989499785299),(413,124826276857168573564903465),(416,6752283041383941660822),(420,92363339276343),(421,7896071216804321992745),(426,65288746488181016082129009),(427,1540300897387995167),(430,468427693869367332),(431,1992487067235100303366),(433,544751652698575308123723169932),(434,9445602253386978418845),(435,77380661308229888955900061),(437,15089914069593136472110),(438,864774695634247721),(440,549710363957796167558068674705),(444,30789882683421),(445,35737886433300),(446,419245489656327940694835022077740082954246),(449,972865490711117959),(452,2576168110282645202702860428959782),(453,89464347826477860678565913),(454,12685009052),(459,8560253126630804471832),(468,1143997876691968041),(471,572022030372184095),(472,25501900859),(473,532541),(474,869299742987010207),(476,76774685616744108386590745),(479,117659019165721),(482,193520556580881),(483,2785331),(484,1148522919883980959),(485,105564391800872),(486,9445881505702342918306),(488,549700692145365843807275499662),(489,9445881515598618747049),(490,7969817685996046852244),(491,1720444882952839230),(493,1589803657569148948),(494,572010484829044801),(495,1148524019731210402),(498,1585336894333050960),(501,1585336895406874711),(502,1720444884228038718),(503,572019281996005463),(504,193522570109007),(510,80273342496835),(512,1261037035473543190),(514,534855082711522775972787028022),(515,62127910330397),(516,572004986733994039),(521,12618036870511105556559),(522,31133049957871486172020743),(523,844306542664283893086447656998),(524,13826056326),(528,5903674260050381250695),(532,77378373691277921869865113),(533,869299743725289634),(534,15053020595190753755202),(536,923326993851793540),(537,36876591416281428572651549),(538,2393485283571957786742675072081942),(539,932334193106534532),(541,633902075796053850299458576560),(542,986377388634980484),(543,7969714099905612619911),(544,1878034033720860713),(546,2150175607069896720337866548486150),(547,972895727683551366),(548,9445746397715736666272),(549,4169450606596276330516),(551,77378373722796522057474193),(552,1030031402612367517779214254111),(553,108210962451103602149441615),(554,13577312602189103489072),(555,7261414632850921311462992053370946),(556,572010484829003831),(557,4685981958660562739208),(558,19647332217233583620038688),(559,120410952949913),(560,1144000075715223573),(561,314466089602744989475812868117),(562,132505648242857),(563,963857185367072791),(565,131956026753228),(566,53329065705489),(567,53329871052817),(568,549492487162036284),(569,9408839397120168091854),(570,1787965337627672585),(578,1080987620459790493),(582,631421963776061579458814140573),(583,977386678698819648),(591,62870636635070971340005509),(593,131951999574046),(597,1080943082923106385),(598,11363568181163262910505),(600,436900846404632596),(603,548888),(611,12618009843414641926169),(613,11474127029171845758984),(614,292172589650934328110566522900),(624,8892402629996791210129),(625,186923352809492),(626,9445818460804647592017),(627,38387305923914196209541145),(628,5192925800084758098333277877403801),(629,27984830489),(632,20871290905),(633,62129319714833),(635,1013428126947205273),(646,15347983834092008579089),(647,519972560624373214338937947006833887903775),(649,72845455346594921403482248),(651,2150173131189928875084353894891550),(652,981897982156013608),(655,1085491217536589847),(656,5192928280498714375092290679185553),(659,1153061707440652503),(663,1153061707037786271),(668,886400735609443500039457857577),(669,140754602959063),(670,572019281995767863),(677,68009752068145200797679752),(678,549700691997814409215735939206),(680,122060287959246),(681,77379554490087314971811993),(683,8301904112018544009319),(684,7748766888976957276835357435682910),(685,4685765759488022192160),(686,27985322044),(687,77380144799411770892746909),(688,140753596252328),(696,77380624486822979772481710),(701,1589803657569148957),(704,69825901371479),(706,633902377732270755341153927330),(713,6752224489640379424901),(718,12214788183),(719,549700692145365843257385468049),(721,9445602261083425595542),(723,4685981958109330333749),(724,229255758544916),(727,314470925933212750347397169200),(728,2150098843603716468584700197396484),(737,279808000370424893023302664236),(739,11437553318590417379350),(740,7084265880767993774144),(741,463918594066391065),(743,7969961819875954598024),(744,60819442221794565827494510461289087014),(746,1148550409084190895),(747,118761685434505),(750,572019281593294868),(754,7895909108658213396501),(756,1085460430070161553),(757,14647012049144898576388),(758,131951194325124),(760,7969961801733610061972),(761,15975623494759893843988),(764,391848905400557599),(766,140202632290487),(794,4259615214973086965939501976721855834537443372),(798,3758530589),(802,14093884496543895789647),(805,72543445085964416449945650),(808,9482774990553374711958),(824,2809943),(825,1144031963700273247),(826,257511175429789354467665453088),(827,1769950938648330244),(828,1787965337157812228),(829,35737685008404),(832,1842008532686258180),(833,9924825742699498405954),(834,1878034033720860692),(836,77077913344508114605678737),(838,9445746397715199426713),(839,1769972931565568044),(840,6912983127),(841,14315015698960621871108),(843,8264857501485405077600),(844,14093884494344268472367),(845,1072164276793168472551838883881),(850,3514649),(851,3547417),(854,3416349),(855,3800421121490954739741),(856,3547421),(858,108203214782563847118708774),(859,1013410532143865992),(860,869295345141883030),(867,3350823),(870,62129319895120),(871,3481897),(872,257515709270547788052012777480),(873,3547433),(874,14352044320389790793794),(875,14499618272979467206722),(876,1783483730447679532),(877,14942340130748496445506),(878,1819512527466643500),(879,1842030525603495980),(880,93696437024583479422476329),(883,62128917020704),(886,11363487112520672714772),(887,32988905898004),(890,3547445),(891,7969961814378463568007),(893,3449143),(896,3547447),(897,10330568524684251570196),(898,6198813158030546354216),(899,140202632290494),(901,144295676237479092629783422816950273032236),(904,7969961814377993674887),(905,89464310932993561550159897),(908,2785367),(910,3547457),(911,633902074024670957282156314648),(914,195724143558754),(915,7261394823392441142168785078640663),(916,38387564200843730399445000),(917,3800308533151081603113),(918,15532708014095745040434),(919,756685010740740136),(920,14610298737421724516418),(921,864771401797632064),(922,1143994578694602878),(923,31133049840777345768955926),(924,963850593599782998),(926,195720653897831),(927,572004985794371615),(929,972895729294311577),(931,369330907263705117),(933,233657294717026),(935,571992890495377446),(938,2555846082366163931527589801771038),(939,80273342496870),(945,25569362023),(946,684627416702812184),(949,2109625640724585885447466298687510),(950,3449189),(951,45083533844509),(954,3837386685926659637256),(956,8376892688969767052951997208797193),(957,3481959),(960,3578961117264539361297),(961,1008886589873487968),(965,9445602249538486378641),(966,3481969),(969,421969742839342269609615743143273851691014),(970,15237560108916392214578),(971,11363464595622852763668),(972,1387141124581662756),(973,1013398437045190677),(977,15385052964824119943209),(979,209464549187678),(980,419245489656327940694835022079388746301444),(986,13208364209916567371863),(988,77379554490088964775714969),(995,3800299525951826862121),(1001,62126769479721),(1010,77379554463065167250063519),(1016,13208440776058102145091),(1017,9408924973208125710498),(1026,119860794851527),(1037,864770297587638281),(1046,118761685704857),(1047,711649014467035166),(1052,32702415020820246538978403044664498968936233091076),(1055,202317723344913),(1059,12617964804669589348377),(1060,4169428067157797150761),(1064,7895895594564756512854),(1065,1148550411701723343),(1067,572019281995890755),(1072,1148518521837469846),(1074,8302007703607811670161),(1075,77379812613877415105822880),(1081,106115154305177),(1086,96718234826099057001693225),(1092,3837292093290913759252),(1097,15089828501747556081668),(1101,1085491217536589974),(1116,3416151),(1124,1013428677844066463),(1125,14429905049),(1126,15384836788193312710676),(1127,31435650401713006385037329),(1130,716156463324733575),(1132,77378373745326065200660625),(1136,108203399286036679835312166),(1141,55012618830098828113281158),(1149,96716463925153882997776413),(1151,108203214755541699262930991),(1153,1540287703718486098),(1154,113260906135695),(1155,6198569909768155373588),(1156,29319919365771333220900886),(1159,6198569909768155373597),(1161,1148524020670759074),(1162,369325959327137821),(1163,3416421),(1165,1387141674270367769),(1166,195735887609933),(1167,3383639),(1168,117653515870233),(1169,186922815430681),(1170,3383607),(1174,1720444883153903647),(1175,3416445),(1176,508960089374687264),(1177,77077212197062438848536726),(1180,23689633797),(1184,11437373174605322559519),(1185,22817726484),(1187,3383679),(1189,436900846405025812),(1190,689133764974657566),(1191,1540278906014588959),(1192,3121521),(1196,1085473624411111560),(1197,15053466460350761779266),(1199,13208400242012188368966),(1200,314472437459624835183314337840),(1201,4685864838679824343071),(1202,140753059455191),(1203,531476438915268628),(1204,3121473),(1205,1477237859295035471),(1208,2892119),(1209,3137889),(1211,3800281511002621902856),(1213,1153061706769375391),(1216,2548021),(1217,1148518521434792086),(1218,27985248292),(1219,140200014766230),(1220,3416405),(1222,3579091736498750619668),(1223,35666890770368059538980896),(1224,3514721),(1225,1787965339506745350),(1227,115759001155155279460483110),(1228,13208400243661388660815),(1229,1400676112652476457),(1230,3449173),(1232,12282150975),(1233,14093884496543291547703),(1237,115154538245347964873359430),(1241,9408699757490346573864),(1244,262470492037476332793191841836),(1246,9445881489758954447001),(1247,9408852893621573304462),(1249,1148536666664984729),(1250,6198831172421740118044),(1251,3416373),(1252,2793781),(1254,2924885),(1255,1711427239008501780),(1257,140202632290463),(1260,113260906021007),(1262,53331682918420),(1263,3514709),(1265,7895931627206777421888),(1267,725163659088871452),(1268,1153027620231053345),(1269,767558491468895913001538101270),(1270,3383655),(1271,2941285),(1273,463909248217554985),(1278,9445818439365110866080),(1279,10939973686),(1280,2393485284176568275008929151631392),(1282,4501257784704677158937),(1283,3121509),(1284,20737638460),(1285,4501275800752655466516),(1286,38385793119740826197835814),(1287,77077876437487723801206937),(1288,4685765762786892644384),(1289,38386973693346595209527327),(1290,7969754636151019479173),(1291,2109531549725444889065969911332881),(1292,4501275800752655581220),(1294,711652310518341665),(1295,572010484828651540),(1297,8296352310013454361379438493581316),(1302,3837359660480604667912),(1304,38386973693346595008200735),(1305,83572547723273),(1307,229255154516004),(1308,111527244034444843116969992),(1311,549492486222348320),(1312,11363464596172743024676),(1313,572010484829044756),(1317,93696104730989123407880230),(1320,195719982391337),(1321,38387896309796550079922208),(1326,96718234826099056733233193),(1327,3514711),(1328,554662425497783813180622635062),(1329,89464347826480609927438374),(1332,186922480082973),(1334,486442091439161376),(1336,77380144655275139454468253),(1338,29319919406308679548862496),(1339,1540282755446259767),(1343,193521630584864),(1344,549492487161872416),(1352,3514697),(1353,9445602257235269116061),(1355,10470227989),(1358,508963939074613277),(1359,208930026782740),(1360,2531348),(1361,4362510361),(1364,22817447961),(1366,32989107363860),(1368,15347943288499343622152),(1369,25502367857),(1371,1153049062989807768),(1372,9445818439364976550033),(1373,4685981958111276548134),(1374,7932964725840985636894),(1376,11363487114170879877149),(1378,12101573072442370629639),(1381,1711434936193818669),(1382,1013430327178879126),(1386,35666890738840112227147798),(1387,1080947480969355317),(1390,1387138925356941337),(1394,2150190453584585897409895756611588),(1395,105564390883353),(1398,4685765758938131988509),(1399,67077457723412),(1400,140202833617055),(1404,1477242807164608520),(1405,3416124),(1406,34156213156237183216386080),(1409,3025536274856025694228),(1410,122060287959063),(1413,96716463925153882192470033),(1418,3481929),(1420,71333560125763489279221905),(1425,1720444882952634419),(1434,4169428084752600719442),(1438,12618104421206980812825),(1443,9371909852130196578344),(1446,1080947483116970008),(1447,7896071247040891789365),(1449,11437445230550093045801),(1450,972865490711134229),(1453,193521630584926),(1455,35737685008413),(1457,4501442454829589061661),(1459,6912925718),(1461,196819494297638),(1462,62129319714869),(1463,14610298723676822274079),(1464,25502294076),(1466,4169401057654526443549),(1467,3416146),(1468,2891858),(1470,864776894657568821),(1471,314463067140644518311135330335),(1472,226506375299142),(1473,140200014766233),(1474,999917878961954969),(1475,549492487161913373),(1477,963862685005815845),(1481,8187953212),(1482,7248429116),(1485,104465886863513),(1486,252219172996694036),(1487,252219172996677640),(1489,7121298999746992775313),(1491,67076048199709),(1493,314470321470415540720478142508),(1494,725163654659670032),(1501,77380144655277888233537695),(1502,1153061707239137463),(1503,3137895),(1504,108202919607636518030991401),(1507,187473712513032),(1508,7969817686545936883860),(1510,38387564200834382403084296),(1511,196271013724220),(1513,8892344059559316570269),(1514,572004985458630681),(1515,1013430327178879174),(1517,57181181984804),(1518,9408924951217222000800),(1519,77379554359460933263442077),(1520,869298643609600157),(1521,69824491782164),(1523,21103786607845173499510295188161822761),(1524,1540278906819895303),(1525,486445940937900040),(1526,14647012062339038109700),(1528,69824827285535),(1530,1720444884563640382),(1532,7969961814378463568008),(1534,59380272168980),(1536,56630687481876),(1541,77380144799408473029337248),(1542,549498533670461469),(1543,77378373722804218773110941),(1546,77379554359460933129224351),(1549,77379554463065167451390111),(1550,4685765761687112384543),(1551,1144014369366417449),(1552,77380144799408472357863581),(1554,38387896242220013063675951),(1556,233100022153245),(1557,20737310740),(1558,1860087258330939479),(1559,3481957),(1560,972865490711134341),(1561,140200686108767),(1564,9408663684156731105303),(1565,14362132563),(1566,1080981565830127687),(1570,633902378027301561432032952454),(1572,96718234826097957221507104),(1573,13208400242012188368934),(1574,508963939074711605),(1575,631422266376334270451305169053),(1577,1080943079768596521),(1578,132506722246872),(1580,8191178623676855869590),(1581,9445602261084432236694),(1582,9445746396616225054880),(1583,3023129),(1585,25502408764),(1586,16106987561),(1587,16108036137),(1588,140753596252201),(1590,1085473625552068770),(1594,869299739899117598),(1605,12618104419006816657427),(1606,767558489956262898957153460249),(1607,4686004479957905686560),(1619,195720318353511),(1621,11806488200064876871712),(1624,7121262964898364047376),(1625,9371815281487770419216),(1628,14905446628855839596585),(1631,2785371),(1633,1153061707239055519),(1635,572013784035156033),(1637,1013429776952729733),(1641,869283249036984348),(1642,59487456041162078251922754660907933734),(1643,1153027619290603581),(1645,4686004472810878517280),(1647,572010483016794143),(1650,122408425186410819356295234),(1651,119688342092277903713206338),(1654,12581228962302216781874),(1661,279803768797861706863353208852),(1667,25502253147),(1670,15237870862240094011502),(1673,981897982156128310),(1675,1720444884563640414),(1676,886403455692537632954362814505),(1677,819740897712709653),(1678,119860593524838),(1681,195720049868877),(1682,9371914347487110922366),(1685,93695551342177711003418671),(1687,28317776302989068642133190450579977017154502541316),(1689,85768752504853),(1692,1711434935858372661),(1694,4685981960860727042128),(1695,557139212270719285252192338054),(1697,127558449897625),(1698,1783520567308533806),(1699,6198822165229935296552),(1700,1585320400517308441),(1701,35666890770368059538669590),(1702,500914421643819640010504582637496452988972),(1706,4686004471159463518237),(1708,77378373722804218773086353),(1709,100616857968790),(1711,56630352052244),(1713,140203907678424),(1714,9445881502955711504567),(1717,3416084),(1721,67103020796430335752716433),(1724,111225344864159681416273961),(1725,13577312605488510992461),(1726,9445881516150320652447),(1728,10470203527),(1729,11363464596172608782365),(1731,9445881514501254660255),(1732,208915732537373),(1734,1540287703248683030),(1735,118761685901462),(1736,1013416029299327124),(1737,2474746155116483258299711521964052),(1738,869283245211238428),(1741,11363464597822077575188),(1742,89464347867014655371411473),(1745,1585320401457127455),(1748,27984928821),(1749,1720444882952658999),(1750,233653200797704),(1754,126035018231857714196570165),(1755,572010483352510495),(1759,96717644530285399425548319),(1763,8302034750497363517593),(1764,16108085391),(1766,6715398562085380235401),(1767,1720444884228038750),(1768,11363487116369903132692),(1769,756683909819277361),(1770,89464347826477860678582289),(1771,11363464596172743024681),(1773,132506252402857),(1774,4169432588350617026568),(1778,8892199938872273248409),(1779,79171683098705),(1780,14094316844858177626215),(1782,981897982155816976),(1785,92362802389045),(1786,711652309847171095),(1787,9371765728147973546037),(1788,140200686051478),(1789,20737564732),(1790,13577312602188096593959),(1791,119687567058781688916320283),(1792,20737679420),(1796,16107503721),(1797,86871619387413),(1798,92363339276341),(1800,108203214755541699262726151),(1802,571992890495377456),(1803,262470492037476332792856092678),(1807,7969754636150751019143),(1810,1540287703248429078),(1813,1477237858892439631),(1814,59488916131983744046680402108340305943),(1815,77380661308242536427020448),(1816,999917878961954963),(1817,14020912637693596704804),(1818,77379554481079565961142425),(1819,47832514338845),(1820,123155503644693),(1821,119687567288493311217205314),(1823,11437373172956055117849),(1824,702645111599407137),(1825,195720049909796),(1828,69825498636343),(1829,193520556679200),(1830,972865490711109768),(1832,633902377990552192320443506838),(1833,96718751334929821461717024),(1835,314470925933212750347397169193),(1836,131951596797973),(1838,8264848494286016135264),(1840,15100870713),(1842,1013398437381013534),(1844,9408852893622244491421),(1845,186921070796837),(1846,1013398437112578076),(1848,132506252026009),(1850,1153061707239325911),(1851,140202833805527),(1852,77378373754328316653076637),(1853,1013398437112283152),(1854,1067410292868694024),(1855,111225344837137533896097839),(1857,46246947236024008235532309),(1859,118210453495967),(1860,262463237744585288282276012038),(1862,945851479941213921694813511790),(1864,77378373722800370482389145),(1866,8302007711304795758740),(1868,53332622893088),(1870,131948912238614),(1871,141295700721728),(1873,13577312605487772336169),(1874,140203907547305),(1875,100067437764742),(1878,77379554359468629844836509),(1879,400191671721587104591185749866147811090437),(1884,2150170653798176453410861072367660),(1885,1585320400987365407),(1886,1148518520561909790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e00f84db0795 0x2d5203fc01f15cd 0xddc31e8aad138a 0x6ac4128023020e) (w 0x21e403886170c5a 0xd520d5c01f10de 0xe646e9886d03c2 0x6cc0388a750252)) (q (w 0x10d2102c01f10de 0x364436861f0602 0x81427c84d1170a 0x2d44e188250366) (w 0xddc31e8aad100e 0x21bc43c80710046 0x1c5a102c87f003e 0x1c40d983e30aba))) (q (q (w 0xecc00f886f0732 0x2202105c01f10de 0x14c03181ab040a 0x1a7a029c07f0fd2) (w 0x26ca031c3770d0a 0x13e471d819901de 0x22e43a489031b1a 0x21ec438872f02b6)) (q (w 0x20940cf84a50886 0x3340df88070366 0x22040388377155a 0x21d443c840d07ba) (w 0x108400f886f00a6 0x6cc412819f1a8e 0x7c43781c70f92 0x201c0cf83248333)))) (q (q (q (w 0x21bc0e387c9037e 0x21e40cc82fd003e 0x666011805310ea 0x38ec18084151325) (w 0x3640828d4b10da 0x187443d807110e2 0x105422241ab894a 0x81625283011d32)) (q (w 0x21b4015854d1305 0x271410281ab1326 0x21c41bb863d155a 0x21bc43c887b00e2) (w 0x38ec0118825003e 0x220427c85050057 0x66420683dd131e 0x7c437887b10e2))) (q (q (w 0x129443c861d0886 0x7c1e5805310ea 0x6661bd802280a7 0x21bc0388053016a) (w 0x1c40cc4053803e 0x66605a801f10de 0x89c0d5cd8f0a31 0x117c08381aa840b)) (q (w 0x8120d5c4db00a6 0x185c1d7420580a6 0x434105886c844f 0x22040a3820510fe) (w 0x136c0d58825044e 0xf2c00f886f10f2 0x14ac2394147803e 0x18c09c41ab8872))))) (q (q (q (q (w 0x9f45b74063838a 0x6cc53a81290486 0x331c440412986ee 0x7c437887900b6) (w 0x3cc4c9812880b7 0x4a61bd84a515aa 0x21c4094805b1049 0x7c437887b00e2)) (q (w 0x8c27c88790c3a 0x16e0a3887500a6 0x209428281290045 0x21bc43d807110e2) (w 0x4a643c861d003e 0x7143f488d50e5d 0x7c43781c70f92 0xd8c05042058252))) (q (q (w 0x814034807902e6 0x1504048811102ba 0x51c43a805b0252 0x6fc403819f0332) (w 0x7143f481c70f92 0x2820aec01f10de 0x12320b9c19b0562 0x1164440852f0cba)) (q (w 0xae413c886d06c2 0x201c00f886f1082 0x14bc2f7848c8337 0x34ac16c42058cb6) (w 0xf844368b71082a 0x1834102838f079e 0x15141d8863b168e 0x1c5c37c875d0f5e)))) (q (q (q (w 0x11dc38c8afb13be 0x66c13d8289014e 0x23c011837b017a 0x1e40b6836902e6) (w 0x2104038801700d2 0x1f2400f886f10f2 0x1294094880702be 0x2cc397408f90ea)) (q (w 0x23c6a38197011a 0x1fa40e387c9033e 0x201c28c815f038a 0x4a400f886f037e) (w 0x664029815d10ea 0x1d72029c05b028e 0x392c015408d9172 0x4a40ba887b10e2))) (q (q (w 0x2204252861d131e 0x21bc43c840d07ba 0xae43a808d003e 0x14c015807f0fd1) (w 0x1cda015c14700b6 0x1ec454f405381ea 0x1ac40b4405b8e8a 0xa1c0a2407f80b6)) (q (w 0x23e26c81aa811b 0x1a32059c06f0a95 0x63c04a41298cda 0x51e1808d82812b) (w 0x39e20aecd810705 0x138c28b416d98b6 0xcc437085b082e7 0x183c2be418f8602)))))) (q (q (q (q (q (w 0x66e26583308333 0xd1c52583a5031d 0x2b720c7c2070406 0x18b450242058412) (w 0x11c129822e8417 0x2392023c14d067e 0x16641e988e30aae 0x204a117c66d11ba)) (q (w 0x22c4718a7106f2 0x21d406e8e6111ca 0x19b401188dd045e 0x215409089e3072e) (w 0xc62117c8db07b2 0x8d61bb860d1bf6 0x1d6a121c60111c1 0x13b434442538676))) (q (q (w 0x281c4e742638a3a 0x182c5c3426d994e 0x271c497826484df 0x47e08f812e84cb) (w 0x157a13dc62d0a1d 0x22e43bb41d383a6 0xcc213ec5c11782 0x962078c21d01e2)) (q (w 0x317210ec2611b9a 0x9fe217843909ea 0xa26334834b11c5 0x15ba158c21f0e9d) (w 0x162431d87ab0eda 0x18b41bb8b8b0aca 0x1b6a15bc8dd10ea 0x153c2a4847f09fe)))) (q (q (q (w 0xb6654e88e285af 0x159408d88751ce2 0x160c117889f11ba 0xb860908541072e) (w 0x37cc738856505b1 0x34c011881305c2 0x227c0a78583016a 0x22c44f1822f072e)) (q (w 0x13742a088dd0242 0x219427987d485c3 0x34c54e8812864b 0x162c0118565064a) (w 0x23747308e7111c6 0x2a72194c2e109ba 0x204c198c58b0aca 0x39c447180d30046))) (q (q (w 0xa04409433b91ba 0x53c43281e50faa 0x137473888e30676 0x8a140c32905c2) (w 0x53c0f2881306f2 0xa0443a832909ba 0x1bc46178a508653 0x34c01188130dda)) (q (w 0xa0443a8329016a 0x2392140c8dd05c2 0x285c1c783a1188a 0xa241bb88e3035e) (w 0x22c41a588311716 0x21541178e950046 0x3984010800309ba 0x150400288510faa))))) (q (q (q (q (w 0xa0403688750b1e 0x2e2c4bb400591ba 0x2374002889f0046 0x1b47308875009e) (w 0xddc3e340058502 0xd2c44d88e28043 0x21d4010889f050e 0x861ec800511ba)) (q (w 0x1e2441f81270fa9 0x16b419280b504ca 0x137446e828706ee 0x49e73888e3000a) (w 0x2d414282351b25 0x13741bb85ad064a 0x187c73888e30aca 0x49c44f830111ba))) (q (q (w 0x204a010c0230042 0x1ce4192833101a2 0x1426e8023045a 0x1673888e311ba) (w 0x1444f83430045 0x43a002c0211cc2 0x238a010c8751cc2 0x8c0108e710aae)) (q (w 0x227c33689e311ba 0x150400288b1045e 0x39c416c88128043 0x23742b288551cd2) (w 0x4842a083970b06 0xe8c1d38e88821f 0x1cac078811b0b72 0x21d4730826b1336)))) (q (q (q (w 0xc045788831021e 0x187c01088e50046 0x14458822f113e 0x150446e88bf11be) (w 0xe243bd8242800b 0x380418c40218dfa 0xd0c180837708c6 0x236c090802301e3)) (q (w 0xc8a087c8b1000a 0x237208dc58b0b5a 0x1742093c02316da 0x7d42f48785042e) (w 0xf1409e84530faa 0x1c8c3ae87771a56 0x161c2b28afb0df2 0xddc09388e306f6))) (q (q (w 0x43c01183430602 0x22c400288db117e 0x35a087c8dd0c3e 0x1bba093c1bf090e) (w 0xbd413081af8402 0x32c09388e30b32 0x1254482412786ea 0x9c24f85930142)) (q (w 0x80437780b5011a 0xbd42f4826106ee 0x49c40981e10b32 0x22c4087889f00de) (w 0x2372013c00511b6 0x286471808d8236 0x182c5bc4027804e 0x71c1bb8a3f078a))))))) (q (q (q (q (q (q (w 0x9c3ea84891162 0x9e011800511b6 0x390a087c33111b9 0x8046148127985e) (w 0x43c47189590b0e 0x204a116c02711ba 0x2aec6aa88e31bca 0x19cc10b838f0c2e)) (q (w 0x37e419f833d11ca 0x1446d88dd10aa 0x8be01388730046 0x78c748862503f5) (w 0xa1c036822d1026 0x9c0118855045e 0x34c1168812846b 0x8c11782870276))) (q (q (w 0x8044ac413b846a 0x30bc097856f11c6 0x15942c384b90e82 0xaf44fe422d91ba) (w 0x8be17981e30852 0x30bc39288670439 0x12e411687410286 0x166411788130196)) (q (w 0x238c01182f30cd6 0x9c42a85870236 0x282116c8dd0aca 0x9c09d822d08ca) (w 0x245c5288022804f 0x163c24480890e46 0x236c0f687d511ba 0x2260138875000a)))) (q (q (q (w 0x32e2050c3771401 0xb8c3cc875d05ae 0xddc5c584410cea 0x163c04e8023169e) (w 0x22fc46f80891162 0x21d400288db11ba 0x8a044c19f004e 0x6ec38b89c71582)) (q (w 0x7543ea82cf0692 0x75c458802710ea 0x22441881cd1026 0x2245c18830813b) (w 0x8a04ec09d113e 0x9c04e88e5056e 0x22441881d71162 0x2762e08d788113))) (q (q (w 0x1dc418b89df078d 0x21d446e8a5105c6 0xddc7068b8b004e 0x21d446e8589004e) (w 0x6ee011813b804e 0x8610f802116a5 0x21d446e8b8b00e5 0x2d4a039c0270046)) (q (w 0x92c1c786c9124a 0x1f541c3805f07ee 0x215416082f718da 0x2392116c21f0b1e) (w 0x37cc11681851426 0x227c418821f0046 0x238c3358de501ce 0x1446d88dd10aa))))) (q (q (q (q (w 0x22c4044802710ea 0x1603988130376 0xce462c80430339 0x10e1dd8027820a) (w 0x2ef2002c08d0009 0x91c44f8bdd0aaa 0x3a9455b8e691026 0x1fd433280230b32)) (q (w 0x143fa83bf10aa 0x1ea2039c8e31162 0x80c10386110a72 0x39fa044c31f0632) (w 0xe0434241bb858a 0x3ae0758132845b 0x4ce0dc8381017e 0x8be28185c1191d))) (q (q (w 0x21da11ac21b06f9 0xc434042478056 0x416082816c8063 0x1c12132c65f1101) (w 0x4341aa814d0e22 0x9ae01185a710da 0x1062140c0c70659 0x95626b8bd704aa)) (q (w 0x1072121cdfd0485 0x10e412a428588fe 0x4e662f813884ab 0x17043058de9066d) (w 0xa2600f886e850f 0x79403e826b04c9 0xaac27987e90f92 0x21bc43c807109ae)))) (q (q (q (w 0x7e1238023003e 0x9964c48e6b1309 0x1462135c58710f1 0x21fc3348c0b1842) (w 0x21dc26b8255003e 0x13ac28642b78056 0x7943f4802300e2 0x19a403e87c9056e)) (q (w 0xac43b801f10fe 0x3abc511401f8512 0x14440c9842d0d8e 0x8a4440862d0a16) (w 0x12fc6c68c8b10da 0x10343f48671108e 0x21c443d826b01aa 0x21e42b2861d094a))) (q (q (w 0x36c123801f10ea 0x161c0938740803f 0x14144a5402b8972 0x10344b34071894a) (w 0x185c6ed87f50a2a 0x1f8454b82c30ff2 0x47c3ff8bd30046 0x1fe203ec7e70ff2)) (q (w 0x2acc3d2894707da 0x29c43f040d58c5a 0x185c529819f034e 0x14243f3866b0ff2) (w 0x1f43fb80d50ffe 0xeec40087e30c5a 0x384203ec38f077a 0xc14103808915ca)))))) (q (q (q (q (q (w 0xc7c30386110606 0x329a044c58f0632 0x6401840d58b0e 0x22ea00cc427083a) (w 0x159c69c403195ae 0x271c4978db51482 0x36e25283770c5a 0x72c241809b083d)) (q (w 0x142c25e86bd0e62 0xf842e389a301de 0x1be439187b707c6 0xddc06680db0e2e) (w 0x392439f862d174e 0x12941bb8b030812 0xfe01f84b08137 0x35ca01bc0370845))) (q (q (w 0x98400f40db83aa 0x49e3a5874081df 0x17b20c9c4870955 0x24b20e5cc3100ce) (w 0x7b421f42078f6e 0x20540d187d68453 0x23ba0dec1bd1066 0x19c00f42478cc2)) (q (w 0x13e44e9883484c3 0x1c62438b5b00e2 0x26345ee81ed1bcd 0x49428281a71146) (w 0x7c17989bd106a 0x198403888f50ede 0x26243ae873b123e 0x8c06584a50966)))) (q (q (q (w 0x101c0bf801e80e3 0x1c44738d430ede 0x1612038c4a50046 0x4840428d4309ba) (w 0xa6c47a41258cc2 0x2c4451417f894a 0x45400f817f14e2 0x8c038881703c6)) (q (w 0x23c43308121010a 0x2c624386cc80e3 0x17cc10e417f80e2 0x1d141c080cb0b32) (w 0x9cc2578803003e 0xf0c41d82ed030a 0x48404283c11226 0x5fc0388661094a))) (q (q (w 0x5fe01183010642 0x5fc38384f90d21 0x37cc39b417f80e2 0x1a42135c301003e) (w 0x5fe038817f0a0a 0x13e408a85fd1015 0x2141398691003e 0xaa2144c6610242)) (q (w 0x247c48184f90bfa 0xa2406584b30e76 0x1c4252802302fe 0x4a42c1830c82ff) (w 0x4a645081f11a86 0x4a40a3832716d5 0x2c5448184f90bfa 0x1d0437a891f13da))))) (q (q (q (q (w 0x12cc60087450e76 0x129401183810196 0x4a60bf8071081a 0x200c08a8273003d) (w 0xaa607a8b668513 0x198409080850512 0x3d408a826a8513 0xade0118833102a)) (q (w 0xa2638383c30511 0x454738812f1039 0xf0c5a982b7003e 0x4840428023071e) (w 0x245c3a887010cc2 0xa2427c89030e92 0x1294038817f0252 0x2141ef8124857b))) (q (q (w 0x87c6ea41258242 0x7c6f987d718ca 0xadc08a878b01ce 0xfe41608125102a) (w 0x240c3a886d3057a 0x214011828909f2 0x1c433084a50242 0x1c60bf812919a6)) (q (w 0x20546f28e9100ad 0x198409080851142 0xef4405405799a6 0x15c092818507f2) (w 0x5fc0948cd300e2 0x15e09080850cc2 0x11dc28a8c2d1701 0x103443984e91006)))) (q (q (q (w 0x12ec40b880b103e 0x60a038cd430b06 0x373c4548e7114a2 0x1d2452f89170f7a) (w 0x22ac092c5151206 0x2a4c60788291146 0x129409080850046 0x1294092412980ae)) (q (w 0x17c5e641259146 0x39c00f87cd1152 0x49441483650f16 0x8c45188ab081a) (w 0x49602b8121010a 0x4946f28e910ac1 0x21403881290582 0x1c626e80570242))) (q (q (w 0x49640b808b103d 0x23bc6f2808b11d9 0x1c447388a1102a 0x15c090808519a6) (w 0x19cc63a810480e3 0x2141288b350a0a 0xa62045c4bb0242 0x33436983150622)) (q (w 0x1d9c238840f017a 0x140c18585dd00be 0x23dc3ec862d07d6 0x113c00f8e090116) (w 0x21401184b71d22 0x176c02b84a50242 0x944455408b890e 0x22e02b808b1146)))))))) (q (q (q (q (q (q (q (w 0x41628186911145 0x64c481897107c9 0x4146f2844f11ea 0x214045871f0a06) (w 0x1c402b84a50242 0x205c2c0881e8117 0x4140f1808a820b 0x8ba038c07100ae)) (q (w 0x205c40f881d0c3a 0x22e0cf81e319a6 0x130c324803501f1 0xf943ad891f128e) (w 0x23c41858213090e 0x177405e80cd04a2 0x12dc30c862d0a06 0x9a01ac4a50242))) (q (q (w 0x1414339809918ea 0x22ac59a858b09f2 0xf6401a8e9f11fa 0x22c25284bb0046) (w 0x9e02b80710cd6 0x9c480858111e9 0x9e038866b00ae 0x13e428a80431065)) (q (w 0x239c2c583ef0132 0x19b433588ed11d2 0x22c01388a111de 0x15c038866d0cd6) (w 0xe042528be2804f 0x8c01380358196 0x10c19888f68087 0x10e011802700ae)))) (q (q (q (w 0x2404455851f1801 0x10c01a88ef11ee 0x9c01180cb00ae 0x115c2db8ca6806b) (w 0x12dc48184fb0b0e 0x1d0461789ed0242 0x1ebc6c488f70826 0x1cec48f805713be)) (q (w 0x1294011802714d2 0x277c3d78b71006a 0x8c013838114d2 0x392447b4027894a) (w 0xd601380570162 0x23dc25d86730d21 0x80410e40439c92 0x1bd42cc82f3063a))) (q (q (w 0x29a448a87451be6 0x207c2308369071a 0x10c0eb80e71776 0xd472489010cd6) (w 0x15c2528121010a 0x8c01383010642 0x39c42038900806b 0xc0425289151be6)) (q (w 0xd44778023004e 0x87c368404380ae 0x7c6f9848b00be 0xd9448082c10fbe) (w 0x1c61598a930f16 0x39c448b873d1201 0x3d44a7826b0e92 0x10c40f8071107a))))) (q (q (q (q (w 0x350c3368583081a 0x21401188ef11ee 0xd401380570242 0x20ea038c5570087) (w 0x10c013807117e2 0x250c2b28cec80e3 0x22e252881d0196 0xd940458ba70249)) (q (w 0x15c090808500e2 0x18b431080230602 0x9c01a80430226 0x205a02bce710cda) (w 0x2fc4203883506ca 0x19b4738805711ea 0x129409080850046 0xa5a02bc043004e))) (q (q (w 0x1dec3de85790aea 0x1d243a68a5f1b6a 0xd5c28a83ab16fe 0x10343108301094a) (w 0x2642c588ec80e3 0x22e47488e701ce 0x20cc0458ba71029 0x21402b88e700e2)) (q (w 0xd401180270242 0x9f202bc0430c5a 0x39c476858d081a 0x2144738833102a) (w 0x9dc00f80350242 0x15c6f989150086 0x8c0138301094a 0x92c46686ca80e3)))) (q (q (q (w 0x36440a680b5009e 0x137410f826b01b2 0xc046f98d430b06 0x166a045c01f0046) (w 0x19b409080850566 0x26602b80711a86 0x2d41c784171285 0x3641608d9107f2)) (q (w 0x87c135840d0116 0x10c08988170117 0x160c3368915006a 0xc0400f80711a86) (w 0x129401380571be6 0x22c41a40f98046 0xd408980f90132 0x15c6f98277003e))) (q (q (w 0x9c02180230602 0x1c46a185830cda 0x373c5df8bc0804f 0x393201ac5c10b1a) (w 0x52021c1010bae 0x43437b817d1862 0xc1c002405789b6 0x11bc00f4071804e)) (q (w 0x136c011890108ca 0x233a045c027000a 0x11940c2801f037a 0x150409080850fe6) (w 0x4ac31585830912 0x136c3308e7509f2 0x35aa04cc027000a 0x151c40e875d0196)))))) (q (q (q (q (q (w 0x20ec2b081b1022a 0x39d409584f90132 0x8c244808b0cc2 0x1426d8121010a) (w 0x1f0a045c071004e 0x1fcc3e68185121e 0x1194315801f01ba 0x1f643ee87df0cd6)) (q (w 0x21401180710116 0x9c00284db0242 0xe3c4cd8b5280e3 0xfe440588170117) (w 0xbdc00f80dd030a 0x484042802308ca 0x207204cc66103da 0x198404c8561022a))) (q (q (w 0x1426d8121010a 0x22c00f4099804e 0x19ac23283f90e3e 0x26447b89011966) (w 0x1426d80230242 0x22e0f68097004e 0x5f461882290bd9 0x22a04bc1ed09b6)) (q (w 0x9c00284db013e 0xf7c475409980e2 0x19840a08561071a 0x53c01483071202) (w 0x43408085ed00d2 0x5740908085012e 0x1c40f6809902ca 0xa6013800509b6)))) (q (q (q (w 0x3763ab82090055 0x13428984690129 0x374026cc3100d2 0xd8402182790526) (w 0x7c1fd83f9071a 0xa4335846505ee 0x2640b280cb02ba 0x214011807103da)) (q (w 0x9c00284db0242 0x1360f6804c8053 0x13420289070ead 0x57402182790526) (w 0x594065838d06c2 0x22c00f83fb07f2 0x176c335846505ee 0x136c09080850046))) (q (q (w 0x1360f68027000a 0x387a034c66d048d 0x207c50a85ed1a4a 0x24040f883310086) (w 0x158401188f711de 0x1426d802900d2 0xcc44764043804e 0x454038c8e7102a)) (q (w 0x8c2b080430a4e 0x1a426d8121010a 0x10e01380050052 0x6146f983791029) (w 0x21429387f31142 0x7c31580230242 0x1a402184650e86 0x9c00284db0052))))) (q (q (q (q (w 0x82402f89768053 0x23dc60f87df1156 0x13400f87430052 0x136c011804308ca) (w 0x38d2014c027000a 0x3474021c4ef092e 0x239c40b82551816 0x37cc1bc8cd30126)) (q (w 0x119400f866b0046 0x136013800509b6 0xde468980431015 0x7c473082551816) (w 0x7c011804d1142 0x136c33584650e86 0x61a021c027000a 0x7c6f9809311e2))) (q (q (w 0xda43d6863a809b 0x29440f683fb185e 0x13445187cd1962 0x1d0c021820908da) (w 0x176c3358465003e 0x1426d802307b2 0x10e014862d004e 0x136454811b1145)) (q (w 0x23c4473811d11e9 0x19b43a1804d0126 0x136c01182330ac2 0x1360218027000a) (w 0x12e425180b500b1 0x1eac3db899d125a 0x166316863b15f6 0x25340a68067088d)))) (q (q (q (w 0x24b425181e3142a 0xe04132881d0f6e 0x5dc47a858700b2 0x9c00284db0046) (w 0x13400f80430052 0x173c0be81ca80b3 0x19e26d81d7020e 0x22e26d810102f9)) (q (w 0x20ea04ac10b1c3d 0x26641a88330aae 0x59a059cccb0165 0x88c11286791bfe) (w 0x1acc19a84a90d5a 0x68c04386fb0e5a 0x16e405987dd00ea 0x11ac13684f90886))) (q (q (w 0x2d401283810aa2 0x7ec06c881d04fe 0x17b400b8c31142a 0x9542b28587012a) (w 0x23d447c81f10cda 0x136c09084b711da 0x8c180808b0c5a 0x16404c83ab0c36)) (q (w 0x14026801f00ce 0x960148043004e 0x28540928d330895 0x19b42ab80950bda) (w 0x190426d802303e2 0x1404580430052 0x16b4026801f004e 0x47c47340758b22))))))) (q (q (q (q (q (q (w 0x2641d5802500ea 0x7c033802900b2 0x9c0028043009a 0xcc46698056804b) (w 0x27c03a88e71142 0x9c00284db0046 0xc542384057804a 0x14240c9815106ba)) (q (w 0x11c6a140598c5a 0x25c02c88ed03e2 0x20ec2c3810d0d72 0x9402b88f51152) (w 0x8c026801f00ce 0xa4013800509b6 0x97400f40258086 0xe5416486de804f))) (q (q (w 0x394c1b583e307d2 0x10e0dc8a3e8053 0x2372023c5b31a79 0x6cc401404d8c3e) (w 0x14c42354057837e 0x188402640598a56 0x19e32f80c0809b 0x175203ac3451bad)) (q (w 0x199c1b340878782 0x25e0f3844e812b 0x1a6204cc34d0e25 0xd3c52e40b38c32) (w 0x3762c681ba8183 0x148207cc3510555 0xd1434d410183d2 0x44e0a1813e820b)))) (q (q (q (w 0x282010c3450041 0x185c10c40a18686 0x4760638792822b 0x7a08fc599003d) (w 0xb9c00f412585ca 0x4fe174801e8253 0x7a0a0c2dd003d 0xbcc00f414385e2)) (q (w 0x5f617a801e82a3 0x7a0bfc2df003d 0x1b400f406f80de 0x1ae035801e80db) (w 0x7a032c065003d 0x96400f41838456 0x61e12b801e830b 0x7a0d1c25f003d))) (q (q (w 0x185c13d401f84b6 0x18e1a880628363 0x15945b589ef0add 0x26147358afa8377) (w 0x137462a41bd9312 0x2d40d741cb823e 0x1bc0ea814f01de 0x26441e28ded02fa)) (q (w 0x8c1bb8c630f5e 0x197439a8227105e 0x9439987570c56 0x10f4218811f086e) (w 0x72c3c18121010a 0xa1422b41af8bda 0x1ddc28084fb03af 0x161c0de86910e46))))) (q (q (q (q (w 0x1ce420683dd0046 0x72c3c181af09b6 0x1d5c2f6801507fa 0x1ce200ac0250e66) (w 0x543ab84db04e6 0x78e0fe8074835f 0xb41af41e786ee 0x2d9c39f87a31112)) (q (w 0x1f1c30b8209094a 0x1d5a016c34f06ee 0x10120f6c01504e6 0xddc0f6813b03c6) (w 0x1ccc00a81af0046 0x48401280850eae 0x540b58764802b 0x3542728426810b))) (q (q (w 0x4ee0778c2f009e 0x12e439182010e82 0x19ac2c384eb0056 0x31c551873302a2) (w 0x17b408f80150eca 0x19a44b240158eae 0x560428014835f 0xce41f9818317c1)) (q (w 0xc8408c83bb13fe 0x60e00a8022810b 0x7b63fc80251169 0x7c609f817f04f1) (w 0x1b2c02a80370491 0xddc6e840378e46 0x1bd43d78e3283f7 0x60a0fec74513be)))) (q (q (q (w 0x26009800f0012 0x3e053803b0149 0x39340a681090305 0x4c01e81828027) (w 0xf606881828027 0xf2053c06f0299 0x4340a681490e22 0xef41fc403d9862)) (q (w 0x84e08f8d628213 0x3a3427c821719a9 0x17044f689470ab2 0x133c022819c8433) (w 0xe8458587d6843b 0xcfc10b87748447 0x984036878301fe 0x239c2c3840d009e))) (q (q (w 0x23b408f802681ff 0x30bc5b5812f042e 0x80439d874113da 0x52c05a8d5f096a) (w 0x239c5b384a501b2 0x98472e422981fe 0x53a115c149029a 0x40c34b8e5d00da)) (q (w 0x20544f388330456 0xd0c180874703ba 0x8a445084a50046 0x239c20680251166) (w 0x3bc75380268207 0x77617e88e6804f 0x1aba114c2a911cd 0x1b04716422f834a)))))) (q (q (q (q (q (w 0x3344f688388467 0x8c2b78d5f0ed2 0x91e2c385650402 0x92e08f813f01dd) (w 0x95e125829b11d9 0x2d9c07980ed048e 0x2bc477886101fe 0x230c41982291142)) (q (w 0x187401288b310b2 0x77425288e7081a 0x2dac4f7812e81db 0x8c4130824b11da) (w 0x3ce13388e7042e 0x4fe08f813f0309 0x29dc22a8cbf0ea9 0x24bc48f8791031a))) (q (q (w 0x1c8c3908a911312 0x1f5c16a848b084a 0x23a4461804f00de 0x162c0768175081a) (w 0x8c601288b311ce 0x61c09484f30fad 0x3cc09f88ed0462 0x239c32089871142)) (q (w 0x3b40ee80251166 0x4fc29e88ec8253 0x22cc47388a101e6 0x3ce09488ef004a) (w 0x162c1f685c1132d 0x23b407f824a827f 0x85c5cd838f027e 0x4a447780f3067e)))) (q (q (q (w 0x774473840d0c3a 0xd0c04d40f381da 0x743bf409b8736 0x23a40118b6b06ee) (w 0x85c15c88a111ce 0x3b401288b310b2 0x30ac0fd401d81e6 0x3fe01288b31d06)) (q (w 0x22cc47385a70461 0xf244774129804a 0xb040bf8e150226 0x4a4476811f030a) (w 0x984037878302b6 0x21643a3881501fe 0x40c25280251166 0x3cc076817503ba))) (q (q (w 0x228207fc023003a 0x3cc00e80ff0682 0x7607681dd10b2 0x239c2b2858717b5) (w 0x7600e8201094a 0x19dc11489ed0465 0x2f474187690066 0x2d9c6af856f0376)) (q (w 0x80401185650b0e 0x239c206861d1186 0x1b400b81dd094a 0x95c4304017803a) (w 0x187442c80af11de 0xce25288e7081a 0x23b2057c24b0571 0x20cc05780ed853e))))) (q (q (q (q (w 0x9445988590066 0x5c00e806d03ba 0x9c08f80ec8067 0xc03680170066) (w 0x10344f94003803a 0x239c1398002802f 0x7603781448007 0x2fd2013c36f1b35)) (q (w 0x3ae2019c39f0b9a 0x191c4af8d1711fe 0x18b430b85651756 0x16e4106856c815f) (w 0xdfc2dc8bcf01db 0x6c341807681e7 0x1de0b3816902aa 0x51a07fc4910aa5))) (q (q (w 0x302c00441038702 0x98403680148227 0xa2c14880ee80db 0x51600188da8253) (w 0x51e0ec8529141d 0x220adc2170d69 0x23c07f81e50892 0x23e291866309b2)) (q (w 0x44003800d0305 0x26244978a9e800f 0x460a18ba2801b 0x7ac1fc81411d59) (w 0x50607182cc81ff 0x1b20a2c1450fed 0x2b1207ec14f01fa 0x2c144f5417f8822)))) (q (q (q (w 0xc2425487948307 0x4e61880128377 0x298c12682a1005d 0xda458c402f8412) (w 0x8361bb8a1883bb 0x12602280490831 0x61e160804f030d 0xbfa084c6650211)) (q (w 0xddc5be40418082 0x20340d3882a8453 0x3624401405780ae 0x8c608c87e2834f) (w 0x23da04ec4870139 0x5ac3e0423394a2 0xe429983d0848f 0x73c08c84950122))) (q (q (w 0xa42164039800e 0xa627e847f0a86 0x922048c2091309 0x231a02ac0550442) (w 0x434118424990ae 0x92e083814c8463 0x1be0e6806f09b6 0x20ea125c1cd0495)) (q (w 0x1be3ff87dd00de 0x330a126c4430011 0x121c19542578cba 0x136c01e425985a2) (w 0x73412dc10d007b 0x95e29a825684bb 0x279c0f087150445 0x2284086825b0432))))))))) (q (q (q (q (q (q (q (q (w 0x136c0b286171092 0xdc2111c58d069e 0x1c0e7852d0082 0x734083822a8083) (w 0x80451b8450839f 0x1b40d180ef042e 0x239c2b2808b0b0e 0x385416084db0602)) (q (w 0x20cc08f8d6311de 0x232c45084db039e 0x124c24c80088347 0x1f8c1d08e56839f) (w 0x7bc053422b8ffe 0x19ac08f862a814f 0x1b3c0c7809884bf 0x185c37586f1124a))) (q (q (w 0x6b467d4099843e 0x2af46ad418f8a12 0x20d2130c82b0642 0x702132c8a303fe) (w 0x440c280ef00ca 0x246c56e83690402 0x132463440118286 0x19841de85fd067a)) (q (w 0x9ae6e486588383 0x179a042c1d10109 0xb4c24581a90272 0x494215413980c2) (w 0x9d20d4c007181e 0x4946ad42758a12 0x3532042c0850232 0x1a4c0b441199a0e)))) (q (q (q (w 0x1ac423f84890daa 0x1ec451f84fd0a0e 0xe046c4862d0576 0x9de504879682d3) (w 0x24242a4893917d9 0x1b6436e8ce5068e 0x11e438e802884f3 0x318c51f8a810f62)) (q (w 0x2e213dc3770c5a 0x31c55040b9847e 0x9f602282fe847f 0xed213fc0071225) (w 0x1c5494285800e 0xa2e0038c0e8513 0x91214bc0071829 0x1c46c4245800e))) (q (q (w 0xa86003843c8537 0x2f7a155c0070f15 0x1c21542b3800e 0xae60038bd2856f) (w 0x167a15ec007189d 0x1c6ac42c3800e 0x25600380948593 0xf3204bc007012d)) (q (w 0x1c06742cd800e 0x62e003818a819f 0xab2073c00701cd 0x1c0b642ad800e) (w 0x3fe00380fe82db 0x1382003c00703e1 0xa5400780a5057e 0xfe41dd82b70526))))) (q (q (q (q (w 0x19bc24e81f30536 0x87c51c8ea2801f 0x1512052c5970b82 0x9f40ce41f184a6) (w 0x7ce2bd854e833b 0x2b340ec81610339 0x11426c8e31021a 0x268459140459b8e)) (q (w 0x2ec064800082c3 0x1c0437a81fb0602 0x28340d287b1044a 0xdd41cd8aed18c6) (w 0x630f83430602 0x15241f887170051 0xd3c2bd868503e6 0xa606581bf06ea))) (q (q (w 0x1bbc141801b02d1 0x11e44b5401b80fe 0xe840a981b080ff 0x32614283f68177) (w 0x29602f82d30149 0x5340a480d100d9 0x19144b983f081a3 0x1d741278d6a8293)) (q (w 0xb3c0e383c50ece 0x1c5a0a9c58f00be 0xd0c1cc83e31b52 0x2820b4c3770366) (w 0x28630f821f0732 0xa0430086051725 0xdec1bb8da90df2 0xdbc11c41b18686)))) (q (q (q (w 0x1a3c360802e838f 0x31241c9839d06e6 0x1c743698dbf07ce 0x165c243854f0ece) (w 0xbe0d982d1069e 0xe8463189690181 0x85c0c340c186ee 0x312c57c85e70402)) (q (w 0x1e342e086170056 0x1d0472089ed162a 0x121c25c89dd0e76 0x74409280c8830f) (w 0x6b401f40c98512 0xe04021403f8a12 0x390406b88168087 0x89624389dc81af))) (q (q (w 0x121c06b858b030d 0x6e41c0801a81af 0x1ffc46988f9103a 0x4200dca9701ae) (w 0xaac4548629047e 0x70c41d87dd010a 0xdfc13c4011835a 0xd1c13b8c2506de)) (q (w 0xdfc10a40d78c5a 0x337c01f84b106de 0x22a4042883b0a12 0x444ee847f01ae) (w 0x234c47c8e590c2e 0x5dc3ff88f51176 0xbe43fc40118036 0x460088ad70546)))))) (q (q (q (q (q (w 0x6e473811b11d9 0x2402008c4d70022 0x4600888f70236 0x374162821b1471) (w 0x9a474388a2807f 0x71a06bc8b5106a 0x34f4556814909fa 0x35c01f862d01c2)) (q (w 0xd4c03082a3031e 0x121c1248c65018e 0x8dc3bb819881af 0x18f4377800d17c6) (w 0x37630b85c10702 0xb1401f81c915f9 0xdec556836f1372 0xfe36b86bb090e))) (q (q (w 0x1f411881d10339 0xd141a787ed0fde 0x92406e87e1007e 0x52402385c10ff6) (w 0x16d427e84f90c5a 0x38428487e31a7a 0x90201fc7f9090e 0x264c208817f0442)) (q (w 0x3840238ce7007e 0x1fec3fc85c10c2e 0x3194243824901ae 0xfc0b587fe807f) (w 0x11e5e384b8807f 0x67439d86331a19 0x12ec27c81730a2e 0x31c030804681af)))) (q (q (q (w 0x5e406b883281bb 0x251c2008dcf01b2 0x2aa43a2873b0d4e 0x120423d8b9f033e) (w 0x185c13488a101ba 0x31c1a980610b82 0x230c47488e711da 0x319426b803f0fee)) (q (w 0x20d2008c0110752 0xfe330897b0236 0x71401f811b1169 0xfe0088225035a) (w 0x50406c8df91151 0x25c40e40d7973a 0xc3c06ec8a900ee 0x1fc0d680d7068e))) (q (q (w 0x348c3ee897b1076 0x2c54617829d01aa 0x1d143a086a70d62 0x161c25c85650056) (w 0x234c47c80310cc2 0x31c008803f11ea 0x2734097401184e2 0x38671c803f8972)) (q (w 0x135c00888e711da 0x14d41e18e508023 0x36540bd87d68237 0x38c419811b03b6) (w 0x187c10f819b01b2 0x1a40e088a10602 0x1a61a988e70c82 0x23d4071c17711ed))))) (q (q (q (q (w 0x3624042881c8237 0x22a408b87af1076 0x12e4273875d13be 0x23e42c38565037a) (w 0x31c08d809f1202 0xbe440040858022 0x21408dc7f90ffe 0x22d415188f4810b)) (q (w 0xbe415188bc825f 0x46c042812f0062 0x1e346918118810b 0xdbc1bf8917125e) (w 0x29fc373875d0ec2 0x4662d68565090e 0x1f7208dc011013d 0x3541a3830f01ba))) (q (q (w 0x30bc06b807f053a 0x110c35386b1162a 0x1640d687450e82 0x20ec06384b90056) (w 0x234c330897b1cea 0xc447a858711f2 0xcbc00880850236 0x5ac19740318022)) (q (w 0x12e2018c0110062 0x1d8c0fc40599c72 0x22f445a80858b5a 0x376063803e81af) (w 0x46e0f581a901fd 0x2002071c0dd01c5 0x38e07187f9010a 0x34ba097caa31175)))) (q (q (q (w 0xd1c0dd8115004e 0x31c31686170602 0x17ac098402793da 0x1dc0aa805d0e62) (w 0x20741c081a102ce 0x19b4464811b1076 0x22a409788f911a6 0x3b4691820f004e)) (q (w 0x30bc229856f01aa 0x1bd435889ed162a 0x1cec3a087010d4e 0x161c2b284b90e8a) (w 0x23e44808617018e 0x1ffc47a88ed11a6 0x9e018801101c6 0x38673b80e111cd))) (q (q (w 0x9c0708e7711d9 0x222013c0310022 0x1ec410187f10dea 0x1a1431d8a0b0eee) (w 0x5ac01340898c5a 0x1fdc3368c6881c3 0x14941c7821c81c7 0x8ac2d782310f36)) (q (w 0x1fb41bb80c10112 0x38c3f7884905a2 0x1ffc3fb88010096 0x4407087fb0ff2) (w 0x2260138c650062 0x38e40348aa31165 0x9c01887f700c2 0x440448e770112))))))) (q (q (q (q (q (q (w 0x2fe40c48b848023 0x3c46db88a91076 0x12ec18389011176 0x1b401284db0242) (w 0x23ba013c0110116 0x9c47388ed010a 0x18f4037881c804f 0x1da018c34302d2)) (q (w 0xac02d826d0d62 0x2d441d8083103a 0x52c4c3819f03c2 0xc4454810d17f2) (w 0x1d7403f83c50fba 0xddc2c38afb0e46 0xc1c47a88f91176 0x1b409084b7004a))) (q (q (w 0x9c00d84db0116 0x39ec0a7401b8022 0x2ff441f8433016a 0x1e2430886030c1e) (w 0x18b42ae85ad189a 0x2db41bb859111ee 0x5e408e402781ae 0x7ec6d5855b027a)) (q (w 0xc041a1839b0b8e 0x2ec0b340318c2e 0x79441d80b5103a 0x2fe435b814b033e) (w 0x348c01888a9021a 0x1ac44f689470eda 0x1e943d587010dea 0x159431d80f30f62)))) (q (q (q (w 0x22ec31683770b0e 0x12ec01388f51202 0x1b409084b7004a 0x6c73b84db0116) (w 0x12200dc01109b6 0x41c0ea84cf01b6 0x20ac1c787cf09f2 0x9d401080a503e2)) (q (w 0x22d42e08487068a 0x20ac05a8bc8804f 0x153c28484b9033e 0x86439d875b0a8a) (w 0x185c0138899021a 0x319426d88bd116a 0x19ea013c487004a 0x2eb408385f1016a))) (q (q (w 0xa412c8171106a 0x136c47888f70736 0xc61a78121096e 0x1260df837503e5) (w 0xc601388490061 0xbc40b825d1069 0xbe25d81811146 0x27b44a38287095d)) (q (w 0x2743c487871312 0x1a60f0825a80b7 0x16c455881f0fbe 0xc4024802f02a6) (w 0x136c2438027069e 0xe3c009402798ca 0x1c54624887d033e 0x22841ba810d0432))))) (q (q (q (q (w 0x185c1118849102a 0x239c45988ef069e 0x22c01284db004e 0x76410e401398ca) (w 0xeac41581070a4a 0x8645a8021071e 0xe041148e6d04b5 0x8643d2862d0c76)) (q (w 0x136c0108899021a 0x9445a85c10c2e 0x306c3f288048043 0x8445e402789ee) (w 0x9a010cc65004a 0xf4022402783b2 0xbe086852503b2 0x6c00987d30041))) (q (q (w 0xac447a40138022 0x96a010c0251176 0x54c113881d175a 0x23d409084b70052) (w 0x22a401288bb11f2 0xa648088ed0042 0x4448080210035 0x69401e881c8043)) (q (w 0x20ec1bb8c1d033e 0x84454810d005e 0x240445d834f0052 0x6c00880250026) (w 0x136c04f88b28027 0x2d42f84021804a 0x39dc3e980208053 0x6cc050402189b6)))) (q (q (q (w 0xbc4e1883a805f 0x1944315402f91ea 0xc626d810d18ce 0x22ec26d802f11d9) (w 0x8401888a9004a 0x4426d80131cee 0x39c40b40118036 0x22d41a3820b04ca)) (q (w 0xc0419081ed11ee 0x22dc27388bc8027 0x82c40c84e68037 0x18f43f040218602) (w 0x3dc3f040218042 0x8654b8021068e 0x207c25c89c90205 0xa2454b80211bee))) (q (q (w 0x8619081510cd6 0x1594010801b0fdd 0x139a00dc0110026 0x81a010c1ff106e) (w 0x8601087e3037a 0x20046fb81591079 0x161c010402f8642 0x4c00d802f0aca)) (q (w 0x4dc41a40138022 0x228c0638e870972 0x6e0f688f7116a 0x22ac54b80f71015) (w 0x336a010ce870512 0x6b42848cdf19ae 0x1f1416481a6805f 0x1c8c4ef829d0f5e)))))) (q (q (q (q (q (w 0x20a406381bd0972 0x27a42a4402f805e 0x6f4284807d0eba 0x185c01787e30fda) (w 0x2c5409d402f8b0e 0x12e401587410402 0x161c0178801018e 0x47c0a8866b0042)) (q (w 0x16ac0ee880c8043 0x3546c4863b02fa 0x30bc3d787cf04c2 0x277c100829d022e) (w 0xac391875d0e82 0x161c06381bd0972 0x1fbc45e88990c5a 0x44009801b0042))) (q (q (w 0x61415785708027 0x390c06a82010b56 0x1642c38741185e 0x97c33584d711ce) (w 0x22ca00dc11f02a2 0x4c00d848f18aa 0x4e008811f0976 0x7b441a834702b1)) (q (w 0x61405480ee8037 0x174c4ad84a08043 0x12242fb85ff0032 0x32fc13f87c10522) (w 0x277c03f83f51572 0x1dc439187fb057a 0x26140638a97017a 0x84100802b0ade)))) (q (q (q (w 0x8ec00d85650b0e 0x5442a0865d0642 0x6e08f812b010e 0x8406382010055) (w 0x6c6b287ed1146 0x47c0a8825f010e 0x13c023401b8cba 0x5f42ff80ef08ee)) (q (w 0xa7406a87cf0b56 0x1d041008b15185e 0x31c2c384b90056 0x47c00d87ef116a) (w 0x49c010401b8cba 0x359402c85650b0e 0x97c26b88e7010e 0xbe32e811f02a2))) (q (q (w 0xbc24785271165 0x12ec009865d0036 0x5ac0f640138022 0x2a5c17b82c88037) (w 0x1fb4237802b048e 0x6a017c20902d6 0xbc00d40318126 0x4433580130062)) (q (w 0x1fb415c87e0805f 0x1fdc025809306f2 0x44017801b02d6 0xdb4009401b8026) (w 0x197429d40138036 0x2a0432189aa8037 0x284463183ff0806 0xd3c30b827b0c5a))))) (q (q (q (q (w 0xb0a017c3770b1e 0xc6296804105de 0x10b465585430031 0x390c18980af0c6a) (w 0x1db401984b9123a 0x1c8c3bb87b7133a 0x1eac25384a90e2e 0x2e4c07981bd0292)) (q (w 0x176c1bb862d18c6 0x159430b87fb096e 0x1fda00cc7f90b0e 0x2a8c4008019035e) (w 0x2a8c0094019823e 0x440b580188067 0x93439840418026 0x264c11880390062))) (q (q (w 0x1fc65f8a971c16 0x1fec25b802b044e 0x1bb43f040318ff2 0x7a40894039952e) (w 0x9543348039054e 0x1f0401887f709ae 0x2a444ef8d9d00aa 0x1dcc3b886d30dea)) (q (w 0x8241588a510fda 0x1043fc88010b1e 0x4c0088019069e 0x62c1c88d448033) (w 0xdec3f181b11326 0xd0c0b48d2b027a 0x1fec25b84bb0602 0x1ddc37c85870aca)))) (q (q (q (w 0x22018c37715f6 0x2c032806b0542 0x17fc2e981290b76 0x13e423b82cd0ca6) (w 0x1f8c50e8da30a9e 0x5f401887ed04ae 0x2bec3ae83c50f82 0x1fe432e811f06ee)) (q (w 0x12bc1bb84ac8017 0x1dcc3b886f513be 0x1fe4005834f14a2 0x2c00d87f68017) (w 0x4400980190066 0x111c6c0814a8017 0x20ac009c1070496 0x6f444c87b7125a))) (q (q (w 0x136c0368587105a 0x6601288b50116 0x6e01288b50126 0x1f3c05a81d51791) (w 0x2264104846f0056 0x9445a84db0036 0x87c518401b8032 0xc645a8301068a)) (q (w 0x2d8c05a82eb1019 0x11bc316802b0f9e 0xc444c810d0412 0x6400d882b0a12) (w 0x9426d88b5117a 0x36dc07888288033 0x22ac0b4883c8037 0x1b441680130036)))))))) (q (q (q (q (q (w 0x22c09084db0976 0x2eb42f8401b8032 0x67c0144031816a 0x604451802f06f6) (w 0xa61a784bb05b6 0x2ab40a9863d0061 0x136c01488f706ee 0x5d400c801b069e)) (q (w 0x184c1064029820e 0xddc31682091726 0x2eb45e4402f869e 0xdec31e8781016a) (w 0x136c0ba802906ee 0xa600c801b069e 0xbe00d802f0031 0x11843ef810d05d5))) (q (q (w 0xdec0a988ab016a 0xbc47b883d02d2 0x6400d834f0052 0x19a4013401989b6) (w 0x4a00dc45f09b6 0x4e04584db00da 0xb6c05a89e714c1 0x4c1a7837b16be)) (q (w 0x5d400d88ef1166 0x4e00c802509b6 0x20b440a80011141 0x23bc47388b30346) (w 0x9426d84bb0396 0x600c8121096e 0x175c1bc8e6d0299 0x12c0498899021a)))) (q (q (q (w 0x9426d88b51166 0x67c01e88168037 0x4341d08c1d11f6 0x1ec438e88a3106a) (w 0x1db4528837718c6 0xddc63187ab05b6 0x64009801b069e 0x30c400a40138002)) (q (w 0x7bc086803d02ba 0x367408287df1156 0x1da410486d313da 0x23bc2c782330ee6) (w 0xd3c00988f711fa 0x136c00c80010036 0x6cc22e40018116 0x228c41a83010732))) (q (q (w 0x203403488988027 0x1dcc3bb80cb020a 0x294404887cf0056 0x22dc2c3846f0412) (w 0x4a00cc025116a 0x78412d85f1020e 0x19ec3ec80b51a66 0x84c00c834f08de)) (q (w 0x62009c4db0002 0x136c000821303ce 0x4440b1401b8026 0x5422180790012) (w 0x32fc083810b085a 0x277c0fa85f100fe 0x1dc401b81e10e46 0x2d468d87cd0122))))) (q (q (q (q (w 0x11bc2c78a510412 0x22c09084b70cf6 0x641a785410356 0x4c26d80010426) (w 0x4e00d84bb0302 0x12c4cd861f0305 0x22d445988990a46 0x23c1bc8816802b)) (q (w 0x232c00a834f11ce 0x6626d8213004a 0x22841bc808f1015 0xd3c00c837703c6) (w 0x84c4658013002a 0x2c01284db0002 0x33c07f40018022 0x56c07d400b8192))) (q (q (w 0x4620685c113da 0x2cf41eb80b30479 0x4e285891f128e 0x1b4c09a83150715) (w 0x18a00ac0610d4e 0x38ec2168475016e 0x71430e80ab0a02 0x8d42bf4019881a)) (q (w 0x1d1430887770dea 0xe0449189150d0a 0x4b200dc4a5018e 0x12946064027871e) (w 0xae28a81908053 0x271c48f8e250631 0xbe09a869f0d3a 0xc041a2821f0ed5)))) (q (q (w 0xce3d38d888063 0xe6565895100f5 0x121c2a280511669 0x6fc137898e807b) (w 0x1160b781fa8083 0xb1a024c5971a31 0xe0451f40518b2a 0x205c128881e80ab)) (q (w 0xcc4094059903a 0x22d2019c8e311ca 0x240202dc8bb04a2 0xe0415d88f7007a) (w 0x18e000803300b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,123155570753623),(2,14362550358),(3,132503634845736),(4,14631420108),(5,9445746381768992464936),(6,27984887828),(7,8892344059559316684945),(8,1022593785491975957959062380631),(9,562167574041410231206475228022322101583897),(10,8782540868347529675842860490104854),(11,463918594066391081),(12,1182079707976110946377330707929387274034364422),(13,10779756656385511359077775699516088653494781943814),(14,5903647236803349585960),(15,8560081975006121230376),(16,8560109002102114910248),(17,52),(18,1581209),(19,57730893796490261687623705),(20,549498534006005789),(21,4685864837028946059286),(22,38387232159450402621136937),(23,2089303608878911278094618042990600),(24,257522661221262924919771308054),(25,628946083402059135821418250293),(26,38387564200847578019323945),(27,15348159474476670812167),(28,4501514504727045709865),(30,4169428084752600719420),(31,7584145428),(32,35666890770368058733633565),(33,4501442447133007650841),(34,391848905400557588),(35,57179973517320),(36,108203546837467421942931497),(37,15099961385),(38,14362271799),(40,2213861519564558639112),(41,31133049840777345768955935),(42,4501442447133007675421),(43,864778000343506977),(44,9372026939123438379036),(45,8855301916334538547264),(49,76775644685299207671029792),(51,140203840512219),(56,1080987066340999221),(57,1148535560240545856),(58,1387141674270367785),(62,869299743725125656),(64,391843407708102681),(70,14362222678),(73,56628540252201),(74,1148541612990914717),(75,1153027619761135761),(76,6267579036338679193924197855600665),(77,2576158205552777744115988924112920),(81,62128917061661),(83,8302007694811517296680),(85,4353868500592927227936),(86,7159948112750666827515162131636233),(88,62129319977047),(92,468418343389528069),(97,463918593126637588),(98,77380661380305078804144288),(104,65287897924442826694107176),(110,62129319616537),(117,26296350433634148407255060),(124,62126769479705),(126,534838459870822613129095454760),(127,9445746381771072839720),(128,633902377990565719615758114961),(132,9408924951217222058144),(135,963832448436051997),(140,34155991790804698134913056),(141,9445746381770603077672),(143,16175145000),(145,572002237015105556),(146,106114751766568),(153,3579060193707361017881),(156,2292184663455419071547760045096977),(159,38387748713329259190927398),(161,106114751537192),(162,123159664394264),(163,9408920465209780592793),(168,132504104607784),(171,436896996302168089),(176,14094136713517801914419),(181,3557105689),(182,77378373754333264321159318),(185,56494339993990114379676901928931147796),(198,208930027216973),(201,131951059804241),(202,11437553313092724842521),(205,2393462999139871937875617673019400),(219,31133049881308641494245398),(229,132506251894824),(231,123709689569425),(233,77380144799411770892738717),(235,3992279861939994634609653093899346461397139522),(246,6845628440),(251,208914457567285),(254,1535760462040703012),(258,1387138925356982297),(264,4340913555048686843572619994955801),(278,1878031834496081940),(279,3800421128089433792541),(284,34156176199688194714189870),(285,1491011),(289,7464813136390581461053062255345711),(290,9445881505701738938527),(296,572019281996030039),(303,132505648242728),(305,9408924968811823866001),(309,9445881515600564961423),(310,486445941273362452),(313,6912925737),(319,140200686117036),(325,9445602261084499345565),(326,9445746381770133381279),(327,6383316631413488566420),(331,9445746381770133438623),(332,3300651863796167059305211869282711465090924548),(335,925783),(340,56630687752223),(342,9408920465210451878045),(345,9445746381770133455005),(346,7084252347972301692956),(365,571992890495377449),(381,26296424243129542303227924),(382,10134282327),(397,30789882683412),(408,62129319616541),(409,819741999438700567),(445,35737886433300),(476,76774685616744108386590745),(482,193520556580881),(490,7969817685996046852244),(493,1589803657569148948),(494,572010484829044801),(503,572019281996005463),(515,62127910330397),(534,15053020595190753755202),(541,633902075796053850299458576560),(555,7261414632850921311462992053370946),(557,4685981958660562739208),(563,963857185367072791),(578,1080987620459790493),(603,548888),(611,12618009843414641926169),(614,292172589650934328110566522900),(626,9445818460804647592017),(632,20871290905),(633,62129319714833),(687,77380144799411770892746909),(718,12214788183),(721,9445602261083425595542),(724,229255758544916),(737,279808000370424893023302664236),(740,7084265880767993774144),(741,463918594066391065),(754,7895909108658213396501),(764,391848905400557599),(805,72543445085964416449945650),(838,9445746397715199426713),(840,6912983127),(850,3514649),(897,10330568524684251570196),(901,144295676237479092629783422816950273032236),(915,7261394823392441142168785078640663),(916,38387564200843730399445000),(923,31133049840777345768955926),(956,8376892688969767052951997208797193),(966,3481969),(970,15237560108916392214578),(971,11363464595622852763668),(973,1013398437045190677),(977,15385052964824119943209),(986,13208364209916567371863),(988,77379554490088964775714969),(1037,864770297587638281),(1065,1148550411701723343),(1097,15089828501747556081668),(1153,1540287703718486098),(1165,1387141674270367769),(1168,117653515870233),(1169,186922815430681),(1170,3383607),(1175,3416445),(1176,508960089374687264),(1177,77077212197062438848536726),(1184,11437373174605322559519),(1185,22817726484),(1187,3383679),(1200,314472437459624835183314337840),(1201,4685864838679824343071),(1216,2548021),(1220,3416405),(1228,13208400243661388660815),(1247,9408852893621573304462),(1260,113260906021007),(1263,3514709),(1268,1153027620231053345),(1269,767558491468895913001538101270),(1270,3383655),(1287,77077876437487723801206937),(1295,572010484828651540),(1302,3837359660480604667912),(1305,83572547723273),(1313,572010484829044756),(1327,3514711),(1334,486442091439161376),(1355,10470227989),(1361,4362510361),(1366,32989107363860),(1368,15347943288499343622152),(1371,1153049062989807768),(1387,1080947480969355317),(1399,67077457723412),(1405,3416124),(1418,3481929),(1446,1080947483116970008),(1449,11437445230550093045801),(1459,6912925718),(1461,196819494297638),(1466,4169401057654526443549),(1467,3416146),(1473,140200014766233),(1481,8187953212),(1482,7248429116),(1491,67076048199709),(1494,725163654659670032),(1502,1153061707239137463),(1504,108202919607636518030991401),(1510,38387564200834382403084296),(1514,572004985458630681),(1523,21103786607845173499510295188161822761),(1524,1540278906819895303),(1525,486445940937900040),(1536,56630687481876),(1554,38387896242220013063675951),(1561,140200686108767),(1564,9408663684156731105303),(1565,14362132563),(1566,1080981565830127687),(1577,1080943079768596521),(1586,16106987561),(1588,140753596252201),(1606,767558489956262898957153460249),(1689,85768752504853),(1695,557139212270719285252192338054),(1700,1585320400517308441),(1725,13577312605488510992461),(1726,9445881516150320652447),(1731,9445881514501254660255),(1734,1540287703248683030),(1738,869283245211238428),(1748,27984928821),(1750,233653200797704),(1774,4169432588350617026568),(1786,711652309847171095),(1803,262470492037476332792856092678),(1813,1477237858892439631),(1815,77380661308242536427020448),(1819,47832514338845),(1823,11437373172956055117849),(1824,702645111599407137),(1828,69825498636343),(1829,193520556679200),(1842,1013398437381013534),(1846,1013398437112578076),(1854,1067410292868694024),(1870,131948912238614),(1885,1585320400987365407),(1886,1148518520561909790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x238c409848700a9 0x239401985030c5a 0xcc28180628067 0x162c08c40638002) (w 0x18c47b88d71202 0x20541c08bd480cb 0x1a60a288ef11b6 0x18c48080a31179)) (q (w 0x6e4019406380b2 0x2b2019c8130fea 0x2002035cddd0c12 0x6e472087ff04a2) (w 0x4019805900ca 0x22f2019c00100d2 0x6fc031405b80b6 0x14001805900b6))) (q (q (w 0xe0008033004a 0x35241c0834707b5 0x17943fa889f090e 0xce00088e3000a) (w 0xf202cc0a303d9 0x1ddc393403d9866 0x2e9c0068c010c12 0xe042068e370196)) (q (w 0x2dd40dc80590b16 0x192a02cc0330b3a 0x9445d805b8686 0xc0402c81330ffe) (w 0x10a02cc0330002 0x121c0dc8d4900d6 0x2262021c58b081a 0x10c3f680250146)))) (q (q (q (w 0xcc02c88a91146 0x170c12140338476 0x27b43c689990472 0x182431786310b6a) (w 0x24c43ad87610c02 0xe042a7805514da 0x1fd4243858b0372 0x238c00288bf11ba)) (q (w 0xef401e40438002 0x6fc72087ef0702 0x352201ecb750372 0x1560dc8a2d015a) (w 0x76c52f84c71075 0x50c22b83f90efa 0x1540c9847f08f2 0x2ac46986410aca))) (q (q (w 0x19840dc88f50c3a 0x1841168ab080ab 0x1660dc80bf06a6 0xef455b858300a9) (w 0x23d461e83210cc2 0x392c00c40558ffe 0x8b406f80e90eba 0x22ec1a881b70082)) (q (w 0x23e4469805900aa 0x23d430e8001187a 0xf43ff81b9017e 0x6602180330006) (w 0x15a01ecb750085 0xcc001803d1706 0x20ea01ec019004a 0x187402085051706))))) (q (q (q (q (w 0xf447a8c3d1176 0xcc0218019004a 0x205a001c0030002 0xc409881d0162) (w 0x22da001c0710002 0x200200cc7fb004a 0x238a019c8bd004a 0x248a01ec001021e)) (q (w 0x2fc3cb86f313be 0xcc445140418702 0x1a9438140418082 0x6a021c7970de6) (w 0x184206802f01d2 0x319402188a51146 0x167411d80bf0096 0x1f7200dc381007a))) (q (q (w 0x67c0da83f90286 0xbec33680eb071e 0x6c02088a91176 0xc01e80bf0702) (w 0xf425284068037 0x20ec0ef85a2805f 0x19b460080d901ca 0x6c01788f51176)) (q (w 0x6e00180bf007a 0x9aa017c0050fe9 0x37d44df85290786 0x361c415403d81b2) (w 0x2f041c780f50b7e 0x24944f68b5313d6 0x1ffa020c04b0c3a 0xcc4021c8bb004a)))) (q (q (q (w 0x38da00dc01b03da 0x407c88e306a2 0x30ec20340558036 0xa9411c40578002) (w 0x1ed42bf899903ee 0x18bc31889ed0f5e 0x2e9c39d89df0c12 0x10342c580cb1286)) (q (w 0xbc25b80570c3a 0x15e02a801b0002 0x402b830100b5 0x51c48040598036) (w 0x32c11781231076 0x16445488f5094a 0x15401780570ffe 0x6e00180010036))) (q (q (w 0x9454b803f102d 0x13cc05387c2807f 0x1f8426e8b6701b2 0x4409881701f2) (w 0x2074001803f101a 0x207401f82b50036 0x3f406840038036 0xd14029401b839a)) (q (w 0x19b407f403f8602 0x8e43c38d7a80a7 0x27b416583a50e16 0x2f9c09f850b0a22) (w 0x170401a8c250092 0x103410f861d0c5a 0x37d4012882a806b 0xfe1808737007e)))))) (q (q (q (q (q (w 0x12641580250fc5 0x15614f80010119 0x22a46008c391201 0x10340ab80c71486) (w 0x447188f50086 0x283a02bc05511da 0xf1427c883b175a 0x1d7445489031d76)) (q (w 0xdec00683430e92 0x361bb84a511ea 0x3643ee8bad0039 0x1d746c68ebb078a) (w 0x2d45bb84a50e92 0x30f41ee8901001a 0x129447a800302ca 0x15c56b800111c6))) (q (q (w 0x23d2006c05511da 0x15400088e304e6 0x494159400d801a 0x323200ec27f0782) (w 0xc04026834709e2 0x2c1c7889f1062 0x22c433680530236 0xc00080050fea)) (q (w 0x16442d44055801a 0xe3c4518e3f0df2 0x31c33680530236 0x46a02bc1ed116a) (w 0x37402b40598cda 0x16e001800d00aa 0x1722005c66d0015 0x1374068801b01a6)))) (q (q (q (w 0x3994024800b0fde 0x9415487ec8037 0x18c154889880c7 0x39b417e80d080c7) (w 0x18c02c87ef09ba 0x15402b81650036 0x6e02d8003001a 0x66c472809508cd)) (q (w 0x134102821f0132 0x3402580030602 0x18446e88df117e 0x6340b9404d8002) (w 0x102c3c48989125e 0x25845e685e70272 0x239424586170b82 0x25c15682c10faa))) (q (q (w 0x19b4026889f0516 0x2374458806103d6 0xc00088bf11be 0x3194006804b0a82) (w 0x10b2026c0c70036 0x542d988930026 0x2e43a2873b06de 0xe44a18aad15de)) (q (w 0x1864316845b0916 0x25c47b82c10fb2 0x19b445182ad0516 0x22d4040806103d6) (w 0x319402588c711e2 0x6a009c4a5018e 0x13400980c70186 0x4e001800d0036))))) (q (q (q (q (w 0xd4018803d0065 0x1504012866d0fda 0x103400c84b70096 0x206c212401583da) (w 0x1a343908477039e 0x197c03380410a52 0xfc01a8e6d0066 0x150400a88990fde)) (q (w 0x103400c84b70096 0x364394401583da 0x5b45a68a330066 0x19b403e8097055a) (w 0x660f6802503d6 0x1241ea80b51285 0xfbc00885150e76 0x4626e81ed0c3a))) (q (q (w 0x44019865f18d1 0x5400c87ef09ba 0x46328013005e 0x6c006800302ca) (w 0x400287f501f2 0x38bc2424005853e 0x460f48101039e 0x22a441d834712c5)) (q (w 0xc6a005c0590016 0x31c00580138096 0x74029400b9176 0x240400980158cda) (w 0x2a8c06388bb0016 0xc002800111c6 0x36474e400b801a 0x1ffc0f284dd01a2)))) (q (q (q (w 0x23d4632802c8027 0x238c00580130086 0x3400180050002 0x314c02f80508033) (w 0x197c03380110fba 0x4c02580191202 0x10c3ff837709ba 0x3400288e30016)) (q (w 0x82001c0010006 0x16146829704ce 0x1bac49281951062 0x239408f83211236) (w 0x137c0a8866b00e6 0x22c412f81210bb6 0xfea005c0010006 0x2c1b483810422))) (q (q (w 0x19ac03988e5113e 0x176c00088b102a2 0x1394023400b8006 0x161c1c0826d00ba) (w 0x16400788130faa 0x97c0a884df0016 0x237409088b10cd6 0xc08f80c70002)) (q (w 0x4490400b9546 0xe3c4f4400b8016 0x3652006c2fb01d6 0xe041fd83f5004e) (w 0xd1c4b1800d06d2 0xccc0154011818e 0x137c08f80051052 0x44000812104be))))))) (q (q (q (q (q (w 0x46005800302a2 0x15942c3805d17d5 0xa440b87c3081a 0x46c007843b0b56) (w 0x47c320862d0022 0x97c26f81510016 0x4600180010242 0xe040068c011145)) (q (w 0xe3c2664013818e 0xda41fd83f5033e 0x202a006c0c7001a 0x4c00688ab002a) (w 0x362ce80050666 0x5445de85550211 0x161c02e8e7c8027 0x1f7c21d840d0aca))) (q (q (w 0x34007801311ee 0x97c0a884df0022 0xc08f81210002 0x172c45a400d8016) (w 0x3e006800b1132 0x1d0420687791b59 0x12d42b285870e76 0x22b445a800f0642)) (q (w 0x2c06384a5001a 0x251c0b08794801b 0x1cec06c88990aee 0x290c0ab85030772) (w 0x18b430c84b3143e 0x19ac45e88b3116a 0x31c006865d0cd2 0x2c0018001094a)))) (q (q (q (w 0x23da005c16b1546 0x26044a0400d85b6 0x2c017883500ea 0x2c540eb400f8002) (w 0x1d0427d850113da 0x161c25786910e76 0x129425b81ed081a 0x38ac5f48e168023)) (q (w 0x169431785b70ad2 0x2e540fe87230e92 0xdec2578da91726 0x176c008834306ee) (w 0x392425284b70006 0x4e000800b005e 0x7b434885030021 0x2c01780030bb6))) (q (q (w 0x3aec75e40118002 0x2bec316875d11ee 0x12943fc88a31726 0xbc00883770026) (w 0x115a009c0010016 0x13ec28085b70eee 0xf743488b9515f6 0x441bb8013081a)) (q (w 0x129425b80030bb6 0x46000800b005e 0x1619080051be9 0x143f6807d0679) (w 0x1fbc0a88b6701b2 0x1fe408f8669005e 0x400881450396 0x7a002c00b0006))))) (q (q (q (q (w 0x34fc14789d90076 0x1c0af8263032e 0x35f44998009048a 0x2a5c29488530abe) (w 0x37d440080b50f36 0x12dc04d80450bf2 0x18743fd811f0cd2 0xbc5b380d9000a)) (q (w 0x440a281cb0ff2 0x1600580030002 0x85c5b58b770eed 0x36400287ed067e) (w 0x12940e587f916ce 0x2c0088145005e 0x7b2002c0030002 0x2c002802f04e6))) (q (q (w 0x24c3fc40078002 0x1ee400440138016 0x76429480c503a6 0x5c0078d33001a) (w 0x19a400984dd0636 0x514002804b0006 0xbc00383770022 0x1fe2004c0010016)) (q (w 0x4005802f04e6 0x13c14c400d800a 0xdc0f286cb029e 0x2f40668d330f46) (w 0x160c18d8209016a 0xc33484b70c56 0x1c1bb80050096 0x51400684dd0012)))) (w 0x9cc000800b0022 0x4005802f000a 0x46 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h42 h44 h46 h50 h62 h64 h92 h115 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,(R u37 (R u1 Z1677 1) 37),(R u57 Z2919 57)⟩,⟨⟨Z290,Z4033,Z290,Z290⟩,(R u21 Z1080 21),(R u36 Z2023 36),Z3327⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,(R u57 Z1239 57),Z2387,Z3579⟩,⟨Z743,(R u62 Z1519 62),Z2619,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,(R u36 (R Z1841 u34 34) 36),(R u57 Z3015 57)⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R u21 Z1140 21),(R Z2059 u100 100),Z3434⟩,⟨Z565,Z1341,Z2413,Z3652⟩,⟨Z778,Z1563,(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1003,(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨⟨(R u42 Z472 42),Z4084,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1182,(R Z2192 u44 44),Z3500⟩,⟨Z606,(R (R Z1393 u89 89) u123 123),Z2435,Z3712⟩,⟨Z794,Z1588,Z2811,Z3895⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4008,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1041 u92 92),Z1983,(R u124 Z3297 124)⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,Z1216,Z2276,Z3540⟩,⟨(R Z669 u69 69),(R u85 Z1475 85),Z2486,Z3761⟩,⟨Z814,(R Z1628 u64 64),(R Z2880 u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3944 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z898 50),(R u36 Z1770 36),(R u57 Z2923 57)⟩,⟨⟨Z308,(R Z4037 u90 90),Z308,Z308⟩,(R u85 Z1104 85),(R u36 Z2029 36),Z3335⟩,⟨Z546,(R u57 Z1251 57),Z2392,Z3587⟩,⟨Z760,Z1540,(R u50 Z2651 50),Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,Z962,(R u37 Z1873 37),(R u124 Z3095 124)⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),(R u57 (R u42 Z2074 42) 57),Z3445⟩,⟨Z573,Z1358,Z2418,Z3658⟩,⟨Z782,Z1571,(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1013,(R u101 Z1933 101),(R Z3234 u64 64)⟩,⟨⟨Z476,(R Z4090 u115 115),Z476,Z476⟩,Z1193,Z2203,Z3508⟩,⟨(R Z614 u92 92),Z1399,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3718⟩,⟨Z798,Z1595,Z2815,Z3900⟩⟩,⟨⟨⟨Z178,Z4016,Z178,Z178⟩,(R u85 Z1061 85),(R u101 Z1988 101),(R u124 Z3307 124)⟩,⟨⟨Z521,Z4135,Z521,Z521⟩,Z1221,(R u101 Z2304 101),Z3550⟩,⟨(R Z697 u46 46),Z1500,(R u50 Z2554 50),Z3775⟩,⟨Z818,(R Z1632 u64 64),(R Z2885 u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,(R u36 Z1775 36),(R u57 Z2927 57)⟩,⟨⟨Z335,(R Z4044 u90 90),Z335,Z335⟩,(R u85 Z1109 85),Z2045,Z3341⟩,⟨Z551,Z1300,Z2399,Z3610⟩,⟨Z769,Z1554,(R u50 (R u36 Z2659 36) 50),Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u115 115),(R u101 Z1890 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1157 85),(R (R (R u42 (R Z2139 u34 34) 42) u44 44) u46 46),Z3458⟩,⟨(R Z587 u44 44),Z1365,Z2425,Z3665⟩,⟨Z786,Z1577,(R u50 Z2766 50),Z3879⟩⟩,⟨⟨⟨Z149,Z3991,Z149,Z149⟩,Z1022,Z1958,Z3247⟩,⟨⟨Z486,Z4094,Z486,Z486⟩,Z1200,(R (R Z2219 u105 105) u123 123),Z3514⟩,⟨Z619,Z1406,Z2464,Z3724⟩,⟨Z806,Z1599,Z2830,Z3904⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4020,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R Z3314 u126 126)⟩,⟨⟨Z529,(R Z4148 u115 115),Z529,Z529⟩,Z1225,(R (R Z2376 u106 106) u126 126),Z3568⟩,⟨Z720,(R u62 Z1510 62),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3782⟩,⟨Z822,Z1647,Z2903,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,(R (R Z1814 u100 100) u115 115),(R u57 Z3011 57)⟩,⟨⟨Z365,Z4050,Z365,Z365⟩,(R u21 Z1130 21),Z2052,Z3424⟩,⟨Z557,(R Z1311 u58 58),Z2406,Z3616⟩,⟨Z773,Z1559,(R u124 Z2691 124),Z3837⟩⟩,⟨⟨⟨Z113,Z3976,Z113,Z113⟩,Z992,(R u101 Z1895 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R u42 Z463 42),Z4074,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1168 85),(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3467⟩,⟨(R Z591 u44 44),(R (R Z1388 u89 89) u92 92),Z2429,Z3694⟩,⟨Z790,Z1584,(R u62 (R u50 Z2771 50) 62),Z3883⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4000,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1037 u92 92),(R u37 Z1969 37),(R Z3261 u125 125)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,Z1205,Z2256,Z3521⟩,⟨(R Z643 u5 5),Z1447,Z2475,Z3757⟩,⟨Z810,Z1606,(R Z2858 u115 115),(R Z3911 u115 115)⟩⟩,⟨⟨⟨Z284,(R Z4027 u115 115),Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),Z3321⟩,⟨⟨Z533,Z4154,Z533,Z533⟩,Z1229,Z2382,Z3574⟩,⟨Z731,(R u62 Z1515 62),Z2607,Z3787⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u92 92),Z2908,(R Z3933 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57)⟩,⟨⟨Z291,(R Z4034 u90 90),Z291,Z291⟩,(R u21 Z1082 21),(R u36 Z2024 36),Z3328⟩,⟨Z543,(R u57 Z1242 57),Z2388,Z3582⟩,⟨Z747,(R u62 Z1520 62),Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z401,(R Z4058 u115 115),Z401,Z401⟩,(R u21 Z1141 21),(R Z2060 u100 100),Z3436⟩,⟨Z566,Z1342,Z2414,Z3653⟩,⟨Z779,Z1565,(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3983 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1006,Z1905,Z3231⟩,⟨⟨Z473,Z4085,Z473,Z473⟩,Z1187,(R Z2193 u44 44),Z3501⟩,⟨Z609,Z1395,Z2444,Z3713⟩,⟨Z795,Z1589,Z2812,Z3896⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R u21 Z1050 21),(R u101 Z1985 101),Z3298⟩,⟨⟨Z518,Z4129,Z518,Z518⟩,Z1217,(R u37 Z2287 37),Z3545⟩,⟨(R Z670 u69 69),(R u85 Z1481 85),Z2487,Z3762⟩,⟨Z815,(R Z1629 u64 64),(R Z2881 u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z899 50),(R u36 Z1771 36),(R u57 Z2924 57)⟩,⟨⟨Z309,(R Z4040 u90 90),Z309,Z309⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z3337⟩,⟨Z547,Z1294,Z2394,Z3598⟩,⟨Z762,(R (R Z1548 u90 90) u126 126),(R u36 Z2653 36),Z3828⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,Z967,(R u37 Z1875 37),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u1 Z411 1),Z4064,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1145 21),(R u57 Z2076 57),Z3447⟩,⟨Z577,Z1362,Z2420,Z3660⟩,⟨Z783,Z1572,Z2753,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1014,(R u101 Z1934 101),(R Z3235 u64 64)⟩,⟨⟨(R u42 Z478 42),Z4091,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1195,Z2214,Z3509⟩,⟨(R Z615 u92 92),Z1400,(R (R Z2459 u46 46) u64 64),Z3719⟩,⟨Z799,Z1596,Z2823,(R Z3901 u90 90)⟩⟩,⟨⟨⟨Z179,(R Z4017 u90 90),Z179,Z179⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u124 Z3308 124)⟩,⟨⟨Z522,Z4136,Z522,Z522⟩,Z1222,(R u101 Z2311 101),Z3563⟩,⟨Z703,Z1501,(R (R u50 (R Z2562 u34 34) 50) u58 58),Z3776⟩,⟨Z819,Z1640,Z2891,(R Z3923 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1782,(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),(R Z4045 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1110 85),Z2046,Z3372⟩,⟨Z554,Z1302,Z2400,Z3613⟩,⟨Z770,Z1556,(R u50 Z2660 50),Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3972,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,(R u101 Z1891 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4070,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1159 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3462⟩,⟨(R Z588 u44 44),Z1366,Z2426,Z3668⟩,⟨Z787,Z1580,(R u62 Z2767 62),Z3880⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3997,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1025,(R u37 Z1959 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,Z1201,(R (R Z2220 u105 105) u123 123),Z3515⟩,⟨Z621,Z1408,Z2465,Z3735⟩,⟨Z807,Z1600,Z2840,Z3905⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R u85 Z1068 85),(R u101 Z1999 101),Z3317⟩,⟨⟨Z530,(R Z4149 u115 115),Z530,Z530⟩,Z1226,(R (R Z2378 u106 106) u126 126),Z3569⟩,⟨Z723,Z1511,(R (R u50 (R Z2567 u34 34) 50) u58 58),Z3783⟩,⟨Z823,(R Z1653 u92 92),Z2904,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3956,(R u1 Z41 1),(R u1 Z41 1)⟩,Z943,(R u36 Z1825 36),(R u57 Z3012 57)⟩,⟨⟨Z370,Z4051,Z370,Z370⟩,(R u21 Z1131 21),Z2053,Z3427⟩,⟨Z558,(R Z1312 u58 58),Z2409,Z3618⟩,⟨Z774,Z1560,(R (R (R Z2696 u100 100) u114 114) u115 115),Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3977,(R u65 Z115 65),(R u65 Z115 65)⟩,Z997,(R u101 Z1896 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z465,Z4075,Z465,Z465⟩,(R u85 Z1169 85),Z2170,Z3470⟩,⟨Z593,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2430,Z3707⟩,⟨Z791,Z1585,Z2795,Z3884⟩⟩,⟨⟨⟨Z158,(R Z4003 u115 115),Z158,Z158⟩,Z1038,(R u37 Z1971 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,Z1206,(R u124 Z2259 124),Z3522⟩,⟨Z645,(R u21 Z1449 21),Z2482,Z3758⟩,⟨Z811,Z1608,Z2859,Z3913⟩⟩,⟨⟨⟨Z285,Z4028,Z285,Z285⟩,Z1076,(R u36 Z2017 36),Z3322⟩,⟨⟨Z534,Z4155,Z534,Z534⟩,Z1230,Z2383,Z3575⟩,⟨Z734,(R u62 Z1516 62),Z2615,Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u92 92),Z2909,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z896 50),(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57)⟩,⟨⟨(R Z296 u69 69),(R Z4035 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1085 21),Z2025,Z3331⟩,⟨Z544,(R u57 Z1245 57),Z2389,Z3583⟩,⟨Z748,Z1521,(R u50 Z2648 50),Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R (R u36 Z1843 36) u44 44),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u21 Z1142 21),(R u57 (R u42 Z2067 42) 57),Z3437⟩,⟨Z567,Z1347,Z2415,Z3654⟩,⟨Z780,Z1566,(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1007,(R u37 Z1908 37),(R Z3232 u64 64)⟩,⟨⟨(R u42 Z474 42),Z4086,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1189,(R Z2194 u44 44),Z3505⟩,⟨(R Z612 u92 92),Z1396,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3715⟩,⟨Z796,Z1591,Z2813,Z3897⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z3299⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,Z1219,(R u37 Z2290 37),Z3546⟩,⟨Z671,(R u85 Z1487 85),(R u57 (R u50 Z2490 50) 57),Z3763⟩,⟨Z816,(R Z1630 u64 64),(R Z2883 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z901 50),(R u36 Z1773 36),(R u57 Z2925 57)⟩,⟨⟨Z331,(R Z4041 u90 90),Z331,Z331⟩,(R u85 Z1107 85),Z2031,Z3339⟩,⟨Z548,Z1296,Z2395,Z3603⟩,⟨Z766,(R (R Z1551 u90 90) u126 126),Z2654,Z3829⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3967,(R u1 Z90 1),(R u1 Z90 1)⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u1 Z420 1),Z4065,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1154,(R u57 Z2080 57),Z3452⟩,⟨Z579,Z1363,Z2421,Z3661⟩,⟨Z784,Z1573,(R u62 (R u50 Z2764 50) 62),Z3877⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,Z1015,(R u101 Z1939 101),(R Z3236 u64 64)⟩,⟨⟨(R u42 Z479 42),Z4092,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1197,(R (R Z2217 u105 105) u123 123),Z3510⟩,⟨(R Z616 u92 92),Z1402,(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨Z804,Z1597,Z2824,Z3902⟩⟩,⟨⟨⟨Z181,Z4018,Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R u124 Z3309 124)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,Z1223,Z2359,Z3564⟩,⟨Z718,(R u62 Z1504 62),(R (R u50 Z2563 50) u58 58),Z3778⟩,⟨Z820,Z1641,Z2892,Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z934 u90 90) u114 114),Z1785,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z352 u69 69),(R Z4046 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),Z2047,Z3394⟩,⟨Z555,Z1305,Z2401,Z3614⟩,⟨Z771,Z1557,(R u50 (R u36 Z2663 36) 50),Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3974 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,(R u101 Z1892 101),(R u57 Z3118 57)⟩,⟨⟨Z459,(R Z4072 u115 115),Z459,Z459⟩,(R u85 Z1166 85),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3463⟩,⟨(R Z589 u44 44),Z1367,Z2427,Z3670⟩,⟨Z788,Z1582,(R u62 Z2768 62),Z3881⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3998,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1034,(R u37 Z1960 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4096,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1202,(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z622,Z1411,Z2468,Z3752⟩,⟨Z808,Z1603,Z2841,Z3908⟩⟩,⟨⟨⟨Z261,Z4024,Z261,Z261⟩,(R u85 Z1069 85),(R u101 Z2000 101),Z3318⟩,⟨⟨Z531,(R Z4150 u115 115),Z531,Z531⟩,Z1227,(R (R Z2380 u106 106) u126 126),Z3570⟩,⟨Z724,Z1512,Z2598,Z3784⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1654 u92 92),Z2906,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3957,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R u57 Z3013 57)⟩,⟨⟨Z379,Z4052,Z379,Z379⟩,(R u21 Z1132 21),Z2057,Z3432⟩,⟨Z559,(R Z1313 u58 58),Z2411,Z3619⟩,⟨Z775,Z1561,Z2700,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1000,(R u101 Z1898 101),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨(R u42 Z469 42),Z4078,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1170 85),Z2188,Z3471⟩,⟨Z598,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2432,Z3708⟩,⟨Z792,Z1586,(R (R Z2804 u114 114) u126 126),Z3885⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4004 u115 115),(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1039 u92 92),(R u37 Z1972 37),(R u124 Z3295 124)⟩,⟨⟨Z515,(R Z4126 u115 115),Z515,Z515⟩,Z1213,(R u124 Z2268 124),Z3524⟩,⟨Z647,(R u21 Z1452 21),Z2484,Z3759⟩,⟨Z812,Z1609,Z2862,Z3914⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u21 Z1077 21),Z2019,Z3323⟩,⟨⟨Z539,Z4160,Z539,Z539⟩,Z1231,Z2385,Z3577⟩,⟨Z737,Z1517,Z2616,Z3791⟩,⟨(R u85 (R u65 Z862 65) 85),Z1659,Z2910,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1765,(R u57 Z2922 57)⟩,⟨⟨Z305,(R Z4036 u90 90),Z305,Z305⟩,(R u21 Z1086 21),(R u36 Z2028 36),Z3333⟩,⟨Z545,(R u57 Z1248 57),Z2390,Z3586⟩,⟨Z749,Z1529,(R u50 (R u36 Z2650 36) 50),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3964 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z957,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,(R u21 Z1143 21),(R u57 (R u42 Z2070 42) 57),Z3439⟩,⟨Z568,Z1349,Z2416,Z3656⟩,⟨Z781,Z1570,(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1011,(R u37 Z1915 37),(R Z3233 u64 64)⟩,⟨⟨(R u42 Z475 42),(R Z4089 u115 115),(R u42 Z475 42),(R u42 Z475 42)⟩,Z1191,(R Z2195 u44 44),Z3506⟩,⟨Z613,Z1397,(R (R Z2457 u44 44) u46 46),Z3716⟩,⟨Z797,Z1592,Z2814,Z3899⟩⟩,⟨⟨⟨Z175,Z4015,Z175,Z175⟩,(R u85 Z1060 85),(R u101 Z1987 101),Z3300⟩,⟨⟨Z520,(R Z4134 u115 115),Z520,Z520⟩,Z1220,(R Z2299 u46 46),Z3547⟩,⟨(R Z694 u46 46),(R (R Z1496 u89 89) u125 125),(R u50 Z2548 50),Z3764⟩,⟨Z817,(R Z1631 u64 64),(R Z2884 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u50 Z903 50),(R u36 Z1774 36),(R u57 Z2926 57)⟩,⟨⟨Z334,(R (R Z4043 u90 90) u115 115),Z334,Z334⟩,(R u85 Z1108 85),Z2035,Z3340⟩,⟨Z550,Z1299,Z2398,Z3608⟩,⟨Z767,Z1553,(R u36 Z2657 36),Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3968,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u115 115),(R u101 Z1889 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1156 85),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3454⟩,⟨Z582,Z1364,Z2424,Z3663⟩,⟨Z785,Z1574,(R u50 Z2765 50),Z3878⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1021,(R u101 Z1940 101),Z3237⟩,⟨⟨Z480,Z4093,Z480,Z480⟩,Z1199,(R Z2218 u105 105),Z3512⟩,⟨(R Z617 u92 92),Z1405,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3722⟩,⟨Z805,Z1598,Z2829,Z3903⟩⟩,⟨⟨⟨Z184,Z4019,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z3310⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,Z1224,Z2370,Z3566⟩,⟨Z719,(R u62 Z1507 62),(R (R u50 (R Z2565 u34 34) 50) u58 58),Z3780⟩,⟨Z821,Z1642,Z2893,Z3925⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3954 u115 115),Z35,Z35⟩,Z936,(R (R Z1812 u100 100) u115 115),(R u57 Z3010 57)⟩,⟨⟨Z353,(R Z4049 u90 90),Z353,Z353⟩,Z1128,Z2051,Z3412⟩,⟨Z556,(R Z1310 u58 58),Z2404,Z3615⟩,⟨Z772,Z1558,(R u36 Z2666 36),Z3835⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3975,(R u1 Z104 1),(R u1 Z104 1)⟩,Z991,(R u101 Z1894 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z462,Z4073,Z462,Z462⟩,(R u85 Z1167 85),(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3465⟩,⟨(R Z590 u44 44),Z1384,Z2428,Z3680⟩,⟨Z789,Z1583,(R u62 (R u50 Z2770 50) 62),Z3882⟩⟩,⟨⟨⟨Z155,Z3999,Z155,Z155⟩,(R Z1036 u92 92),(R u37 Z1961 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4101,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1203,(R u124 Z2255 124),Z3519⟩,⟨(R Z639 u5 5),(R Z1419 u60 60),Z2472,Z3756⟩,⟨Z809,Z1605,(R Z2855 u115 115),Z3909⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4025,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1073 85),Z2011,Z3319⟩,⟨⟨Z532,(R Z4153 u115 115),Z532,Z532⟩,Z1228,(R (R Z2381 u106 106) u126 126),Z3572⟩,⟨Z730,(R u62 Z1513 62),Z2606,Z3786⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1655 u92 92),Z2907,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3960,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R u57 Z3014 57)⟩,⟨⟨Z385,Z4055,Z385,Z385⟩,(R u21 Z1133 21),(R Z2058 u100 100),Z3433⟩,⟨Z564,(R Z1314 u58 58),Z2412,Z3620⟩,⟨Z777,Z1562,(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1001,(R u101 Z1901 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,(R u85 Z1171 85),(R Z2191 u44 44),Z3491⟩,⟨Z600,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2434,Z3710⟩,⟨Z793,Z1587,Z2806,Z3886⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4007,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1040 u92 92),(R u37 Z1974 37),(R u124 Z3296 124)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1215,(R (R Z2271 u100 100) u106 106),Z3525⟩,⟨Z648,(R u21 Z1462 21),Z2485,Z3760⟩,⟨Z813,Z1627,Z2863,Z3917⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,(R u21 Z1078 21),(R u36 Z2022 36),Z3325⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,Z1232,Z2386,Z3578⟩,⟨Z740,(R u62 Z1518 62),Z2618,Z3792⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z2911,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
