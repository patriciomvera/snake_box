import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 17047683198) (lf 55528894341157) (lf 55528894341157)) (lf 17114325175) (lf 1843297)) (node (node (lf 92919001325701) (lf 3211601) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 647245) (lf 68727060930637)) (node (node (lf 15944596496389) (lf 3506557) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125476) (lf 16175079633) (lf 16712114389)) (node (node (lf 1261025489527685140) (lf 12080971828) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 136904298930329) (lf 141304359002305))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 869299194305118384) (lf 1153045214430691536)) (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 7315497029) (lf 69826572574767)) (node (node (lf 99516339626131) (lf 126453501706256) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036711958) (lf 8043744303020015894674) (lf 16577781943)) (node (node (lf 12550643867) (lf 100067638165556) (lf 12550643867) (lf 12550643867)) (lf 95507501207548606221221916) (lf 123709890978005) (lf 9482770506747171700960))) (node (node (node (lf 13221798021) (lf 3473719) (lf 13221798021) (lf 13221798021)) (lf 12416524453) (lf 55531042021381) (lf 15906676901)) (node (node (lf 44533509398541) (lf 3359079) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783081) (lf 7449862223) (lf 62129856946225)) (node (node (lf 1237015) (lf 15771828248) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 52232641470535) (lf 16980598971)) (node (node (lf 990878240020267148) (lf 15772155968) (lf 990878240020267148) (lf 990878240020267148)) (lf 139100905971885) (lf 9298167940976811344076) (lf 3449251))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 14430101703) (lf 2040049)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 62127843418129) (lf 679987)) (node (node (lf 14429659287) (lf 138548935098396) (lf 14429659287) (lf 14429659287)) (lf 136902151184537) (lf 136903762043093) (lf 69827243532351)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 11732696719620923932718) (lf 140202833862875) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 35738356260897) (lf 193520556818464)) (node (node (lf 10268844169) (lf 3424597) (lf 10268844169) (lf 10268844169)) (lf 3288719399) (lf 1695949) (lf 110016382146554406048989228)) (node (node (lf 46730922074117) (lf 3408255) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 1728595) (lf 16980549813)) (node (node (lf 101715094462613) (lf 1597608) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860085) (lf 6376087635) (lf 141304358904001))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 1153027620231119024) (lf 1876069)) (node (node (lf 918828891648401540) (lf 3440993) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 14832738501) (lf 110621361578709332567638062)) (node (node (lf 99516339658901) (lf 85772107743256) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 981886983818403986) (lf 139650057355316) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 121510733455517) (lf 9482761497348356702400))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 13758931077) (lf 56631493189671)) (node (node (lf 792713258540826760) (lf 3506535) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607919) (lf 14966972615) (lf 1657386792662171696)) (node (node (lf 47830433718279) (lf 10940022812) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184567) (lf 1540278906820018198) (lf 208915598884972)) (node (node (lf 10403111055) (lf 14228676692) (lf 10403111055) (lf 10403111055)) (lf 9298023808194401697964) (lf 9298167940976408625308) (lf 3178761))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 13745036271623) (lf 13745036271623)) (lf 3020201997) (lf 14430036103) (lf 893035)) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 15101206735) (lf 2007251)) (node (node (lf 12282159251) (lf 12080930868) (lf 12282159251) (lf 12282159251)) (lf 4094124083) (lf 123709622509721) (lf 1720444884026638398)) (node (node (lf 53328528744465) (lf 16644833376) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117051) (lf 15101321431) (lf 3293463)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 11806208975238779502624) (lf 141302345490653)) (node (node (lf 15944059559941) (lf 3359063) (lf 15944059559941) (lf 15944059559941)) (lf 7449468967) (lf 1794255) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424759956) (lf 6107619411) (lf 17114800375)) (node (node (lf 7969822186296669536392) (lf 15302197348) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311925) (lf 12765696389844703002650) (lf 141304224751809))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 680003) (lf 59930162274341)) (node (node (lf 113809185431687) (lf 3539297) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 15906480269) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 121510330671253) (lf 8389615707)) (node (node (lf 10478020867438799962132) (lf 16644489270) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100906021021) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3326271) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 117111747289221) (lf 1612345298024710182)) (node (node (lf 936845489248256136) (lf 3342703) (lf 936845489248256136) (lf 936845489248256136)) (lf 106114751766673) (lf 14966972559) (lf 16175194349)) (node (node (lf 10256632912558071889926) (lf 105563585773596) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106115288703145) (lf 9076798002144061571270) (lf 141304224653501)) (node (node (lf 122056126677134) (lf 2031811) (lf 122056126677134) (lf 122056126677134)) (lf 35738356244535) (lf 53332690001999) (lf 3326217))) (node (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 1712327) (lf 1941739)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 123709085573265) (lf 2023603)) (node (node (lf 14429642887) (lf 1597603) (lf 14429642887) (lf 14429642887)) (lf 12819341499) (lf 15101272277) (lf 9445881521099734106302)) (node (node (lf 303139) (lf 16644882534) (lf 303139) (lf 303139)) (lf 12953575599) (lf 140202699612375) (lf 3490073)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 141300197744829) (lf 1013431976714764496)) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 1679437) (lf 69826572574823)) (node (node (lf 83418980840616371454885892) (lf 11275468816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1499191) (lf 14295916691) (lf 17114783975)) (node (node (lf 1270046982634954770) (lf 16107503728) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 33538661785629) (lf 16846151899) (lf 141303956250849))) (node (node (node (lf 11074117765) (lf 3522869) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 1728707) (lf 13134568224772871192612)) (node (node (lf 13892706439) (lf 3424613) (lf 13892706439) (lf 13892706439)) (lf 62126769446957) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 117110136283269) (lf 117657945423896) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651826838) (lf 9002984002601856041108) (lf 8255135803)) (node (node (lf 121508719730843) (lf 116561118134336) (lf 121508719730843) (lf 121508719730843)) (lf 106115557073053) (lf 139103053717709) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 56630687948871) (lf 2040039)) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 62128917192783) (lf 1007699)) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280873) (lf 9076798002144061472918) (lf 9445872513899808129212)) (node (node (lf 999903581216882830) (lf 15772319828) (lf 999903581216882830) (lf 999903581216882830)) (lf 69823350956079) (lf 69825364418639) (lf 3326221))) (node (node (node (lf 11342520455) (lf 3260747) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 1777861) (lf 1941613)) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 14027432081) (lf 1859795)) (node (node (lf 1253401) (lf 2031651) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 14564368537) (lf 9408965512754617893054)) (node (node (lf 1368227) (lf 16912449643) (lf 1368227) (lf 1368227)) (lf 140200551866551) (lf 14967038159) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 55528894275589) (lf 139654889193596) (lf 55528894275589) (lf 55528894275589)) (lf 17114325167) (lf 53332689952801)) (node (node (lf 10268778629) (lf 3342673) (lf 10268778629) (lf 10268778629)) (lf 15906218125) (lf 745549) (lf 68727060930605)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 15101206673) (lf 16712114357)) (node (node (lf 1261021641035644936) (lf 12215189558) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026781) (lf 16711884953) (lf 141304358969585))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (lf 10846928735012479320070) (lf 9445602264933595545776) (lf 6913040483)) (node (node (lf 112711552868493) (lf 3342687) (lf 112711552868493) (lf 112711552868493)) (lf 11745419407) (lf 5167947789) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 131951059927056) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 1744981) (lf 16577650871)) (node (node (lf 14698127515) (lf 105565196386356) (lf 14698127515) (lf 14698127515)) (lf 95509714830349899919622172) (lf 139103322218715) (lf 9482770506747171700928))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342749833) (lf 11953868503918561476612) (lf 15369543845)) (node (node (lf 44533509398537) (lf 3408231) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 14027448519) (lf 62129856716849)) (node (node (lf 30238247673875) (lf 16644243480) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 52232641372183) (lf 17114816731)) (node (node (lf 990895282651873428) (lf 16644571200) (lf 990895282651873428) (lf 990895282651873428)) (lf 139100905971869) (lf 8265136760400524181660) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 15503843527) (lf 1974441)) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 100615582834823) (lf 139648446742556) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 119311441764505) (lf 1720444884832075870)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 11732696719070832541742) (lf 15101321435) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 35738356162593) (lf 1585320401457250336)) (node (node (lf 11342585993) (lf 3473749) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 1679555) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 5839167571) (lf 16443547861)) (node (node (lf 828746454143238280) (lf 14228455508) (lf 828746454143238280) (lf 828746454143238280)) (lf 68723570860061) (lf 8255168603) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 1153027620096901296) (lf 59930162520133)) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 117108525703317) (lf 10939990040) (lf 117108525703317) (lf 117108525703317)) (lf 100617327796375) (lf 1531270608053633044) (lf 9445854497302812229816)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3326269) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 15369674949) (lf 61029808136231)) (node (node (lf 936828446616682632) (lf 3539303) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751766697) (lf 16040714439) (lf 13577312605488510795824)) (node (node (lf 47832447000599) (lf 11275567132) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 14966841499) (lf 15033983072) (lf 14966841499) (lf 14966841499)) (lf 9298023808194401632412) (lf 1826911) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 118211393151111) (lf 909419)) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 16174948559) (lf 2007219)) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (lf 8254890043) (lf 16711885015) (lf 14093884496544365527102)) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372719) (lf 140202833862863) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 1441187619047604256) (lf 141302345490649)) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (lf 4228243471) (lf 1794243) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 83572547584016) (lf 46732801122309) (lf 46732801122309)) (lf 9002839869819446395028) (lf 5839151123) (lf 16712130791)) (node (node (lf 972878684850667656) (lf 15436415078) (lf 972878684850667656) (lf 972878684850667656)) (lf 35738221912093) (lf 14967087323) (lf 141304224686305))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 811075) (lf 1603340847750594628)) (node (node (lf 11745239183) (lf 3309923) (lf 11745239183) (lf 11745239183)) (lf 62126769446959) (lf 1695823) (lf 140203773452495)) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925158) (lf 9003002018649834406084) (lf 8389615675)) (node (node (lf 10478020867438799912972) (lf 138550679928886) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115557138605) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 125908377182341) (lf 1612349146650951718)) (node (node (lf 936845489248239752) (lf 3375473) (lf 936845489248239752) (lf 936845489248239752)) (lf 132504104607917) (lf 16040714383) (lf 17248952559)) (node (node (lf 10256777027746147745798) (lf 13087506460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106115288703129) (lf 8191327264458147414166) (lf 9445872513900345131228)) (node (node (lf 122058542629014) (lf 16913031292) (lf 122058542629014) (lf 122058542629014)) (lf 69823350956091) (lf 69825498701911) (lf 3178765))) (node (node (node (lf 9731907719) (lf 3162443) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 14027382921) (lf 1958123)) (node (node (lf 1220629) (lf 3277179) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 132505178595473) (lf 2056419)) (node (node (lf 14429905047) (lf 14228414548) (lf 14429905047) (lf 14429905047)) (lf 12685107355) (lf 136904298930389) (lf 9445881521099733975230)) (node (node (lf 319523) (lf 138553901154406) (lf 319523) (lf 319523)) (lf 140200686117039) (lf 14967070935) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 141300197744825) (lf 1153045214564942040)) (node (node (lf 86321394720901) (lf 3539287) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 5436448837) (lf 62129856897103)) (node (node (lf 86321931657363) (lf 13087408144) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680295) (lf 14698602707) (lf 17114783959)) (node (node (lf 1270064576834273307) (lf 2031784) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723570810925) (lf 14967070875) (lf 141303956250817))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 1859779) (lf 1603340847750348836)) (node (node (lf 927837190414786694) (lf 3457381) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 9003002017000365523092) (lf 114248139091603012690067514)) (node (node (lf 121506572181645) (lf 117660629778496) (lf 121506572181645) (lf 121506572181645)) (lf 139101174472877) (lf 121510330736797) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 56630687883271) (lf 1892521)) (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320616) (lf 53331750412305) (lf 1007667)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (node (lf 18143888220177) (lf 16644735060) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705591) (lf 12913288357932669026382) (lf 3293455))) (node (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 1613961) (lf 68727060930661)) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834789) (lf 132506252353741) (lf 1728691)) (node (node (lf 18143619768341) (lf 2031779) (lf 18143619768341) (lf 18143619768341)) (lf 16845856923) (lf 136903762026649) (lf 141304359002361)) (node (node (lf 1466531) (lf 16913358972) (lf 1466531) (lf 1466531)) (lf 17114325179) (lf 17114587351) (lf 3293467))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 155655) (lf 155655)) (lf 10773132750418740527108) (lf 1581121) (lf 193520556818512)) (node (node (lf 11342520453) (lf 3375445) (lf 11342520453) (lf 11342520453)) (lf 8707709976289488437388) (lf 745551) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 16174948497) (lf 16980549861)) (node (node (lf 1261025489527685128) (lf 12886278208) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723839311931) (lf 9150593986187843240088) (lf 141304358969569))) (node (node (node (lf 2483134469) (lf 3522863) (lf 2483134469) (lf 2483134469)) (lf 10847144907794593103878) (lf 1153027620231151800) (lf 106993846205060452603936802)) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 14832771277) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 16644177936) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036613654) (lf 186922681647172) (lf 136905775325369)) (node (node (lf 12550627475) (lf 116560312827956) (lf 12550627475) (lf 12550627475)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 11953940561512599404548) (lf 130307497435301)) (node (node (lf 82209907429036952849072140) (lf 3424615) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030849705) (lf 14966989007) (lf 62129722499121)) (node (node (lf 47830433718291) (lf 138548666662936) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719529) (lf 1540282755446358086) (lf 17114816699)) (node (node (lf 990895282651873420) (lf 138551351017536) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100905906333) (lf 9298167940976811344028) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 13893165191) (lf 2039977)) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 12396644407632502292496) (lf 2023669)) (node (node (lf 118207768879239) (lf 1376291) (lf 118207768879239) (lf 118207768879239)) (lf 7084382990303170461848) (lf 15101272279) (lf 1720444884832075838)) (node (node (lf 53330676293661) (lf 16644751446) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 123710025162959) (lf 3211543)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1441187619047702576) (lf 1585320401457250336)) (node (node (lf 11342651529) (lf 3490133) (lf 11342651529) (lf 11342651529)) (lf 7449485359) (lf 1794253) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 3473791) (lf 29139004465157) (lf 29139004465157)) (lf 6936804533563976614036) (lf 6107603027) (lf 16443547829)) (node (node (lf 972861642219094152) (lf 14362673238) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738221977645) (lf 6376087579) (lf 141304224751857))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 565315) (lf 59930162520101)) (node (node (lf 1216014783430647814) (lf 3490145) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8781505959783715618958) (lf 15906611405) (lf 140203907735783)) (node (node (lf 99516071190661) (lf 11275534360) (lf 99516071190661) (lf 99516071190661)) (lf 105015642742935) (lf 186922681532436) (lf 2056315)) (node (node (lf 33537319477269) (lf 126456051843126) (lf 33537319477269) (lf 33537319477269)) (lf 103916399665309) (lf 123709890928845) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3211583) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 14295801989) (lf 1612349146651181126)) (node (node (lf 7674638247921714299016) (lf 3309933) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 13893165199) (lf 1657386792661942320)) (node (node (lf 47832446984211) (lf 98966515908636) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 118211661586583) (lf 208915598884924)) (node (node (lf 12819030159) (lf 876611) (lf 12819030159) (lf 12819030159)) (lf 9298010295745849426076) (lf 53332690034775) (lf 3227913))) (node (node (node (lf 1188959098322862084) (lf 3227975) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7315365933) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14027448465) (lf 2056439)) (node (node (lf 118209782145171) (lf 12886237248) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 14564384921) (lf 141304358756543)) (node (node (lf 53330676293649) (lf 139653010145376) (lf 53330676293649) (lf 53330676293649)) (lf 12953575607) (lf 15101321423) (lf 3408153)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 1441187618913386528) (lf 141302345490641)) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 1925339) (lf 8855504637150434525356)) (node (node (lf 83417800140907063963435012) (lf 85771570872336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9002857884217955877012) (lf 14430150867) (lf 16712130775)) (node (node (lf 972878684850651272) (lf 1376363) (lf 972878684850651272) (lf 972878684850651272)) (lf 68723839311917) (lf 16846135515) (lf 141304224686273))) (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1614019) (lf 1603340847750594596)) (node (node (lf 13892722831) (lf 3375461) (lf 13892722831) (lf 13892722831)) (lf 62125695688721) (lf 5436465223) (lf 140203773452463)) (node (node (lf 117108525670533) (lf 13087473688) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925142) (lf 8117540287063797563540) (lf 8523833435)) (node (node (lf 86322065875085) (lf 139650191573046) (lf 86322065875085) (lf 86322065875085)) (lf 106115557138589) (lf 123709890863261) (lf 3260675))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 8412670172895966150788) (lf 9076870067985174806694)) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 8781650092566125265038) (lf 141303419363537)) (node (node (lf 10256777044238822162438) (lf 116558702215196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136902151184565) (lf 9076798002144061571222) (lf 9445872513900345131196)) (node (node (lf 122058542629006) (lf 17047249022) (lf 122058542629006) (lf 122058542629006)) (lf 35738356211759) (lf 69825498701903) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3195211) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 1777863) (lf 1925347)) (node (node (lf 15944596496403) (lf 3309947) (lf 15944596496403) (lf 15944596496403)) (lf 12550824083) (lf 15101206733) (lf 2056403)) (node (node (lf 118209782145159) (lf 15033720928) (lf 118209782145159) (lf 118209782145159)) (lf 12819325083) (lf 123709622493337) (lf 9445881521099197104318)) (node (node (lf 811043) (lf 2031723) (lf 811043) (lf 811043)) (lf 17114341567) (lf 17114587355) (lf 3195163)))) (node (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (lf 30239724199943) (lf 141300197744817) (lf 1153045214564942032)) (node (node (lf 95117487743109) (lf 3391835) (lf 95117487743109) (lf 95117487743109)) (lf 11879702671) (lf 7315529805) (lf 62129856897071)) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (lf 34638307581975) (lf 14430134419) (lf 17114783927)) (node (node (lf 1270064576834265106) (lf 16912810108) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723570810909) (lf 14698569883) (lf 141303956119745))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (lf 11342766245) (lf 1613893) (lf 15369789637)) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 11215908654132681342992) (lf 7449731143) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 126454038577176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719541) (lf 9003002018649834291348) (lf 17114833147)) (node (node (lf 121508719730829) (lf 123158187999296) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472861) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 12027664488512300269574) (lf 2040037)) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 62128917192781) (lf 811091)) (node (node (lf 10268893319) (lf 10469859356) (lf 10268893319) (lf 10268893319)) (lf 106115288604825) (lf 123709622509781) (lf 9445872510601273245884)) (node (node (lf 35736342732825) (lf 138552693194836) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672815) (lf 12913288357382577635406) (lf 3522833))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 1777873) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 123709085556881) (lf 9224480056518695862450)) (node (node (lf 10330320810210796666888) (lf 16912769148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 16711950553) (lf 141304359002353)) (node (node (lf 1859747) (lf 16644964464) (lf 1859747) (lf 1859747)) (lf 12819292335) (lf 17114587343) (lf 3375389))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773348923200854310916) (lf 35738356260913) (lf 1585320401457250336)) (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 132506252353681) (lf 16980549845)) (node (node (lf 1261025489527668744) (lf 1376323) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504349) (lf 1794139) (lf 141304358969537))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (lf 10847144912192639614982) (lf 1153027620231151792) (lf 8634112179769926238370)) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 15906513101) (lf 69826438094895)) (node (node (lf 86321931657349) (lf 139647641436176) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 186922681647124) (lf 17249018041)) (node (node (lf 14698111123) (lf 16644472884) (lf 14698111123) (lf 14698111123)) (lf 106115557187765) (lf 139103053766869) (lf 9482770504547611443392))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1543577607) (lf 1543577607)) (lf 12416524425) (lf 14295867589) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3457383) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 16040730831) (lf 1657386792662171728)) (node (node (lf 30238247673863) (lf 139648178307096) (lf 30238247673863) (lf 30238247673863)) (lf 106115288719513) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 990895282651824268) (lf 139650862661696) (lf 990895282651824268) (lf 990895282651824268)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3383707))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 15503909063) (lf 1117024664420122792)) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 12396716465226540220432) (lf 2056437)) (node (node (lf 118209782161559) (lf 1376419) (lf 118209782161559) (lf 118209782161559)) (lf 4228358203) (lf 136904298930391) (lf 1720444884831944766)) (node (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 12953575611) (lf 140202833862871) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1441187619047702560) (lf 193520556703776)) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 1695939) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 3506559) (lf 46731190509573) (lf 46731190509573)) (lf 9002857885867424759972) (lf 5704933395) (lf 16443416757)) (node (node (lf 972878684850667668) (lf 15033761888) (lf 972878684850667668) (lf 972878684850667668)) (lf 35738221977629) (lf 8255135771) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9463472261) (lf 9463472261)) (lf 100616656707719) (lf 581699) (lf 55531981545509)) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 14832738445) (lf 140203907735759)) (node (node (lf 117108257235077) (lf 98966247473176) (lf 117108257235077) (lf 117108257235077)) (lf 135802505322663) (lf 121510330785989) (lf 8523849851)) (node (node (lf 10477894764999764770828) (lf 12214689846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100906021045) (lf 139103322218709) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3277119) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 125908377247941) (lf 1612349146651181094)) (node (node (lf 936845489248256140) (lf 3285391) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833321) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 47832446984199) (lf 100066027552796) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297241) (lf 122609976533143) (lf 208915598770236)) (node (node (lf 104463940632718) (lf 2031683) (lf 104463940632718) (lf 104463940632718)) (lf 1564735) (lf 69825498701915) (lf 3293449))) (node (node (node (lf 84122371432583) (lf 3293511) (lf 84122371432583) (lf 84122371432583)) (lf 90673421238059478307602444) (lf 14564335815) (lf 1007723)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 132506252353743) (lf 2023635)) (node (node (lf 12282159239) (lf 548899) (lf 12282159239) (lf 12282159239)) (lf 8254873627) (lf 136903762043033) (lf 9445881521099734106334)) (node (node (lf 10625756967207516209168) (lf 16644866148) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 140200686117047) (lf 17114603743) (lf 3424537)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 106115691421873) (lf 9445746397716005191888)) (node (node (lf 9887797112474236461060) (lf 3473751) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91277957943850287122137102) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 10939924496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9002857885867424645268) (lf 14698586323) (lf 16712130743)) (node (node (lf 1269787) (lf 1925288) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 14832853147) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3506485) (lf 10000375941) (lf 10000375941)) (lf 127005875298439) (lf 1630403) (lf 1603336999258325028)) (node (node (lf 11745222791) (lf 3391845) (lf 11745222791) (lf 11745222791)) (lf 35737416605713) (lf 6376005711) (lf 140203773255855)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 9076626847213796245654) (lf 9003002018649834406036) (lf 8523833403)) (node (node (lf 121506572230797) (lf 13087801408) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472885) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 1630279) (lf 16175128745)) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 1712209) (lf 1007715)) (node (node (lf 10268893331) (lf 117658213859356) (lf 10268893331) (lf 10268893331)) (lf 101716973658265) (lf 9076770979996205891734) (lf 9445872513900345000124)) (node (node (lf 122058542596238) (lf 123159530176596) (lf 122058542596238) (lf 122058542596238)) (lf 69823350956087) (lf 69825364451415) (lf 3293453))) (node (node (node (lf 10268778631) (lf 3244363) (lf 10268778631) (lf 10268778631)) (lf 15906250925) (lf 1712325) (lf 2056427)) (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 16174948557) (lf 2056371)) (node (node (lf 7896026202252887867526) (lf 1925283) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16845889723) (lf 16711885013) (lf 9445881518900173848766)) (node (node (lf 1351843) (lf 2031851) (lf 1351843) (lf 1351843)) (lf 12819325111) (lf 140202699579599) (lf 3244315)))) (node (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 141300197728433) (lf 1153045214564909264)) (node (node (lf 95118293082253) (lf 3211615) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 5436448781) (lf 69826572574799)) (node (node (lf 117108257235091) (lf 125353990062096) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711974) (lf 14698569875) (lf 16577781975)) (node (node (lf 10537361555) (lf 17047027838) (lf 10537361555) (lf 10537361555)) (lf 68723570745373) (lf 9224371956933029675162) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (lf 11879653543) (lf 55531042086981) (lf 15906676933)) (node (node (lf 44531361882121) (lf 3539301) (lf 44531361882121) (lf 44531361882121)) (lf 11216124826914795126800) (lf 5302181903) (lf 62129856946257)) (node (node (lf 7822230220957683957892) (lf 10201423896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107974313) (lf 1761367) (lf 16980599003)) (node (node (lf 846763051944411276) (lf 126456722931776) (lf 846763051944411276) (lf 846763051944411276)) (lf 103915996946589) (lf 139103053652125) (lf 3416479))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 12027736546106338197510) (lf 1876137)) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 53331750395921) (lf 811059)) (node (node (lf 12282175639) (lf 16644276252) (lf 12282175639) (lf 12282175639)) (lf 136902151184553) (lf 14564384981) (lf 2089087)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 11732417495893935570990) (lf 123710025195735) (lf 3522835))) (node (node (node (lf 9731907717) (lf 3178833) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 972891882010476680) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 132505178579089) (lf 16980582645)) (node (node (lf 10330320810210796666888) (lf 17046986878) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 15101272217) (lf 141304359002337)) (node (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151239dc66f0e75 0x257a502c4590ba2 0xdfc1c7875b0b7a 0xcc43788338940f) (w 0x1fbc47688a88663 0xc3437583168673 0x4cc10883bf061b 0x282617583349153)) (q (w 0x282e099820d0619 0x151a506c72f0ecd 0xfcc12d4a0f8a16 0x1b643b34a1187d2) (w 0x285647d88b69427 0x1b9c3ac4a1791aa 0x42c18147598eba 0x154250cc2e10ebb))) (q (q (w 0x224250dc71b0bee 0x241c41d4a1d920e 0xc8450fc7eb1077 0x42c510c2e10302) (w 0x289647d88f89447 0x28a63a48a27914e 0x28b63428a2b8c12 0x1eac3d68809040d)) (q (w 0xaac05d4a2f800e 0x28ce0a581809463 0x1dba51ac6990ec9 0x1faa51bc6ef0dea) (w 0xc8251cc547143a 0x28f63b38a3b8db6 0x1f043e1890b1086 0x151a51fc8951132)))) (q (q (q (w 0x1ba429a4a418dc2 0x1bd429b45358a7a 0x290e38387530a7b 0x1d4a522c2e10641) (w 0x29263838a478e7a 0x1552525c50b0a4d 0x293e0b08a4d8e36 0x23dc528c9071209)) (q (w 0x154c377855894a7 0x29562f284610aa7 0x4e452bc44d0a71 0x296e51288d494b3) (w 0xc0a52ec6c70e92 0x261252fc38f0206 0x1932530c9c306c6 0x1dec5234a638dba))) (q (q (w 0x1c244ff4a478dfe 0x1e3c4de4a658e06 0x1e744e24a678f22 0x1d4a4f5ca6713d6) (w 0xd4c4c24a678dda 0xfc412d4a6986ae 0x188c3264a6b87ce 0x160c2bc89da94db)) (q (w 0x250c2bb893694df 0x15fc4f44a7194de 0x15f449d4a738b06 0x24b253aca731286) (w 0x29e64a18a778cca 0x1d5a3ffc8fb0ffd 0x14da53dc73d0f02 0x241c4424a7d8262))))) (q (q (q (q (w 0x2002540c89114ff 0x6cc541c83311da 0x238437142ff85fe 0x2a1644288e18f8e) (w 0x2982543c8fb10ad 0x1dec4e24a8986c2 0x1e444e34a8b8f0e 0x21d2501ca8b1406)) (q (w 0xd744cd4a8b91e2 0x1d5a530ca611512 0x241c4524a898e7a 0x1834547c905151b) (w 0xb2c10482489523 0x2a5633289a69527 0xd6c4cd4a979302 0x19944ed4a9986ae))) (q (q (w 0x20ca54ec98b1537 0x22b43064a9f91da 0x1dca550c85d0f86 0x1e044e14aa387ea) (w 0x280e50189ff1402 0x2a9646388db112d 0x2a9e1fa83ed1369 0x26c2554c4010661)) (q (w 0xcd2555c9830cca 0x221a556c71d0802 0x2ac64538aaf91f6 0x183a546ca8d1121) (w 0x2ace44387bf114e 0x1da255aca8d0a89 0x2ade45287c7120a 0x217455cc8af1159)))) (q (q (q (w 0x2af654388309577 0x2afe2c7836f0339 0x26aa560c7230669 0x155a4d5c9c7155a) (w 0xd7c4a14ac388ce 0x2b16530892d1266 0x1d32563c72f0ec5 0x1bfc3954ac99202)) (q (w 0x2b3647688889597 0x2b3e0d9852b1002 0x22343e188370609 0x2b4e36c876295a3) (w 0x1d9256ac4470a65 0xd8c4d34ad78e5e 0x1d5256cca991302 0x11a42ac4adb8e7a))) (q (q (w 0x29f22acc71b0bf6 0x11a42a94a7d8e1e 0x2b7e1eb876695bb 0x19944f44ae18e5e) (w 0x2152572c98f15c7 0x23c43fa4ae7920e 0x2ba642a84128feb 0x1d94575c9050f8e)) (q (w 0x2bbe48388f695db 0x21520a8c7e502a1 0x4c44aa47e59076 0x1bc41884af1929a) (w 0x2bd62c1895e95e7 0x14d257bc2cb04b5 0xb5c2154af9888e 0x2bf6258875a95f7)))))) (q (q (q (q (q (w 0xf8a57fc2e10609 0x2c0636d82e30ec6 0x2c0e4c581311301 0x276a582c90711a5) (w 0x1fa2583c9a70262 0x1bdc3aa47b98f72 0x1f9420947e98dd6 0x200e3e188029613)) (q (w 0x2c2e37f870713b5 0x29a44d1835d1301 0x207c450887a9347 0x1caa534c251090e) (w 0x8bc19b4b0d8e2a 0x2c4638b872a961f 0x494589c2ef0621 0x2c5e2348018962b))) (q (q (w 0x10a258cc2090619 0x1ef44104b1b87ea 0x1ba42ab482184a2 0x2c7e38e8334963b) (w 0x75a590c22f0661 0x1c243ab4b2387ea 0x1d0412d4b258786 0x293e2fd8a4e964f)) (q (w 0x2bc4094812b1349 0x2bc634c8768934b 0x2ca62de87070a6d 0x2682595c2eb0621) (w 0x260a4d0c9810696 0x26864d083570682 0x20c2596c27104b5 0x274400c4b2f91f6)))) (q (q (q (w 0xd8c4d849d192f6 0xd3c4c14b318696 0x16fc34587589667 0x2cde4578836966b) (w 0x2b442944b39911a 0x160c4f24b3b85c2 0x236c4454b3d8ada 0x18dc2948b3f9176)) (q (w 0x2d0e23485569683 0xbcc5a2c19f01e1 0x2d261e18310968f 0x96a5a5c2290661) (w 0x2b9c48243f987f2 0x2bae575876895cf 0x29725a6cabd0829 0x2d3e397867b0d32))) (q (q (w 0x22325a8c6fb0a75 0xfb419a4b53915e 0x2c5e21b8b1696ab 0x154a5abc6fb0aad) (w 0x241c4604b598bd2 0x2d6e39a8766920f 0x2d7637786fb066d 0x9425afc6e10a51)) (q (w 0x1c44395481f903e 0x2d8e2f7861e96c3 0x1b34582cb051209 0x165c30d4b658ed2) (w 0x2da6582876496cf 0x2c8a5b5c5b71649 0x284c2a34b238bde 0x2dbe094819496db))))) (q (q (q (q (w 0x25ac5b8c723066d 0x2d224b5c1f903f6 0x625a4c2eb0e12 0x27544da816302b2) (w 0x27561de842a936b 0x23f25b9c7e5081d 0x1d341818b75953e 0x23f25bbc103073a)) (q (w 0x2dd43a64b7991da 0x2df633d874e96f7 0x2be25bfc5950df9 0x2af41814b818b76) (w 0x2e16044818c9707 0x1d2a5c3c1e30c15 0x20ec47b4b8994a6 0x2e361eb831e9717))) (q (q (w 0xc7a5c7c855081d 0x23e25c8c3d716e6 0x2e562078b93950e 0x17fa5cbc1270329) (w 0x73c26485ff8b36 0x1b841814b9983ae 0x2e7647688949737 0x1dba5cfc5451216)) (q (w 0x23b441f4ba18e7a 0xc7c5d1c90b107f 0x23ac3d84ba58ece 0x2ea6003881b174f) (w 0x2eae1d783c104b5 0x121c0038ba710ed 0x2eb65148604974f 0x2ebe3df88f90e99)))) (q (q (q (w 0x183c5d8ca270e99 0x2ed617083009767 0x18d25dbc8eb10ed 0xbac1894bb98dae) (w 0x2ef62e985449777 0x2efe0d185ab0b3d 0xc7a5e0c3d70825 0xb8418f4bc38dbe)) (q (w 0xec41e2825a978b 0xf1654787668763 0x3c23ddc7bd0f75 0x1b7431947bd85de) (w 0x1efc44388b70a4a 0xfdc13c825a916f 0xbac50483130622 0x2f2655c8604978f))) (q (q (w 0x287447b4bcb921e 0x2f3e4578898979b 0x4845894bd19086 0x2f4e178825a9627) (w 0x28325eac1331691 0x242c304874d0812 0x1f1c3e088a511ee 0x142c2a28891112a)) (q (w 0x35c0cc47c78e5e 0x6661eb8bc481af 0x1d32448c1110a4d 0x289c30748958e5e) (w 0x182455d840e944f 0x2ad655a860897af 0x109a5eccab10c11 0x142c2a24bdb86fe))))))) (q (q (q (q (q (q (w 0x2f7e5ca874c97bb 0xc0c5f0cabd081d 0x2f960858a4a97c7 0x18225d8cbb10c11) (w 0x1d1412d4be7951a 0x2fae5c9874a97d3 0xc8a5f6c391082a 0x15dc4c54bef97a2)) (q (w 0x2fce341874a97e3 0x1fca5fac6c10e95 0xee453547f38f8a 0x18325fbc42b0852) (w 0x4144a64bf989c6 0x2fee56688fc929b 0x2ff63a686d90a4d 0x1f043e188fd111a))) (q (q (w 0x1a3e1c833106e 0x28623d8c7b30f62 0x222429347b386fe 0x23f437087c18f82) (w 0x20ce3e1874d0606 0x142c2938a811779 0x22360d081d29113 0x2ffe08583911065)) (q (w 0xc3a600c4a10e91 0x1f144224c0385d6 0x8b6116825a908b 0x19ec4cc879b1309) (w 0x6840e2479b9322 0x2bfe0858afe980b 0x9423e2c7c51071 0x84c60148399752)))) (q (q (q (w 0x2eee1a18bba9753 0x1b6c603c7c30605 0x2ffc1c8810b1813 0x302e4c2898117ff) (w 0x149a40dc81b04a1 0x303e3a48c0d97f6 0x23dc29386d90e91 0x1b846074c11910a)) (q (w 0x1b5c3194c138db6 0x21de43b8486982b 0x96a60bc3a704b5 0x254460cc3bf075a) (w 0x2e4c3a749c19382 0x307636c874c9837 0x1efc44388f90a4a 0x236646d88d8983f))) (q (q (w 0x183c3678c219156 0x30960d1859e9847 0x1fb2613c7430bea 0xc42614c83111f6) (w 0x9e41884c2b807a 0x30be0858304985b 0x2c261eb8b091719 0xbda4a6c10b1299)) (q (w 0x1b6c56f40ed81da 0x2e361a18c0295bf 0xdf2618c8590825 0xd0c5044c338342) (w 0x30de36d8766986b 0x1a61ccaaf0fd9 0x74a3d5c7ad0f56 0x221c2934c3b833e))))) (q (q (q (q (w 0x3ac37e4c3d8f7e 0xabc1bf8420987f 0x310e0ef86089883 0x1f1a5f7cbef0a91) (w 0xd0c55647c78ba6 0x19dc5f44c4585d6 0x149c61c81808cef 0x311e61c852697d3)) (q (w 0x1eb63d687c900d9 0x21643f7c8ed0fdd 0xdf2625c1811893 0x3cc0c04c4d85e2) (w 0x174c5f38bbc989f 0x314e2858be898a3 0x1eb624387ad10e5 0x2ef262ac73d0ee1))) (q (q (w 0x2a1c4434c578a16 0x2a1e3c88984910f 0xc0a62cc6c30c19 0x152262dc7bf1062) (w 0x31240c24c5d8dc2 0xf5c5ef4c49882a 0x23e43a44c5f8e5e 0x1de2630c67b0f7e)) (q (w 0x41c0c34c638802 0x319e0cf81c298cb 0x1d32634c09f019d 0x23e4635c3030db6) (w 0xc0a3dfc7bf1062 0x20c60c087f1166e 0x23e62a58a8d0c19 0x267a59bc4530a69)))) (q (q (q (w 0x1bf2636c98d0ba6 0x2d12637c51905e6 0xfec3bc4b458246 0x240441b8c6a98e3) (w 0x31d655d860e98e7 0x70a63bc07b0195 0x2acc4484c798346 0x2240c94ab38a16)) (q (w 0xe740888c0698f7 0x2f865f08300980f 0x155263ec67b0e91 0xe6c3a54c7f8a2a) (w 0x2a2c44f4c818d06 0x31da2eec5dd090e 0xdcc1e44a8b8136 0x31c263bc1c104e6))) (q (q (w 0x2340ca4c718e8a 0xd8e2c183631907 0x22b4457885d0829 0x2f442a448ad8c1e) (w 0x31f2193c327190b 0xecc60b4c879202 0x322613c83ca982f 0x322e3b18b050d91)) (q (w 0xc92646c57d131d 0x1862647c4130fca 0x10f429a4c918bd2 0x32565fd85249927) (w 0x1052625cc4b0829 0xcd264bc39703ba 0x18d264cc34f02be 0x2fec3a64c9b8dbe)))))) (q (q (q (q (q (w 0x2fee1ce81111496 0x1daa5b4cb690d91 0x152264ec64d0dae 0xb1c60b4a6394c6) (w 0x292a64fc429084a 0x19041874ca1820a 0x1bb437886418eaa 0x2842651c7030e56)) (q (w 0x3296212842b05a2 0xc3a586c5671619 0x9dc3aa86f704e2 0x32a605980d0994f) (w 0x242a655c6990ec5 0x15cc3954cad91da 0x1ad412d4caf8e02 0xa7c13982dc9963))) (q (q (w 0x2c32659c429084a 0x22e2586c7030f3a 0x30ac5c64b7996f2 0x177c2a84c2b85d6) (w 0x14742ab4cb58a36 0x32e60b689d0996f 0x2a065078a810a4d 0x27ee1db89fb182d)) (q (w 0x32ee1d483b904b5 0x5fa65ec5ef0ee5 0x311c0bf4cbf8fe6 0x1d2c57788c0988f) (w 0x2306311867b0c9e 0x1cbc577cc0d0e99 0x33065528548981b 0x30324d5c1411355)))) (q (q (q (w 0x8641874cc3820a 0xcda662c25505da 0x2742663c06100c6 0xc4460180df007a) (w 0x1a945344cc985d6 0x1b743284ccb8d46 0x1b2447688d6999b 0xa8411d48d7918a)) (q (w 0x1bec5ae8335199f 0x235e46b864e99a3 0xcdc19a8cc7199d 0x2302663c1670aae) (w 0xc4a667c72f0d32 0x334e09681950066 0x10a266aca170d91 0x232432842c98592))) (q (q (w 0x226644c86df115e 0x10a421583eb1975 0x336636b864c99af 0xc9e2a48899064d) (w 0x16cc44cc4f50c41 0x22e647688b899b7 0x231259fcb3f0c65 0x29fc4824cad995a)) (q (w 0x231e46d88c6920b 0x25aa53fc5e90c3d 0x186a663ccc702ce 0x2e5a66ec5df0b4a) (w 0x19ec3a54cdf8106 0x22ee46d88ba99c3 0x338e0c98031031d 0xc4c18883711911))))) (q (q (q (q (w 0x339614c84289913 0x339e1d98c1714d6 0x109421582d114d5 0xb1c05982ac99d3) (w 0xecc60b8ce714d6 0x8d419942ad99d2 0x339e2848548846b 0x96a666cccd0a91)) (q (w 0xfbc1994ceb87ca 0x157463f4ced8e3a 0xc4019830c98ff 0xcb402f823899df) (w 0xa6c59642398542 0x33c60798526965b 0xc4418b82ed1659 0x4c429c43178856))) (q (q (w 0x1d2452d86ce99e7 0x33de20f8ca899eb 0x2aa67cc4a70c41 0x1eec0034cfb8962) (w 0x33f62ef85528f77 0xdfc67fc3cf0849 0xfac67283329a03 0x341646a86c69a07)) (q (w 0x342683c0b303ad 0xffc1fc4d09815e 0x342e12b83ca87f3 0x85638682150625) (w 0x1dc4686c2a50665 0x343e38e873d07fe 0xbac50482a1066d 0x1bb43a0825b1a23)))) (q (q (q (w 0x3456311864e9a27 0xc4a68bc7211411 0x179c5264c2d985a 0x86c1e78330949b) (w 0x217e430885e9a33 0xff419882a303ad 0x34761fc8a089a37 0x34725e3cd11178d)) (q (w 0x1c745044d1d8e3a 0x2d426a4d1f87de 0xbac6878baa9a43 0x14e422582189a47) (w 0x142c6614d258626 0x15c02e80c89a4f 0x34ae53584289a53 0x1da2696c05f0665))) (q (q (w 0x23b44624d2f995a 0x34c614f8676918b 0x34ce1dd83ab04b5 0x34d612982570799) (w 0x34de699829f18a9 0x14e2540c50b1501 0x2e245064d39806a 0x34ee0af818e9713)) (q (w 0x26ce4d98397129d 0x1ddc3b986b10ced 0x27cc1cb895a9a7b 0xc841e787729a7f) (w 0x21926a0c6db0e5a 0x1a042228487176e 0x57c5564bb78cf6 0xb4c2154d4385d6)))))))) (q (q (q (q (q (q (q (w 0xfec3b942d38766 0x1d526a2c67704b6 0xc4418b86f70ce2 0x1dda18bc3b7084a) (w 0x8623bac7750dda 0x28c23bbc03904f6 0x7e411c4a3189a6 0x1dde0fb87768473)) (q (w 0x11b217bc1fb05ed 0x19cc35d446d886e 0x1ae633986b88d77 0x148221dc43b0c4d) (w 0x10d422a45218872 0x189e2b28a5488ab 0x1a5211dc1f90475 0x7dc10c46718ce2))) (q (q (w 0x85e0fb82168433 0x30d234ac7031719 0x1c0c5dd4a558e2e 0x3b61bc80ec971b) (w 0x350a1bcc33d1a3d 0x7dc5964bbb8682 0x1a263348688965b 0x88a113c1f3044d)) (q (w 0x7cc112422383e6 0x896216844483e7 0x117a222c42f08b9 0x7c4102445d885e) (w 0x117e33586a8840b 0x1aaa221c42d0885 0x19b431246a98cd6 0x81e0f882068c4b)))) (q (q (q (w 0x2dba2acc1710ab1 0x25fc4da46ab86a6 0x26d64b689c092ff 0x32624e0c3431855) (w 0x1c3c6794b6f8e2e 0x30d61e08ca69857 0x33124d5c14b1355 0x1bbc668425984b2)) (q (w 0x281e3838a069933 0x2eda20fc41f1a6d 0x19ac6654bb78cd2 0x331618c8cc6994f) (w 0x28ba580c2e11601 0x1edc00341f183e2 0x1ebe3d780068f6f 0x372003c7b5000d))) (q (q (w 0x205c12840dd8fbe 0x1f7e40c82508f6b 0x9ba128c81d04a1 0x209414b426f9046) (w 0x205e4398486852f 0x121a40cc875090d 0x21ec243481d90f2 0x121e43e84869047)) (q (w 0x18922c8c89d0b21 0x238c37146259166 0x21ce47286e2904b 0x1b8a43ac8e90dc5) (w 0x23cc39d46e391ce 0x1cee47a873a90f3 0x20922c8c8fb0b21 0x236c137482591f6))))) (q (q (q (q (w 0x21ce476887284df 0x20123f8c8af0fe1 0x21843ee480590c2 0x37643080dc8fbb) (w 0x1ed214bc861052d 0x23bc40b47b591de 0x202e478880a902f 0x1f7a3d7c8f10f5d)) (q (w 0x23c440c47df91e2 0x1f3647587cc9033 0x204a406c8eb1019 0x23ac432481391d6) (w 0x2196475886c90c3 0x942003c8cf000d 0x233c40e4251919e 0x1f3e45087ce903b))) (q (q (w 0x1f6a3ebc8a10fad 0x22843fd47db9142 0x201e45088068ff7 0x21ba433c8a110cd) (w 0x22843db486d9142 0x208e45088228f6f 0x203a428c85310a1 0x214c3e8480f90a6)) (q (w 0x212e429884a8fa3 0x623ecc8530fb1 0x10e400c448f891e 0x10d621a80188873) (w 0x6221bc4370031 0x124c00c448b8916 0x214e4c480188927 0x62437c9c90031)))) (q (q (q (w 0x274c00c487b936e 0x227649a801890fb 0x62450c9cb0031 0x254c00c48af9236) (w 0x5e00b84968033 0x125a459c971092d 0x4c24b400d801a 0x125e4bb88b28027)) (q (w 0x3b20fec1fd0875 0x1c0c4e040ed83f6 0x7d60fa86248877 0x21ba312c96710a5) (w 0x25b443d485392e6 0x21ee4be887c90df 0x228243ec92b1139 0x245c457489d92ea))) (q (q (w 0x664a480189143 0x107a457c7091869 0x10b45db4417882e 0x22ce3918cc4883f) (w 0x233e0b1815910dd 0x14d428c844d0871 0x236e38385af0a6e 0x238e17282e31071)) (q (w 0xc4c61680330431 0x4c00b89d091cb 0x215a473c9f7001a 0xe3c20a88e98f7e) (w 0x5644e848eb8222 0x211419048ed82c6 0xcca478c91111df 0xa043ab48f39912)))))) (q (q (q (q (q (w 0x1bd447dc67111eb 0x1c1c29b85350956 0xc4248bc5af1486 0x1bdc3a28c2d0796) (w 0x24ae1fc8b1e9237 0x24d608f812f0c49 0xbac4a9c20d0625 0x1b9c48d49718e12)) (q (w 0x23ee47d87529237 0x14d453e85190869 0x14cc25588fa92e7 0x16bc3838a490e7a) (w 0x11040488ace92ef 0x58c0ac86248123 0x262651f8a0e82b3 0x1dd44dbc2731a61))) (q (q (w 0x10a421287731383 0x272638d85fb07ea 0x272e41a88bb0c69 0x34cc20b83f30851) (w 0x105e5a6830087e7 0x109416382d119d5 0xfac21449d38856 0xfce1f98424945f)) (q (w 0xbb45a6c03d061d 0x22bc14d825b04b2 0x96618b842b084a 0x1d2218bc8630885) (w 0x285451286350dae 0x143c2868ba6976f 0x331661c852c986b 0x12b4663c27d0ce1)))) (q (q (q (w 0x1bc43aa8757061e 0x2d7c1814ccb8dda 0x2c9a5afcb2f155e 0x2c9e3ac875704ee) (w 0x1dca419cc091065 0x1a5c3644c098e7a 0xedc384825899a3 0xb44163825a84b3)) (q (w 0x33ce0a187b099d7 0x2d6a68fc3cf0841 0x13742434b5b8b9e 0x19f43634d3189b2) (w 0x350e37a85569a6f 0x20e26a3c2ed1865 0x146c5df4d4985ce 0x3c25dfc73f0be6))) (q (q (w 0xbbc6a5c51d02d6 0x24926a6c121033e 0x353e4bd89f719d6 0x35460aa80070fcd) (w 0x2d6c6a9ca8f0c11 0xba41904d558b9e 0x2d526acc1431aaf 0x1c8c175833d02e6)) (q (w 0x20926adc9b116ab 0x173c304462b8c56 0x357e38d8c089abb 0x149a6b0c4ad0ce1) (w 0x22945578a511426 0x2122509c609114e 0x357a6b1c3a504a2 0x35963c085fb07ea))))) (q (q (q (q (w 0x8623f1c0070fc5 0x1a6468a4d6784e2 0x35ae2af85369ad3 0x4dc29b4d6d826e) (w 0x35c638485bd1adf 0x286a6b9c4ad0ead 0x169c4734d7588c2 0x1cf456d8757095a)) (q (w 0x2b562dc8ad4895b 0x15440708139162d 0x169c2f8859f0a6e 0x157c6ba8ad511ce) (w 0x1cf428a897b0e12 0x4e429b4d778e36 0x17e42f988e69af3 0x1c8c0b985551af7))) (q (q (w 0x35f628a855f15aa 0x19326bfc0f50f6d 0xc7a6c0c6230d32 0x1fc0694d838db6) (w 0x30226c3c09b1b0b 0x1cc6844d898f02 0x36361fa84269b17 0x346c7c4ed01a5)) (q (w 0x3226c8c09b00fe 0x36560578d93813e 0x183a6cbc33d0669 0x51c6794d9989ba) (w 0x366e0b88adc99e7 0x22944228a511479 0x1d2c4fc4a3d9162 0x33826cec6690cde)))) (q (q (q (w 0x211c1d04d9f8e5e 0x211e1b587b50743 0x10ac21083ef0f41 0x368e33d8bb69b43) (w 0xd9c1f08251109d 0x1d2433788469b4b 0x19bc3a448478e9e 0x36a6362860e9b4f)) (q (w 0x154a5a1c1711685 0x1ccc3a64dab8bf2 0x27426d7c38b1b5b 0x29626d8cd871b16) (w 0x5c44e84a598e1e 0x5d465c4db382d6 0xa2c14687649973 0x10c421685249b6b))) (q (q (w 0xa246c18db49b6f 0x1e246c64d838516 0x36ee3da88269b73 0x21fe273881710fd) (w 0x36f638f84670aa1 0xac22187bb10d1 0xcf41884dbf885a 0x157c2aa4dc185d6)) (q (w 0x10046044dc38a2a 0x369e3348da69b8b 0x22da6e3c2610e9d 0x36b26e4c685087e) (w 0x1f8c08c4dcb870a 0x1f8e02786508233 0x373614682891a29 0x149c296843f1869))))))) (q (q (q (q (q (q (w 0x13043264db79b6e 0xed44b04dcf8976 0xedc6e04961876e 0x1343f14dd18e12) (w 0x1c6c2fd87728fc7 0x20aa6e9c73d0802 0x1b7c190482b8f62 0x375e24d84429bab)) (q (w 0x300a6ecc6230c65 0x376e19e8709076e 0x3776242848309cd 0x1d5a6b5c5151ad5) (w 0x377e38483150dee 0x175430684b90ec5 0x1c3c28a8d6c9bc3 0x378e60a874a9adb))) (q (q (w 0x10d26cbc2eb1b2d 0x1a3410c4de58082 0x3e406d85269bcf 0x371e1328dc681b7) (w 0x37a628a855f1585 0x25f61db897d13f5 0xcea4fdc1f71bc9 0x172c2a94de582e6)) (q (w 0x126c24e88b69bd7 0x37ae22b8dea9bdb 0x171a6f7c7370ec9 0x2b6a6f8c5390952) (w 0x37ce38483c10d1a 0x33a0dbc1b7019d 0x2a22279c0b509e6 0x10da6fac7090efa)))) (q (q (q (w 0x23343444df7802e 0xe5441c4df99046 0x37f63be8df29bf7 0x34926ffc84f07c5) (w 0x1c3c1778125185a 0x5d42ab4d2594b2 0x103a700c72308d2 0x239a701c7ef10b2)) (q (w 0x1d6a702c5bf0b56 0x35ec2a94e078e82 0x2b7c1904e099b66 0x61256fc83b14a2) (w 0xfd43ba4e0b8fe6 0xed409b8dc09c1b 0x12644734dc18e1e 0x38465bc86329c1f))) (q (q (w 0x384e342849b0e92 0x13ae27584f711cd 0x225227bcb3511cd 0x354c5064b95972a) (w 0x385625b86089aa7 0x357c5d082a91a89 0x10ec10c4df39be6 0x10ee1a187031806)) (q (w 0x232a70bc72f1761 0x100c69e4e19908a 0x2f7a70dc3bf1832 0x2fac2074bdf872e) (w 0x17542e7882297d7 0x61450f83249c3b 0x17542e78876943f 0x38860828a129c3f))))) (q (q (q (q (w 0x14da711c50d0a49 0x1da2712c5150ac2 0x2aec3044e279222 0x1e341e18b349577) (w 0x38a60b98aac966b 0x305a715c77b15b5 0x33a41568c9f0552 0x33a626f860e855b)) (q (w 0x38b60fd81f7061d 0x38b2717c6f70625 0x37da4a4c949076a 0xc826fbc46108d2) (w 0x38ce42a8e319076 0x105271ac51514b1 0x38de1ca86831836 0x38e623085f90aa1))) (q (q (w 0x30c256fc3d715bd 0x19d40fe4c318fde 0xf5c56f8ae883fb 0x15344b58c988ceb) (w 0x2ac4293454d8632 0xc4264cc60915d3 0xaa435d4b4d969a 0x357e6af8ba11c77)) (q (w 0x11fa6b9cd731c55 0x38f603f844909f2 0x1d8a71fc6971a29 0x38a2547c609151e) (w 0x16e45244e2985d6 0x2cc067468b8d16 0x1ac420187709c83 0xd0c691843a9c87)))) (q (q (q (w 0x8d61fe82348877 0x391609b8c190621 0x10ec3aa827d0d29 0x1c0c3bd873d1a46) (w 0x379c187443b8686 0x1bb43788755169a 0x391e08285269bcf 0x8126e6cdcd0825)) (q (w 0x373c3064e49901a 0x111602884449b9f 0x1a2411288671199 0x22f45a985248d13) (w 0x1a1470986330db2 0x198c3d448678936 0x233670a860e917b 0xc7a6ddcdbb057d))) (q (q (w 0xc8a70ac3d5043e 0x1edc6798e4b8442 0x1932726c81f1036 0x373c727c4b9096a) (w 0x34401780ce9b9f 0x394e15b84149ca3 0x154272ac2290665 0x4242964e578be2)) (q (w 0x1a5c3274e598882 0x1cb472dc6d70ef2 0xe443a54e5d8e9a 0x1c542b7872a9cbf) (w 0x172424685c49cc3 0x17260ef8a2a8b8b 0xc42731c1e50c11 0x13a430f4e658252)))))) (q (q (q (q (q (w 0x2972734c5ed1ccf 0x2ea735c6990e5e 0x178c0e981d1054e 0x20944844e6d8922) (w 0x1a643978c8a9cdf 0x39c635d87709917 0x3382565c78f1595 0x652739c909144a)) (q (w 0x1e145b04e758112 0x12bc0dd80aa9cef 0x32c0688275006e 0x39e638085388377) (w 0x2da633d872f16d1 0x47473dc0770c49 0x39ea73ec18f0326 0x5640c781930236))) (q (q (w 0x4b40ca4e7b99be 0x39f673e8e7f8106 0x3a060ab815d0c49 0x39f64c08e7f1cfa) (w 0x2b2a741c5210df9 0x14d2742c5810e2e 0x1c741f94e878b5e 0x18fc47d43f387de)) (q (w 0x225c46c86c69d13 0x3a3601a86249d17 0x151a5b0c78716c1 0x151a747c8a5143a) (w 0x38443a74e918db2 0x1822749c3910cf6 0x59c2aa4e8f9d1e 0x1cbc5d789089d2b)))) (q (q (q (w 0x2ec274bc39d141a 0x22441ce8e998db2 0x3a6e30488a7155e 0x31521f9c78107e5) (w 0x1ec0ca4e9d8f02 0x3a8605981ce9d3f 0x3a8e37f87910e55 0x562752ca1d141d)) (q (w 0x1f64698415980f6 0x59c5ae85568fb3 0x3aa627186ce9d4f 0x308a755c0770871) (w 0x267a756c2bb09c6 0x1ec3124eaf8e22 0x654758c15702ba 0x5740c94eb3831e))) (q (q (w 0x189275bc06f1d6b 0x30843074eb982ae 0xb4c50884249d77 0x379e6f38cca9d7b) (w 0x3afe02086430431 0x652760cb790e9d 0x3a3a761c18f00aa 0x3b1e5d88ec58db2)) (q (w 0x892764c7891635 0x1d3a431c7ab10c6 0x30b410c4a27944e 0x1c3c1884ecb8626) (w 0x3b3e0f28ab29d9b 0x3b4608d81270c49 0x3b4e05982990191 0x1892686c2a91a19))))) (q (q (q (q (w 0x155a76ac16902de 0x4843124ed78a2a 0x4e409286249db3 0x1c5c6968a549db7) (w 0x348c3ab4d2d85d6 0x348e381873d0ef6 0x29ea76ec05f0475 0x182276fc3bd0b7a)) (q (w 0x1a7c3b143c5878a 0x2a9655286509dc3 0x1b1a771c4890b85 0x1a646558b05960a) (w 0x3b9e28a85329dcb 0x10943ba829f1975 0x3022774cbf707ea 0x343433b4eeb8e22))) (q (q (w 0x3bb61fc87750ee6 0x1082777cc2d1d7d 0x65c0d84ef199d6 0x3bd63c387729de7) (w 0x15c477bc44b0a65 0x28744838a629df3 0x3bee75287ea94c7 0x1d6277ec2990475)) (q (w 0x32b43b24eff8b5e 0x3c0e59f85289e03 0x8525d4c3bf1751 0x188c31a4f058266) (w 0x3b660998ed89e0f 0x3c262e685111d1d 0xe546e3cdc70829 0x356410f8d489e17)))) (q (q (q (w 0x187a6a4c3250642 0x149a786c5650a02 0x52c2a445898b12 0x2bee1a88afa9e1f) (w 0x14da788c2e10605 0x1c04789c533007e 0x331666281809e2b 0x2e5a78bc10503be)) (q (w 0x77c3074b978102 0xc4417789fa9e33 0x7ac0c049fb861a 0x3c7633289869e37) (w 0x28fa78fc1050a59 0x1d92790c5d307ae 0x23dc5fac40d17ea 0x209447088571212))) (q (q (w 0x10cc21882e10722 0x398a791c3d70e5e 0x2ce41814f258ba6 0x3ca635887749e4f) (w 0x3cae3ba82ab03ad 0x14d2796ca1d1779 0x1862797c135089a 0x141c30e4f318a06)) (q (w 0x83c18645078f26 0x1ab43b74f3386ae 0x158c5274f358e32 0x112c29c45638a2a) (w 0x3ce608883029e6f 0x64279dc3bd0eb1 0x1c7c5614f3d811a 0x1916322853a9587))))))))) (q (q (q (q (q (q (q (q (w 0x1dd279fc5ef0ee9 0x1d6a7a0c6af0bfa 0x1d527a1c7070b7a 0x1a44382873d0776) (w 0x3d1e40682069e8b 0x390a477c8ef1135 0x1e3c5b54f498e7a 0x3d363e288be9e97)) (q (w 0x3d3e2aa84c90aad 0x3d4638a85610aa9 0x3d4e470882f0605 0x39827aac3550621) (w 0x21c0c54f5786c2 0x3bae3bd8eea9eb3 0x3d6e42b8aaf1e3d 0x3d7629b84a90a71))) (q (q (w 0x273a6f8cdf10a6d 0x38cc2074f1d9e3a 0x19327b0c3911ebf 0xd840c74f638d2e) (w 0xdec1ba87729ecb 0x1544030855486f7 0x145438a8b429ecf 0x3dae25586709ed3)) (q (w 0x3d9a7b6c46b0aa5 0x3dbe38a85150ac2 0x1b1a7b8c1710ab5 0x3a1a50bc633142e) (w 0x1dca743ca430c7e 0x1c447b9c76f1c76 0x3d563818f549eeb 0x2b827bbce691ee9)))) (q (q (q (w 0x1c2c79b4f798ba6 0x2b563838ad49e6f 0x2fe27bdc5150abe 0x29ac2104f7d83d2) (w 0x3e061ce83029eff 0xc527c1c5f91b35 0x3d9a7c2c3110482 0x1d627c3c6ed0dea)) (q (w 0x7742074f8999f2 0x17a42b28d9a9f17 0x3e3e0ae818a9f1b 0x2d9a7c0c2e11f01) (w 0xd4c09f459b8b36 0x18625b3c193031a 0x112c29a4f9189ea 0x3e5628c85369f27))) (q (q (w 0x18627b6c1651ed9 0x3c9c2944f978bda 0x3b7e3838ede9f33 0x3e6e26284c70ee9) (w 0x2fca7cec6f50ea5 0xf5c1904bf3872a 0x52c7d0c2e11f3f 0x1c542b5872a9f47)) (q (w 0x3e9e46c86ca9f4b 0x2b0a713c8451c4d 0x2a443b44fa98a3a 0x3eb604688e49f57) (w 0x3ebe27f80a101a5 0x3d227d8cc390305 0x25bc6dd4f498efa 0x1df46f9496f939a))))) (q (q (q (q (w 0x36ee0f2840e939b 0x15526f9c44b1dcd 0x1552773c51b0be6 0x1dc0c94fb38a36) (w 0x318a7dbc1631f6b 0x1dec3954c638e3a 0x1c1c2994fb98dfe 0x8c419b4fbb8b5e)) (q (w 0x4c438783129f7b 0xbac38683129f7f 0x3f0e04681929f83 0x3eb40c84fc58afe) (w 0x3f1e0af818a9f5b 0x3f2638e84010675 0xc427e5c1a506f9 0x83c7e04fcd867e))) (q (q (w 0xe442074fc1867e 0x3f4603f847e9f9f 0xc8a7e9c10b1465 0x5c4294fd59482) (w 0x27664ec8013001a 0x214a6a3c3fb1a8d 0x20e2429c11d025a 0x385419183d101aa)) (q (w 0xbb41874839863e 0xb0457b4fd7841e 0x3f66390833295ef 0x115601f853108a9) (w 0x29a26f4c71f1bd1 0x28aa7edc3db07ba 0x13b46904fdd8e5e 0x3f7e3978a8e9a43)))) (q (q (q (w 0x381e12d83b11c0d 0x3f8607f81130f75 0x34009801710f9 0x4943de49419282) (w 0xdd40d44fe38a32 0x1bbc3bf8cbc86eb 0x13d40094fe58dea 0x29041904fe789d2)) (q (w 0x3fa650e883b0296 0xa047f5c37104b5 0xcc27f6c7570ea6 0xbc1244fef82be) (w 0xc4124402f8072 0x238c1814ff1807a 0x37ce3858df291c7 0x395e38d851b1cad))) (q (q (w 0x7427f9c15d0319 0xe743a6437586ea 0x2240c54ff58e5e 0x3d1e7a3881a9fef) (w 0x1aea135c26b0e9d 0xc02155c2ab09a6 0x2894597839b04d6 0x3fe637b8d0284d7)) (q (w 0xf2612982570791 0x25927fdc4b508b9 0xe5c5d849658cca 0x3ffe11883329ffb) (w 0x922701ce030301 0x3304328500184e6 0x400e1f58e549983 0x254a802c73111c1)))))) (q (q (q (q (q (w 0x2c3a803c70f0272 0x157c71a4b0f82ea 0x25964b289789c6b 0x3c211ac7210469) (w 0xff419840f18dd2 0x2962804c22912f3 0x115c032500b8af2 0x2b4e5698546a01b)) (q (w 0x1d52807c6fb0625 0x3cda808c5b30ce2 0x3152809c5150abe 0x193a356c6ad0e32) (w 0xd6c7304d2f9a5e 0x2e8c3b24e618e06 0x1cbc2e98762a02b 0x349628c8d24a02f))) (q (q (w 0xd4438683a71fad 0x305c50882c89faf 0x19c2164cebd05a6 0x320a75ec4b10506) (w 0x2347e34c838afe 0x4066046818a9f8f 0x1d5a742c34f1d09 0xd74212501b8b6e)) (q (w 0x407e1618ca8a03b 0x1882810c08d0319 0x1cd44125023898a 0x14042b88620a04b) (w 0x40a61788c32a04f 0x3a7638e83ef1d39 0x3a8a815cb390a4d 0x56c7d4502d86c2)))) (q (q (q (w 0x2b0e2b68ac29f53 0x10827c4c5b31f11 0x32b4655502f868a 0x7d621981f4995b) (w 0x38aa219c4a908a9 0x1c0471244558dfe 0x34b61a18d2c8953 0x3d12712c5151ea1)) (q (w 0x1df43564e2b8f02 0x214e09888528d5b 0x37ca7a2c7111f71 0x15b47d44df38abe) (w 0x25c619f89709ea3 0x3be25d4c70d1751 0x1c4477a470b8e16 0x35e63878d789deb))) (q (q (w 0x236a587c723161d 0x1cf448d48db8ae2 0x349600a8d249237 0x35ca753c7231d4d) (w 0x1c1c6be4d738e7a 0x25de3bf89769afb 0x25ca665c6e51995 0x1c1c25649738262)) (q (w 0x2f7e0f28bde895b 0x357a722c70f1c89 0x1b946f34d5f8e36 0x348e1a18d229bcf) (w 0x10aa164c7890591 0x43c0484ef9876a 0x38de15c8e368123 0x3882776c71d1dd9))))) (q (q (q (q (w 0x1dec6b94e2183be 0x273638d89cc9ae7 0x3ea64cd808b1249 0x3ee64cd807913a1) (w 0x35fa65bc0df196d 0x19126bfc9650202 0x1d5c3ac8ddf0dea 0x191609b83c30b7a)) (q (w 0xc4402082410431 0x1bd437b827d0a76 0xf0c5928ddf0eb2 0x86638385bd026e) (w 0x9063ac8ebd038d 0x218a818c2030609 0x1dfc5d0486392ca 0x1dde3bb81c6a067))) (q (q (w 0x2c9639f85ab1649 0x2c4281ac1fd0df9 0x3bbc7df4b118686 0x1cac37786f11856) (w 0x3bbe2bd835b0262 0x3f5641d8a1d1fa9 0x3d361828f4d0c6d 0x3712280c5010c39)) (q (w 0x3bec0c04dc58e3a 0x1b6c3708aee9df7 0xafc4b7882aa06f 0x2f0c327482b92ca) (w 0x2f0e024822292df 0x151a732c3571cc9 0x129c3385039828a 0x51422c8ba6a077)))) (q (q (q (w 0x2e9e4b28a0f0a8a 0x227e40c889f0bb5 0x149281ec67d0c65 0xba4191503f90c6) (w 0x30042925041829a 0x37ea821ca25155e 0x149c292874d0056 0x37ee4b28a25155e)) (q (w 0x452822c2910d51 0x4564b287ab0fc2 0x3a7a823c3572031 0x4740c74e9f825a) (w 0x1bec805504982b6 0x14ea825c353200e 0x122c24984350b8e 0x413635a87788927))) (q (q (w 0x3382827c22b0491 0x3b047834bb99772 0x90e12181949d83 0x1d457b904f04b5) (w 0xbbc6f88493092a 0xe9c1da81fb0df6 0xc3418983b3076e 0x412c1a981310e1e)) (q (w 0x4c42bc82430af2 0x19cc658424386a6 0x186a249c7190caa 0x1dec5d04495a046) (w 0x18145468a0e8ce7 0x5340a78114951b 0x16dc3ad4cb18296 0xfb41a28330a047))))))) (q (q (q (q (q (q (w 0xa2414886cca097 0x3b8636c8ee0a0a3 0x414e27485eb0c39 0x33b265ec3f51979) (w 0x32aa82ac3450462 0xbac7e64a919522 0x415e1ca874c9f9b 0x1032729c1e71ca5)) (q (w 0xf5c1708e339c66 0xa9c13f8feaa0b3 0x74c0e881c10386 0xc7c0268152854f) (w 0x1642a941538642 0x119c65a405980aa 0x11347e84feb8e3e 0x1cd42eb87629fa3))) (q (q (w 0x4176438845ca0b7 0x25942eb85d914d1 0x1d76171875ca0bf 0x418627e84f10019) (w 0x329a831c77f1b89 0x25943d54ca792ca 0x1e4b280068f57 0x30d23d7c9650f5d)) (q (w 0x25943dd4c3592ca 0x1ec64b287b08f77 0x207a3dbc9650f6d 0x2594410481f92ca) (w 0x206e4b2881a9043 0x1f7a3dac9650f69 0x259412847df92ca 0x36de4b28db684a3)))) (q (q (q (w 0x3542423c965108d 0x25945344d5192ca 0x358e4b28d6294d3 0x36fa08cc9650231) (w 0x25946d24dbf92ca 0x33ce4b28cf29b4b 0x3522726c9651c99 0x259441c4d4992ca)) (q (w 0x3f6e4b28fda9073 0x3f82471c96511c5 0x25947a34fe192ca 0x46c09389d092cb) (w 0x1edc40a81f29e8f 0x419e3db881ea0cb 0x41a643f82b714d1 0x35a2835c10b17c5))) (q (q (w 0x27c412489fd0436 0x35a632d808d0cc6 0x41b6488885f081d 0x1d0419b822904b5) (w 0x34ba837c6ed0dee 0x1f22697c6230d32 0x88a3e4c06d0f56 0x19ca838c81b1026)) (q (w 0x17643b446738e22 0x41d62b38acaa0e7 0x36da509c5d31425 0x173464c5077955e) (w 0x41ee2e98768a0f3 0x121a83ec14b1df5 0x13c25a907f8f76 0x1814015843f01aa))))) (q (q (q (q (w 0x149c2928545141e 0x243c5578b9d1572 0x174c28589091216 0xc8c36f864ea103) (w 0x2f12841c845120e 0x87c35283dd202a 0x4216252847ea02b 0x111c7ae8f130062)) (q (w 0xa0c14081c6a10f 0x8b60fc822ca113 0x6a2845c3411a21 0x7c2077c0ef0b3a) (w 0x167618083030052 0xf1a0a8c7af02a1 0x300a846c25304ae 0x173443b508f867e))) (q (q (w 0x8a45e950918ba2 0x31aa495c3311256 0x2f4e5128b2f0222 0x3ce2635c3f90ef1) (w 0x1c847de5093871e 0x4bc2bc85349f7b 0xcfc8035095889a 0xb840a58320a12f)) (q (w 0x27ec37d8c2aa133 0x1c3c0988ec30622 0x21dc432845c93f7 0x426e14881f29857) (w 0x42760c980df0329 0x28d284fcca70ec9 0x1a645b450a18e5e 0x428e3418a6896d3)))) (q (q (q (w 0xcd246ecbc911b9 0x65276ec3331dba 0x19944fb50a5825e 0x1c643b84997932e) (w 0x3f560a58fd493ef 0x3c3a82ec7bb20b9 0x62a853c3230dc2 0x5342a350a9824e)) (q (w 0xdfc44a897ca157 0x42b60b3819292fb 0x42be292802b1961 0xfe01f80e1086d) (w 0x174c0f5814b0ce9 0x174c790854a8ceb 0x49c08d8436a163 0x2d742aa50b3831a))) (q (q (w 0x42de0af8192a16b 0x3fba85cc08d0afe 0x1842364fef8696 0x42f61758332a177) (w 0x18d285fc0290409 0x1392860c26704da 0x43160f590c383ce 0x29a20e5c1cb0385)) (q (w 0xe3441050c7852a 0xdc0e150c98702 0x2af42064037838a 0x432e8188e4c957b) (w 0xe5c29390371509 0x43363758332950b 0x3332867c39514d1 0x104a666c45b029e)))))) (q (q (q (q (q (w 0x1db40e850d183d6 0x32c0c581b5039e 0x206a869c0af02ba 0x1d2286ac205101a) (w 0x1bc418750d78e62 0x1a7453450d98dca 0x43768488604a1b7 0x1da25b9cb732131)) (q (w 0xf5c7908a4111e2 0x167286fc5d30296 0xb84181832101aa 0x6645f98ce10442) (w 0x1f14422872f0722 0x42844848a251222 0x192c5d250e187ae 0x174c79090b11482))) (q (q (w 0x42c60a583d721be 0x1a643978e730ec9 0x438e2e986049ce7 0x338436484071469) (w 0x231c51288d3121a 0x1a6433d88c3120e 0x2aec20a50e58e5e 0x6f60de80ce9577)) (q (w 0x439e33f867d14d1 0x2b8451f8a4111e1 0x32aa478c3d70296 0x3dc7264a3f973e) (w 0x2e7e1f684289483 0x39362ea86a30ec5 0x43a62f4855d0c31 0x146417981691689)))) (q (q (q (w 0x43ae2ec8486968b 0x37ba6b5c7071ad5 0x37b436750ed87a6 0x15946484ded8cfa) (w 0x12d477085449923 0x43be06d8d509dc3 0x1eea878c8211a61 0x1d2a879c1450292)) (q (w 0x282287ac7330712 0x1cbc65550f7867e 0xe5415c840ca1f3 0x1b3413286c6a1f7) (w 0x43f60f58fce84cb 0x2e7a87fc5710c31 0x23c0694b9f868a 0x12c02490a6a203))) (q (q (w 0x140c30e50a78296 0x1c8c0b98c7ea207 0x34c434086c698ff 0xf641e9881ea20b) (w 0x442666c8a34a20f 0x14d2821c50b2085 0x16dc79d510b806a 0x4d459b4f3b8f2e)) (q (w 0xc841478322966f 0x3fce0378ff2a21b 0x193a887c129208d 0x1a6465591118dae) (w 0x445604090a8a227 0x333288bc14f0f61 0xa543274ccd8442 0x4bc0c85119851e))))) (q (q (q (q (w 0x54c00387e6a237 0x1f9e2b68f3c82a7 0x11fa88ec6630f4d 0x3f0a88fc43d09ae) (w 0x44c3d851218ada 0x449602587c8a247 0x1eea831c5ef20c5 0x116c2a45127829e)) (q (w 0x8ea894d0f30f76 0x44ae0eb805d0546 0x406e3c983c32035 0x1b2896c43f0a49) (w 0x3fec2a2512f83ce 0x44ce3e8806ca263 0x4f26cbc3ed1b2d 0x376e6e88ddb007a))) (q (q (w 0x1d2a1f0c84d07c1 0xf5c3b2484d8e66 0x44de0d081cea26b 0x44e61d182511091) (w 0x17643979043090d 0x804184513b8bae 0x12c897513d871a 0x4a41a08b48a25f)) (q (w 0x21361c2884ca27f 0x45061db87970855 0xcd28a1c36b11c1 0x2bc21a3c34707de) (w 0x344a68cd1131a32 0x7e412d4d13932e 0xcd419b83e507d6 0x19b44705145932e)))) (q (q (q (w 0x12f4363466d8cde 0xd4c8a044b5896a 0x12f439a84868cdf 0x10928a3c7690ece) (w 0x1a843b4514987da 0x45360578064a297 0x453e4978dd11261 0x265c1f7896d07f1)) (q (w 0x206c39c88e0a2a3 0x454e32586c68e73 0x1de2056c2930159 0x3622149c1d709a6) (w 0x23828aac71d07de 0x16dc30d515785f6 0x7ec0fc8332a2b3 0x1c741f78772a2b7))) (q (q (w 0x1d863b088e0a2bb 0x1d846abc14d1aad 0x265c508476185d2 0x96e4cb825a9423) (w 0x2f1a535c99714d5 0x265c5fb4bc7932e 0xec64cb83b097ef 0x305a60cc9971831)) (q (w 0x265c65d4c17932e 0x335e4cb8cd69977 0xfe2596c9971659 0x265c69543f9932e) (w 0x34ce4cb8d329a57 0x35125d5c9971755 0x265c68e4d45932e 0x327e4cb8c9e9a3b)))))))) (q (q (q (q (q (q (q (w 0x962006c9970019 0x265c4e94259932e 0x32964cb8ca493a7 0x33aa593c997164d) (w 0x265c0094ceb932e 0x5e4cb80168027 0x36424e6c9971399 0x265c70d4d91932e)) (q (w 0x39164cb8e449c37 0x10ea156c9970559 0x265c691443b932e 0xb264cb82c89a47) (w 0x37da1f9c99707e5 0x265c7764df7932e 0x3bc64cb8ef09ddb 0x3fb2774c9971dd1))) (q (q (w 0x265c57b4fed932e 0x3f9e4cb8fe695ef 0x4182703c9971c0d 0x265c1535061932e) (w 0x3dfe4cb8f7e854f 0x8b2635c99718d5 0x265c495422d932e 0x265e4cb906e9257)) (q (w 0x183a837c2e711c1 0x1eec0f284870936 0x4560158f1d022a 0x5428a1c2e72285) (w 0x24c20a8cf1d01aa 0x305c186833d06a6 0x457e0ab887a9263 0x3b72837c73320dd)))) (q (q (q (w 0xbac38e83ef1a06 0x45860b783309a07 0x207a8b1c4bb113d 0x1ed41d0516587aa) (w 0x459e6868c6a8743 0x19c28b4cfdb113d 0x15fc8ac5089a112 0x24c61068930a2d7)) (q (w 0x368c3a782670409 0x305a8b6ca250cf6 0x1304536516f8d62 0x10941d38af6a2e3) (w 0xe9e1fa878b0852 0x15228b9c3b515f5 0xb4c695517588ae 0x108a169c79f05ae))) (q (q (w 0xecc508516fa2de 0x45e60338c46a2ef 0x32ea8bdc229182d 0xb5c3ba8db90d62) (w 0x40a26dcc3f50f12 0xb041658af70cee 0x28426d0c3f51b42 0x45f6212842b0596)) (q (w 0x24aa8bfc26b0b39 0x1bdc3b9492b8802 0x1c740af8401155a 0x460e57b8420a303) (w 0x5c312518594d6 0x2bdc2145187801a 0xeec1d591899422 0x45f28c5c78122fa))))) (q (q (q (q (w 0x1e0438483b71c5a 0x1d04808518d86ba 0x22bc57b8b271fae 0xedc8a08afb0582) (w 0xf9457b4fd78e12 0x28ba808c42b084a 0x40441d58d3315ee 0x390e7218d44945f)) (q (w 0x2eac794c4031e51 0x4646201825aa31f 0x57405c837503ad 0x2bce3728af286eb) (w 0x22f211ec23d0665 0xe443a748bd880a 0x46560258548a327 0x41728cbc6db0601))) (q (q (w 0x40826a4c0511a92 0x97c20650218afe 0x207a2cec3010b3a 0x252a8ccc381071a) (w 0x465c3a6519b872e 0x394c27286cea33b 0x12ec787519f8572 0x7ec0fb8312a343)) (q (w 0x46963118636a347 0x1dd48d3c2ab03ad 0x351412d871907f6 0x3cae2018f2aa353) (w 0x459e39e871d22cd 0x25344948111125d 0x25360508670925f 0x46ae0e3875b013e)))) (q (q (q (w 0x413638c84032099 0x37d2795cf2b2351 0x2eaa6fac77d231e 0x3f348d18c2d22ce) (w 0x320a8b3c70905d6 0x19ec31d518f8252 0x26d41fc8e54a353 0x25b438e82eb077e)) (q (w 0xfe460c8b18936b 0x15fc0c851ad87fe 0xee48c451af811a 0x46263c5917d0752) (w 0x7241d882c30191 0x46c604d81c1038e 0x6128d9c0b30191 0x58c59051b580d2))) (q (q (w 0xb14167825a9643 0x14a42209076858b 0x68412d42cf955e 0xec40e381c3013e) (w 0x46de2bf8f30a0ef 0x46e6386820f211d 0xc3457982092289 0xff41fb825aa377)) (q (w 0x460e0d09182a37b 0xc3437b820f2355 0x83e38483c30622 0x46ac3ad84b10151) (w 0xc3437b82092036 0x282c7328f33038e 0x1c241ab83c30252 0x3cce08981509ccb)))))) (q (q (q (q (q (w 0x26028d5c6eb1865 0x44fe4c1894b227e 0x3a828dfc209211d 0x70c15383b10eda) (w 0x8ac05b8064a383 0x8c42fe8e708457 0x2ab455491810dee 0x2fe2738c71d0802)) (q (w 0xb0c1d84bf983da 0x13e405080d3038e 0xa9e0cf82a6a387 0x24a4090813310f9) (w 0x16463988590a38b 0x40ea8e3cbcf0a89 0x2342bf847f0cbe 0xe341008300a077))) (q (q (w 0x26ac5538b1ea393 0x2bdc21349ab8282 0x1032553ccbb0342 0xb2c21451cb8566) (w 0x124a8e6c78b07de 0x96c116904d0de6 0x41141ea8bc4845b 0x4c8c344938d52)) (q (w 0x96a379ccdb0d53 0x8fc210504587ca 0x461e220907e847f 0x3ef28e7c69d0d99) (w 0x3b0c75c4fbd85d6 0x7ca8e8c18f1cfe 0x453c4a241f3851e 0x1bdc57e49459266)))) (q (q (q (w 0xc4410782090152 0x282c384830d038e 0x75402d81d2841f 0x2bf60d0918480b7) (w 0x16e57e8a6b00b5 0x328a7cafd0385 0xb540545185814e 0x453c0df8421095e)) (q (w 0x3f5a054cafd14d6 0x8bc8b04afd8f2e 0x453e1be825a9faf 0x2eac8e9d1bd1695) (w 0x28ba8ebc3c123ab 0x57c8a251d98f2e 0xbac1868af30412 0x45ce3cf9172a3b7))) (q (q (w 0xa9a7c7c0751f1d 0xb2c53542a782ae 0x34aa80ed01d0856 0x40741dd83ab15ee) (w 0x41128eec7971a57 0x38b457e43eb87d6 0x15fc7db50458e12 0x46f43728e54a3bf)) (q (w 0x282c45483131832 0x22728f0c2eb041a 0x1eea8f1c16902de 0xa9a8f2c0f90212) (w 0x2abc89642a7802a 0x46f4446825aa3cf 0x460e65d9182a3d3 0x10328f5c34b2171))))) (q (q (q (q (w 0x1a843644db59b6a 0x47be25a905ca3db 0x1da28f8c267040d 0x32ea84dcbc52136) (w 0x47ce8088cd70582 0x34ea479c2eb11e5 0x2e344bd51f594e6 0x2f1a0fbc1f712d2)) (q (w 0x46f472a496982be 0x1c0c1888c2d1832 0x274272ac2eb0e2e 0x28228fbc16f02d2) (w 0xc341048af3237a 0x39548fb8d1b1832 0x7dc54a8e55a3c2 0x250a8fcc0f30b96))) (q (q (w 0x19948fdc95f020a 0x3cc2e991f523f2 0x96c073837ca3eb 0x282c373820913a2) (w 0x8bc60c8fcd061a 0x46b487b83330452 0x46b61758a010e3a 0x16040c751f98cca)) (q (w 0x47fe1ff8feca3fb 0x1de429084910d75 0x308436645218dfa 0x7dc8fc8a94a403) (w 0x92413983f8a407 0x47ea902c71d0666 0x251a903ca011776 0x2f1c4bf8963020a)))) (q (q (q (w 0x14824b1c0f30632 0x343411881fd187e 0x3bb463588f30f06 0x246c8b38d1d07f2) (w 0x2e34616820d12c6 0x3f0490387170e06 0x3cc29f852305d6 0x75a290c5cb080a)) (q (w 0x3d6437b87791462 0x10047eb815f163e 0x269c4d4892f0e2e 0x172c8fa92030a42) (w 0x72a290c0f303ee 0x72e6888a091832 0x2bcc61691d31831 0x239c2da81cb0dca))) (q (q (w 0x39548fb85ed0bc6 0x72e17581f723c2 0x229c06a83851bf5 0x18247478bb10d4a) (w 0x116c397850b1fbe 0x40644a148f38f8e 0x3ef44f888f303d6 0x72c4f491e123ee)) (q (w 0x3cc0fb8b4913fe 0x411a290c9cf0a42 0x1484479d1fb02be 0x41449d452181e6) (w 0x1994290492f92b2 0x3ac21c4521952a 0xccc11881fd0dfa 0x246c68e83f91a5a))))))) (q (q (q (q (q (q (w 0x2e34616820d12c6 0x47e490387170e06 0x101407982eb1f82 0x3cc0fb8521152a) (w 0x3fbc8bd91da81d7 0x270c72a83ed23f6 0x45ec437452181e6 0x5bc8de81690666)) (q (w 0x30b41068bc705d6 0x1c5c3818b8d0622 0xbac07985cb0a42 0x8248fb91448a43) (w 0xed41868af31416 0x3cc4e188f305d6 0x2f3c487876691e7 0x5041998a0f079e))) (q (q (w 0x27145e382290e5e 0xc445a483b51832 0xdfc44a496385d6 0x4144b0895092ff) (w 0x28940af897f128a 0x2f1c0a08a0f1126 0x1c5c381831112c6 0xc64175852111e6)) (q (w 0xe82290c0f303ee 0x1d241b3829504da 0x1cbc5068ac70e9a 0x14862908a9484db) (w 0x41447682291261 0x257c8fd837919da 0xc6450091ad1386 0x271a479c2eb01e6)))) (q (q (q (w 0x24c60d583b5136a 0x347408288cf1265 0x305a467c9c712a2 0x24c44678933a006) (w 0x2e341888c2d041a 0xbac47987170e06 0x3ac2908a9501e6 0x433a075c0f303ee)) (q (w 0x2ec451683d907a6 0x27c422c90791426 0x3ef42e987c703d6 0x72c8f091f713d2) (w 0x27fc3978fc71286 0x142c7e08b4913de 0x72e4bd89cf01d6 0xff48de8c19237d))) (q (q (w 0xcdc19886e503ef 0x4cc4e8822f23ee 0x25ec17581cb0242 0x142c5748f248397) (w 0x27fc1bf8c0c8a43 0x233e1068971061a 0x4752479c72f1509 0x29944ff8311185a)) (q (w 0x3ef44f8862311e6 0x27bc4bd82eb23ee 0x257c28588cf1f82 0x82480090d8919f) (w 0x2c841178337237a 0x4b408e89d100ea 0x23ce4bd82eb02be 0x24c6397839715dd))))) (q (q (q (q (w 0x1fbc3278bc302fd 0x251642a8859120e 0x235c46f8bc3197d 0x1044883867f0d92) (w 0x204c34c8623128a 0x2b3a409c8771046 0x204a04ac43f012a 0x25454085d70bb2)) (q (w 0x27f4492865f13de 0x27c415782c50586 0xa1c11482351fe2 0x2d341bf8bab075e) (w 0xbac18c814123ee 0x250c0ee897b139e 0x24c44ff8a6511e6 0x2d2c8a742358a16))) (q (q (w 0x82407091bd1a26 0x475c5a6908f027a 0x25ec1758523046a 0x24c44ff8a6511e6) (w 0x72c467850b12be 0x47dc19b41cb81d6 0x48409989d1045e 0x1c744bd82eb235a)) (q (w 0x1de211ac1cb1402 0x22142e589071c7e 0x86c162c5271502 0xbac28584010666) (w 0x5047e089ef0e3a 0x45e4902481393e2 0x8c47ec83f90412 0xbac28581411026)))) (q (q (q (w 0x233e1758aad12f6 0x34741fc8fff1025 0x246c467830d0412 0x1c744bd840505d6) (w 0x3972409c95f03ba 0x2d4c2e589071202 0x27fc2938a81110a 0x25ec285837f1756)) (q (w 0x27bc37382c4919f 0x27c446791b9169a 0xccc10d82290462 0x50406f813d0802) (w 0x1c74175850b0a46 0x250c4098aad058b 0x72c50082351776 0xcca0e5c2eb01d6))) (q (q (w 0xbac60c822903ee 0x8f20fbc7030e2e 0x8241758717237a 0x72e33281ca846b) (w 0x4f211ecc2d2379 0x204e06f800902c6 0x233e1da8a0b23ed 0xfaa479c2eb2375)) (q (w 0xcdc19890d90412 0x23cc09089d1045e 0x270c1da8a0b119e 0x1a52467c2eb12f6) (w 0x25b20fbc1f7046a 0x233c38181f71292 0x28020fbc1cb0356 0x1d34114872f19da)))))) (q (q (q (q (q (w 0x25ec175837f182e 0xdf407388f2846b 0x8a4117825b13a2 0x82410683eb0666) (w 0x3f341868af30dce 0x149c5a98901046a 0x25ec1758dd113fe 0x27f463e89ee919f)) (q (w 0x27a411a82d32372 0x2a045a985d31202 0x28044ff872f0a4e 0x274409682c51bb6) (w 0x148c0a080df1026 0x142c4e188cf12f6 0x305c1f58b4a846b 0x1b946cb42c58766))) (q (q (w 0xdf407089d08767 0x2d2c198825b045e 0x8248a283eb0dda 0xb141d98b4d211e) (w 0x25ec4e188cf046a 0x8d633282eb0a16 0x8d2162c2eb1265 0x2a5407581cb03ee)) (q (w 0x72e15581d481d7 0x444a0fbc77b1511 0x225c5e788c7121e 0xdf612e8a68846b) (w 0x269a1d9c65f13dd 0x3ac1a6c34d067e 0xfae52d8ce081d7 0x417a409c05502ed)))) (q (q (q (w 0xae46e4882505ce 0x2da44848d150512 0x188c87290a10d32 0x198c32d89fd13e2) (w 0x23c41eb872f0a16 0x26c478e918f1286 0x3cc64191fa8513 0xa244af8931119f)) (q (w 0x5744e848f38a16 0x233c607493382ae 0x2b840d6826c919f 0x2f3c512890f0e9a) (w 0x2a045078e8f1126 0x6b6397850b0ba6 0xed45058b190151 0xb2c02f82488153))) (q (q (w 0x46a42e581ff00b6 0x15450e88bb141e 0x14a40bb88851116 0x24cc05480f301be) (w 0x25ec28583b51416 0x11fa136c1410a7e 0x16c21286150c26 0x17c0308a9314d6)) (q (w 0x37c21e81771f72 0x463c054826d1416 0xb4c4fe853f076a 0x27f433d88cf12f6) (w 0x27a447989c305a6 0x25ec2858141035a 0x16e07589b10e5e 0x4062030c5a511cd))))) (q (q (q (q (w 0x6b40a589430252 0x3ac4d8828913d2 0x3c944f4426d80b6 0x47ec48091af1572) (w 0xe5c498874d01e6 0x1cbc285826d12be 0x19ec607426d80b6 0x27a48b989fd0513)) (q (w 0x4a44a1814b035a 0x25ec28580a901e6 0x270c07589b10e5e 0x46bc8fd461384da) (w 0x27f433d8c0f01e6 0x347a169c97b05a6 0x27f4506897d05ae 0x19ec52889010456))) (q (q (w 0x27444428b5308ae 0x4b46788889181e 0x23480c80f3023a 0x174c0d6814b1286) (w 0x270c30982d313d2 0x142c397805b04da 0x239a02dc0eb1362 0x207a0d6c4f109fa)) (q (w 0x44a43db8883233e 0x41bc896802d05d2 0x116c783863311c2 0x12ec11689f10c46) (w 0x23647878a0f08ae 0x217c50e8acd1172 0x240c47b88fd11fe 0x19ec4bd850b19c2)))) (q (q (q (w 0x2f3c8d0889e845b 0x142c41e88431b92 0x37244338d0484db 0x19ec25d864b113e) (w 0x231c8b8889e85a7 0x3c3c44988971b92 0x142c136832305a6 0x224c512874e84db)) (q (w 0x41344f8826d141e 0x1b6c39686d70e62 0x198c4fe867b045a 0x30641d683bf050e) (w 0x463c4a1860106fe 0x17bc4bd83a71386 0x19dc6a342d39402 0x3cc607461384b6))) (q (q (w 0x18562858209061a 0x3c3c86b84bb0bb5 0x22d445d8a1d11fe 0x18cc01682048bb7) (w 0x3a92433c6231e0e 0x27c443388b50bb6 0x1ed445188090cb6 0x8b41c283951042)) (q (w 0x18543098257050e 0xb4c4a186010a16 0x19ec78e89b10282 0x463c2f7866313fa) (w 0x3ac4bd83a71386 0x41f2116c05b1402 0x24944f881e704da 0x17c12482cd0cb6)))))))))) (q (q (q (q (q (q (q (w 0x3cc06f81771f72 0x50478e8209061a 0x5de29f89b11286 0x37c14f8fb90491) (w 0x7fc86c830d0ef2 0x285419186350436 0x283c44d8893108a 0x100c32d89f104da)) (q (w 0x1b5c39881770c26 0x19ec11686db0e5a 0xb4c505866313fa 0x5048c789430bde) (w 0x180407589b11e3a 0x16c50083a71386 0x30e4519417792f6 0x9b62858529045b))) (q (q (w 0x12dc2608e8b1e1d 0x36c2260c89f0976 0x435a2edc503059a 0x10fc26087ed144a) (w 0x79c136907d1466 0x3cc09085db124a 0x18042858209061a 0x25ec1d389c31286)) (q (w 0x463c33189fd0cf6 0x2dc4e8426d9402 0x100c0e981d7033e 0xb4c505826d0c26) (w 0x52c500897b0bde 0x3c740bb918f1286 0x5de02d80eb1362 0xba136c2d51249)))) (q (q (q (w 0x1dd402182a5053e 0x283c29285cb087a 0x23dc47e8a1d159a 0x27f43d4867b0e9e) (w 0xdfc60c84030cc6 0x234499820d1416 0x1d1c4bd850b0252 0x2a94787402f8282)) (q (w 0x34c48378820854b 0x38dc3a78a2711ee 0x188c33189fd0cf6 0x3064143865b13e2) (w 0x7ac784897b06fe 0x20ec6a042d38a16 0xc340798c0f1822 0x44a46984615a1b2))) (q (q (w 0x183c4f880f90212 0x224c453865b1e36 0x18540ff8da30fda 0x198c4fe87a90cf6) (w 0x3a3c78485cb05a6 0x142c017894303d6 0x10140a089e90e8e 0xb2c1608612805f)) (q (w 0x270c1da83f50842 0x26c478e802f10cf 0x3c4188402f92f6 0x3c61778121033e) (w 0x184c44991750455 0x18540ff82091b46 0x198c4fe87a90cf6 0x172c07889d11f72))))) (q (q (q (q (w 0x7ac1698e8f1416 0x142c88789430296 0x1d1c4bd89b11e3a 0x219c202802f13d2) (w 0x2804075897b02ee 0x39fc499402f80b6 0x5de300894314ea 0x414115c1dd17d1)) (q (w 0xb4e285814102ee 0x8b629381dd0459 0x257c28591fb1286 0x18541698fc48c2b) (w 0xe9c4e142d392be 0x3ac4bd89b105a6 0xb4e017805b1402 0x45432d845b13e1))) (q (q (w 0x1524293852501fa 0x240450e8acd1572 0xe5c3a788f711fa 0x142c74785d11e12) (w 0xac4208411583ca 0x219e33189fc874f 0x27a40bc81150cf6 0xbc30a895f05a6)) (q (w 0x3fda08ac0eb1362 0x138c566892519e2 0x19ec3a78a2711fa 0x4540a0866313fa) (w 0xb4c4f481e50a16 0xbc30a895f072e 0x65208ac0eb1362 0x3445668cf108fa)))) (q (q (q (w 0x305c3a780b311fa 0xb5433d842106fe 0x24947d4894313fa 0x25ec0f181df0592) (w 0x1dd230ac3f512be 0x22263c482d722de 0x108406880b3182d 0x135c271892505aa)) (q (w 0x3104611489f92f6 0x228e046889f144e 0x18cc3078457223d 0x19c45d88a70a92) (w 0x222c55786d7143a 0x149c6078c11188e 0x228c8fd89430b0a 0x172c44489fd0cf6))) (q (q (w 0x14fc29186151d1e 0xfd44f4897b0a16 0x227c30a860e8b0b 0x27445578075114e) (w 0x27f408e812d19e2 0x52c4a182c92032 0x142c1fa85850282 0x4544e189e912f6)) (q (w 0x16c500802f05a6 0x13da017c0eb1362 0x1e4c02dc73f0bda 0xf0c532901b0a0e) (w 0x2534703411593fe 0x36c405782c30196 0x83c09089d10bb6 0x24947d48503022a)))))) (q (q (q (q (q (w 0x3994505894303ce 0x2994314897b0786 0x5dc7e2411593fe 0xb262f688e682ef) (w 0x406c3c9805b0a01 0x16e4ff83c314ca 0xb4e186820d1265 0x5e40bb44f79eb2)) (q (w 0x413c4e8417793d2 0x62c08e812d0616 0x257c8fd822a8617 0x3cc5f445079286) (w 0xf0c08a805b041e 0x250c0a585070b6e 0x26c428589e902ee 0x282c499405b93fe))) (q (q (w 0x104208ac3c3221e 0x19f442f8a6907a2 0x183c61188b10cfe 0x3a7a0bbc4e30576) (w 0x75c068893308fa 0x5dc49280b30586 0xdfc5d582870806 0x5de04689fd12f6)) (q (w 0x96c107c2cd01a1 0x100c1fd84d70b0b 0x2bc45381d70c1e 0x149c4e88933155e) (w 0x13dc079811d025a 0x1d6c33c8ead124a 0x23439e897b02ee 0xb4c82344f793fa)))) (q (q (q (w 0x249405781ba85a7 0x229c30784d709c6 0x4b429389d1155e 0x142c16980f3023a) (w 0x23427b81770bb7 0x1744500866313fa 0x3a3c2e585d30b9a 0x4544af81e50a16)) (q (w 0x18562fa88e682ef 0x1eec557912d228d 0x4204628810f114e 0x14847928d550ba6) (w 0x22260f2850b07ae 0x75c0e785f50351 0x4064185811d053a 0x25ec5d583af0806))) (q (q (w 0x13da185c115011a 0x229c30485cb0ba2 0x3cc2939079155e 0x27f404682d30bb6) (w 0x142c08a895f03ca 0x222450086630616 0x5dc0a0814d029e 0x283a0bbc11512be)) (q (w 0x3ca2185c5d31e42 0x3a3c1e186130b96 0x142c3be8dfd0a0e 0xebe4a181eb12f6) (w 0x121c30791e7114d 0x274402291e51a62 0x2fa4079831105de 0xf0c2e685d11416))))) (q (q (q (q (w 0xebc4fe85071d1e 0x52c0f5830b1402 0x142c02d81771286 0x27fc53289b11e3a) (w 0x25ec57e89e880b7 0x1e5457d41779386 0x7a449244f7876e 0x222606889248bb7)) (q (w 0x228e54080f305a5 0x228c2e9918d1401 0x2a48fd48a3876e 0x2a64bd8a8101e6) (w 0x280c39e8ccb1545 0x2a42e585d31402 0xedc31484f71146 0x2a64ff81771386))) (q (q (w 0x227c492841d1a11 0x182430281e309ae 0x27f45578075114e 0x1e542e9852713a2) (w 0x2804079811d025a 0x462c169901d12be 0x2a40a58943022a 0x16c4e183b702ee)) (q (w 0x26c4285802f13fe 0x292a017c0eb12f6 0x2a641e805b955e 0x3e3c0c5808113a1) (w 0xbe01783b2822b 0x3362038c0711b29 0xf5c70141778d32 0x270c4af91fb03ba)))) (q (q (q (w 0x250c1bf83b70786 0x13de60a8c7c85a7 0x184a44fca5315c1 0x33343dd48a39832) (w 0x21ea467ca05090e 0x4282479c08100ea 0xc324a2c8f714a2 0x42424a4c1291832)) (q (w 0x1994017494d8f62 0x23ec67c8752805f 0x258e42f88de92c3 0x25b66b9867108a9) (w 0x41724b8caaf1c8d 0xc94787897d80a2 0x22fc45a8845143a 0x20f4190497f8296))) (q (q (w 0x18d436f8bb71353 0x142c07c810912fe 0x44bc787497f8296 0x1fc45e781810306) (w 0x66c06e49b58296 0x284e12f86c8938b 0xc9e22d8221064d 0x1cdc1738e6f1bdd)) (q (w 0xc8436d876494b7 0x2a264228a8594a2 0x3562549c2210f61 0x2a8e3dd89b51086) (w 0x233a038c2cd00e1 0x612570ca1d120e 0x8845524ae9a14e 0x23e2552d12908b6))))))) (q (q (q (w 0x174426c8aef88b2 0x1a7410f864e95f7 0x2c6634090a295fb 0x2c7e2d285b5002d) (w 0x321a59fcb3f0a49 0x149459f8b530dae 0x188c5524bc38cf6 0x1fb44498ae8954b)) (q (w 0xfd477a4c15907a 0x429c4678c2a9873 0x229c0c28f0f1b32 0x21143f98a1d120e) (w 0x142c4478885155e 0xbc54a4c3f8296 0x14a40108fb0805f 0x2944837909e9883))) (w 0x2cfc44286870d0a 0x311e39786230a4a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,6789162985742096048180),(27,990895282651873413),(31,7342691439533838475398),(44,999917878961578119),(45,229254013558804),(48,9150598491985956929693),(56,779215654804922503),(72,250089580634849888059726635013),(74,2048733844561317598386226358026257),(84,170979897286676),(86,1216014784571498502),(107,1270046982634954773),(109,1531270604228059155),(110,130869245464505973024653331),(117,6752269497594676944948),(118,100067639189659),(119,116010960257179),(120,6936804533562567213203),(138,74960189979118593679458450),(140,207993875794555023565875363844),(168,1992356458997481521156),(169,51509329287318229683920247373133037572),(172,6752265019837868286089),(187,13208440781556264263750),(204,11437553318590417379366),(214,1117016417277452433),(219,66800826171962781559038094),(221,8154397711225463095432),(222,66800826230520022209536142),(229,8855513642150263242906),(248,30225580658762184805892100),(249,1324114369768120326),(250,222108194734179),(251,9408979025203170083004),(254,15436906723),(258,1315079681447600132),(259,1315106069726666756),(263,7674624750317173063816),(266,8449437547608159715461),(267,810742502202318980),(268,9445872501803636400285),(273,1324087980348203014),(274,1459221259950268420),(275,1324114369164140550),(277,25692699225588878704558100),(278,215427259534881771005071794196),(282,12655038453846748413990),(284,105014636109975),(285,1035923583082487942),(286,604172472168378250068537655444),(287,7121298999747529744551),(288,633901773527669423098173825172),(289,8265100717857529208985),(296,1806001728584532012),(300,633901773084789919550507647138),(301,102266259734690),(306,1657386792661942317),(309,1878069767647412269),(310,1116998822339616784),(311,128452353101016640017170444),(324,37783433377473435775156244),(329,77078245480477032680243350),(331,130870278536229392593764366),(338,255045269985471697525504524313),(339,8191345246966994075795),(341,131957436235919),(342,9445602261634590720145),(354,609124836972901523919157403810),(356,1117016417613070540),(359,1032474033024852090881866629126),(361,5132063705111781548637883956912150),(379,837769598330101906),(383,148568824826192081376132628492),(389,38386973832974677137874966),(390,846777897163456660),(395,1747442840008957956),(403,31133049957874784706674695),(408,855785096552431766),(412,2892057),(419,77078097667812220329992342),(422,101717107875892),(433,136900540309652),(442,67103426701358951602208903),(444,1148524020133961878),(445,9445881518899099820187),(446,428359293447726618612752400430),(464,262462633392378466706752110620),(467,96716463925156081618386961),(471,347130056125358254211174085567480813068310),(472,1139514621251829917),(473,16644382820),(482,4686022487209387999264),(484,1135012671898681519),(496,14462814842529937571886),(501,13614260143428863828028),(505,9408978994412817670306),(508,1148522920622260386),(523,19647258416744840498020384),(527,37783101318059662709923844),(537,125359158239381),(538,887298196832829572),(539,896305396087570564),(540,950348591616016516),(541,631425893781140035533712720034),(545,1459212463857246212),(546,1468220762757849127),(554,1148557009912430780),(558,1468229558850871302),(559,13503584177088541343790),(566,1035945575865442438),(579,15053020595190753755202),(581,923326993851793540),(583,932334193106534532),(585,7424129475846127265390361259204661),(586,1153045214430691535),(587,119860593524899),(596,1121517267924459668),(598,77380661434360918514974908),(602,1657386792527716423),(608,11510585533104174189197638939282566352392304386073),(629,136355616866513),(633,1085481321462112396),(635,114861087508182335874703428),(640,1153054010859307228),(643,74959156884851884319842326),(656,38386973832974677137661972),(666,990910679573102740),(670,9261364524272049627284),(678,569517405619501529370367164550),(681,999917878962077846),(684,140202229817479),(689,140202162692249),(706,515039277813558409672782889096),(708,1531276106215890964),(712,15385147559110341443610),(717,1153045214363582619),(718,435612606965043340591911241923478046261254),(738,1135030266232471708),(740,37783433354953239218593817),(749,1116971878934913049),(750,311992929939422362203222278210),(767,9371954918370892693659),(777,77075957791451526288654493),(778,1148554259388285132),(786,92368775725188),(787,123709488226454),(789,126035018191326966817792050),(800,5192923331761572799399570076770482),(802,77380587606841781669765277),(822,227056332455986),(823,9335065917328211706009),(824,1080994217999302828),(825,1148557009912447198),(826,38386973832963681350451225),(827,1148555905367113890),(836,33853944789819434383802372),(837,9445881522748665798861),(842,1121499673590669476),(852,119860593524904),(853,7969862734086948462728),(854,1148557009375518910),(860,1144046262788341934),(861,1080995317645164718),(881,1909593318791725106),(889,77380587521267341637304488),(901,1031448024491663570),(924,8377615646859404097766704512614444),(925,14905536733288342437946),(940,1153060608667254972),(942,11363577188362718978073),(944,8377402727519507583353374466564115),(954,1153061708313116862),(955,68916889132195395157598356),(973,77682671415701714238283840),(981,1751936540138848260),(982,2150158270771006118218735340797956),(983,1769950938648330244),(984,1787965337157812228),(985,11364045576467592421401),(986,1751958533056086060),(987,1823994134176776196),(988,3318039),(989,1842008532686258180),(990,7748447747163028619411),(991,1878069768117198868),(992,231452902572052),(993,1391681010038964244),(994,3547445),(995,38388006895679902000398401),(996,2435051291319650533380),(998,3252489),(999,3318025),(1000,3350793),(1003,3318029),(1004,81304430810679363213336642),(1005,3318031),(1006,3547409),(1007,1769972931565568044),(1009,1612345298024325127),(1010,2629943),(1011,7932928706945544798356),(1012,1153060608666992819),(1015,3449113),(1016,3514649),(1017,3547417),(1018,3219739),(1021,3318043),(1023,3416349),(1025,3514653),(1026,3547421),(1027,3318049),(1029,3219749),(1030,3252517),(1031,3350821),(1033,7896026202252887867529),(1035,14352044320389790793794),(1036,14499618272979467206722),(1037,1783483730447679532),(1038,14794766178158820032578),(1039,1819512527466643500),(1040,1842030525603495980),(1041,14942340130748496445506),(1042,1878068121400131634),(1045,2271773491464582780496249394085892),(1048,18135842874288826065534996),(1049,562996686692458516),(1052,3456759802610970310560007358970267057571020804),(1053,3383607),(1055,3449143),(1058,3547447),(1059,940872212773536944972848529436),(1061,3350845),(1062,1711436585125814331),(1064,3350847),(1065,815235655193903188),(1071,3547457),(1072,3252549),(1073,30225949706249592599789572),(1074,3252551),(1075,16644382832),(1078,3318087),(1079,864771401797632064),(1081,1896082519909613618),(1082,1945622115810689074),(1083,14610298737421724516418),(1084,14757962780698666025018),(1085,1134987379439861884),(1086,684627416702812184),(1087,277330608654923736974124138512),(1091,2793793),(1092,9150521906048984481808),(1094,999903583431532694),(1096,1531270608053510173),(1098,208915733127228),(1100,1153045214430691533),(1102,1008886589873487968),(1103,14056991010045139886135),(1104,657604719426961424),(1105,9408654724793481052317),(1108,828761848849604741),(1110,3579028674007997480992),(1111,9445872477612233072813),(1113,4665489063924366747346849066451097),(1115,1878060425020088388),(1116,3449189),(1117,3481957),(1118,9482761497347282509889),(1120,309521886228302928163606331430),(1122,3449191),(1123,3481959),(1126,193520556695584),(1127,32704912707004740883904877098631510030087232831492),(1131,34156213174254881468710950),(1132,3481969),(1133,9335065928322052685958),(1134,202866405654608),(1136,1860053722890649650),(1137,51177427936563469212387987540404125700),(1138,604183654732200676539210301577),(1139,136354073264332),(1140,1445724203889631252),(1141,37782068102212808392048669),(1142,1116993323170717828),(1143,1544768760739938326),(1144,38388006882169101775986713),(1145,9297920205609078169724),(1146,77380587633871627382128813),(1148,29319919505397767626555414),(1149,633901773896676373164203933900),(1154,3137877),(1155,3383655),(1163,633901773527669425848832401556),(1165,77078282130749907755303060),(1173,77075810226505036154028182),(1175,8264843990133075779605),(1176,38388006841633956350369812),(1177,136349710737540),(1178,959359089875525766),(1184,981897982155882520),(1186,14056991010046415265854),(1188,55617266207344130883035289),(1190,2150175607069896720337864199553028),(1193,73751264213560905203613829),(1200,5192923331761572848961158962184408),(1201,3023169),(1202,32040223829836485148057604),(1204,609140250592629665003625193620),(1205,968375085894385718),(1206,631425893781212124466986320044),(1207,108210298332287599078989862),(1208,1878047779360841753),(1209,544758907138954726934582444164),(1211,631425893449098665299034153170),(1212,828762948495523990),(1214,30830486412040402689474564),(1215,11419185920740388674085717241197507985438929002517),(1220,38386863152510234679238678),(1227,626473526762809309505936179350),(1232,101715093667892),(1233,101715093749812),(1234,689132662241525788),(1236,1873531533537984534),(1237,42372874782151121582560242882410913815),(1241,9297978754048064987190),(1242,8701807378604471428069004482347012),(1243,9408970012502665863330),(1248,633902378396380561943999946914),(1250,71950185134220793582696167568776003603),(1252,9445881501854723408034),(1253,1391671665264181284),(1254,77078356138423477337497762),(1256,136349240836228),(1257,77378373745326616365777041),(1258,9445872482560236716189),(1260,981901280825409620),(1269,1157562001754161216),(1275,9445881521099197178046),(1277,7969952809929598738585),(1281,141295700901952),(1282,12618036870511105556559),(1283,626473226892776360596723966005),(1284,9076653869361651949718),(1285,6936804533563372576901),(1286,1720444885033271358),(1287,1540282755446382614),(1288,1148524020670759074),(1289,13577312605488510509093),(1290,3416421),(1291,34156213174253781957345348),(1292,11363577188362450542617),(1293,9408812373322977894598),(1294,3383639),(1295,18740379517029239962648584),(1296,18740379584583234373206036),(1297,25691961310803128658108438),(1298,3416445),(1299,4612172460518827065376),(1300,194072191909996),(1301,4612235516962065334304),(1302,37783433323428041827393568),(1303,77380587377133459648880802),(1304,131401304367238),(1305,10330568524683647590420),(1306,14093884496544566927422),(1307,1153061708313116883),(1308,1265563178176757782),(1309,1396183508611162134),(1310,13023973324872827199510),(1311,314473646385412919117069566022),(1312,28317776302989068642130713966038496449290116964356),(1313,77380587570808037050065044),(1314,1396149973036736534),(1315,1148557009912430812),(1316,9445881522748330311893),(1317,186922815889428),(1318,9408852906269715611798),(1319,1148536666665402521),(1320,3383679),(1321,3137917),(1322,1121500773102297238),(1323,9002984002601855647877),(1324,972894631594729605),(1325,38387453497858540018556983),(1326,4612235519711716933712),(1327,11363487112521276694553),(1328,12416393280),(1329,15237506057473788264470),(1330,16443154556),(1331,9445872512251077689564),(1332,262470492037476332793191841836),(1333,106115691282594),(1334,1612349146651205702),(1335,14563876948),(1336,14563311640),(1337,14563876960),(1338,14563409944),(1339,16711352344),(1340,1245208),(1341,9408979022452780179644),(1342,8117540287063797440665),(1343,1153045214162247888),(1344,423386199433068564),(1345,2531613),(1346,124833028428553792187195414),(1347,1157564209166614592),(1348,130881457555906122228359190),(1349,7674552683927042113669),(1350,3579091736499086557206),(1351,4686022494356415168544),(1352,314473646385412920766806753312),(1353,119989687923298944350830596),(1354,12080980020),(1355,1474612),(1356,12416622745),(1357,14228463700),(1358,1736788),(1359,3449141),(1360,1445708813008764960),(1361,4560861745735998718637663783028614205859217412),(1362,556719068141839853339013383290131081912324),(1363,633883637795457573870428725403),(1364,1148519072331514006),(1365,1490998),(1366,1148519072331612310),(1367,3416405),(1368,2892117),(1369,29319661241973535297241117),(1370,3579091736498885148704),(1371,1589840494832894014),(1372,3514721),(1373,3579091724402780667936),(1374,1391648023146627120),(1375,155039394127890),(1376,7932955736791659724950),(1377,1040449725516685462),(1378,12415664152),(1379,1720444885033402462),(1380,235303877951548),(1381,9335174032859279851704),(1382,3449173),(1383,210474592166844174227206209548),(1384,1535756613347213332),(1385,115465033918161135642271766),(1386,1139529467276443853),(1387,1720444885033402430),(1388,12416393268),(1389,9445881522748867313852),(1390,999917878961684615),(1391,15237582613718174720022),(1392,4605248180335926218953484603356482119204487172),(1393,15033770080),(1394,1835104),(1395,3137857),(1396,6937351691901245574968838457573383),(1397,38387453479834795660148768),(1398,38387896273750158727315488),(1399,255044968012293734397450125334),(1400,14093884491596093440062),(1401,1112492474403037332),(1402,119307481849884),(1403,869296994543542434),(1404,990910679573176468),(1405,34155954870289456265691158),(1406,13208377720165357772847),(1407,11363577185613537116185),(1408,945882303675396962261567692846),(1409,756688860037677108),(1410,1724940787072729168),(1411,1116976830227316788),(1412,38385793097219529056239648),(1413,16980549716),(1414,9187491976833968570549),(1415,7932928714643804070023),(1416,9445854496201421283509),(1417,9002857885867424587923),(1418,9002970478057333629075),(1419,968383332164452484),(1420,2535581007852476998544656895000622),(1421,1153061705292906672),(1422,9076901584935490994326),(1423,1013431426018943123),(1424,7010591510957722378375),(1425,1148541612990840974),(1426,1153060607526084765),(1427,633901773675207329297907171490),(1428,9335025395928627650708),(1429,9002857885867559002260),(1430,105015844151461),(1431,3416373),(1432,101716168220726),(1433,1121498023316365366),(1434,9335174030109158318237),(1435,8449599696438547423365),(1436,2793781),(1437,25692699239113973116993556),(1438,14563876950),(1439,3984951637365402255428),(1440,30528992889958886600376340),(1441,1108004270019068039),(1442,117110270566547),(1443,7748456756011550802067),(1444,9334881264245931221140),(1445,7010591510958125162646),(1446,9002857885867424759941),(1447,4686036006804967432272),(1448,9003002016999425859732),(1449,3514709),(1450,118210453495989),(1451,9076770979995400429718),(1452,1013428677844189334),(1453,1720444883154198590),(1454,950360688727212182),(1455,15384967400829514850324),(1456,9408961008054002262200),(1457,1153061707440652496),(1458,38387564232372776082063408),(1459,4381525419301844682499234724905092),(1460,38388006967746293205024816),(1461,9445872513899069612189),(1462,115465033918152339079282710),(1463,1121500773102272665),(1464,7932928714643804045462),(1465,215421214167891416914290016281),(1466,3121461),(1467,4612235486722340921369),(1468,3121509),(1469,169882936098876),(1470,1711436585461653564),(1471,74357940935342691024781490),(1472,972894631258988692),(1473,1445688469291941908),(1474,972861642219094161),(1475,12986944728737794727953),(1476,38388007008281438160666684),(1477,3121463),(1478,1121496924677243028),(1479,1855518784765788192),(1480,38385793119740276106379296),(1481,3121473),(1482,4686035980413936566304),(1483,7969822195093232361605),(1484,76775054650753708889129102),(1485,1387154318989631508),(1486,3449175),(1487,1153027619761291433),(1488,9445881522749001547998),(1489,3137847),(1490,38387896201690914952200230),(1491,31240779577655527425639675988981227375052806209540),(1492,8449437548707872874653),(1493,1139514621721690274),(1494,4612235516962065334352),(1495,229256563998780),(1496,4612235510914549776416),(1497,4612235510913610252320),(1498,1387141674270367780),(1499,1878069771338817572),(1500,940942028867029695485570416676),(1501,140200014946457),(1502,12618144956902162448454),(1503,139102919516317),(1504,11806488200064608370720),(1505,4612194980716322897988),(1506,1396149973036736550),(1507,609140250592629665003625169044),(1508,235851754487888),(1509,210562987049040),(1510,3121495),(1511,3514711),(1512,2810167),(1513,15385147554160458506269),(1514,9334881264245931221125),(1515,3579091724402914983968),(1516,187473242865696),(1517,1153027620231053373),(1518,1540282755446382662),(1519,4612235510912603635741),(1520,19647332235247982129479712),(1521,19647332235247982129446932),(1522,1531271707766464537),(1523,188572754493472),(1524,3136315805293932101652),(1525,37783433354935644885319712),(1526,37783433354935644281241632),(1527,26297162157928486757777430),(1528,136903761657940),(1529,14020088513050473668653),(1530,63478344906699133715569547204308222012),(1531,9445602261634255175837),(1532,12987016787982039916561),(1533,4612235505416387600413),(1534,14021056788617746677780),(1535,562996687028002841),(1536,1711436586065436741),(1537,9002857885867559002276),(1538,990895284665163916),(1539,562996686222671901),(1540,9445881522749001416894),(1541,7084360464604760547353),(1542,4686035991410395021332),(1543,4612235516961259929620),(1544,1855551773201834004),(1545,563009332753883156),(1546,125731495221105833000747015),(1547,869298644079460514),(1548,851279847053607069),(1549,176480005750844),(1550,208915598565436),(1551,1878069769795043388),(1552,3023201),(1553,4169450602749797728288),(1554,9224371956933029675165),(1555,1148538865957093533),(1556,2531609),(1557,262474119257666047147430658054),(1558,9002839869819446468756),(1559,11363577184513824161817),(1560,1265547233580154912),(1561,9224227824150620029085),(1562,262468981064678267941168398340),(1563,1720444882952634419),(1564,1148555360644874433),(1565,999903581418209427),(1566,229253879316500),(1567,255176816902262191832945639152153634224419724253609988),(1568,210474592166740587587016228869),(1569,1585320401456832537),(1570,1148554806459539606),(1571,172884213672609159017933380196995961438263),(1572,19647258394216945212899336),(1573,19647258394216945212899348),(1574,9224227824150620070042),(1575,1261089811427696662),(1576,4685909891720340357152),(1577,3210116292387652419604),(1578,9445881522749001547966),(1579,12618144956902162473030),(1580,106389641590200916993515552),(1581,1878034033519509524),(1582,1540278906014556182),(1583,4686035980413802307616),(1584,1878069772278440037),(1585,1148555359906676919),(1586,10330415389651463372805),(1587,990895282651824275),(1588,7674638263315883761806),(1590,1144031964371361887),(1591,75566940623001156706558099),(1592,1148553160883421371),(1593,1927609364018274324),(1594,176478126473248),(1595,5111711971772919535662975778193548),(1596,990912327162503316),(1597,972878684850667665),(1598,1711436586065731685),(1599,1013431976379195575),(1600,14020088513050473570349),(1601,1013411082570768532),(1602,1400667318371532822),(1604,5111771392894879038909064716451988),(1605,38388006967749042118574128),(1606,136903761657952),(1607,19647332212727234408218646),(1608,123709823836368),(1609,990910679572709445),(1610,209462670016580),(1611,11806479192864883712025),(1612,3579091735399373209620),(1613,1603340847750209572),(1614,945894393560854486646461612094),(1615,77378373754333815486300305),(1616,1531271707766267929),(1617,633901773859715317825550090421),(1618,77380661164111953577394321),(1619,314470321470415540720478142508),(1620,936845491261546632),(1621,14093884496544566927454),(1622,13245334269153927553118),(1623,9445854497301537136824),(1624,215421516141055859897210675204),(1625,633897844481704544926036197520),(1626,9076811514592278274246),(1627,9076770979995400183955),(1628,1117010917370028164),(1629,869298643609600157),(1630,9445881521099733999809),(1632,31133455808773400576704534),(1633,38388006841633956014825497),(1634,3136252754899148914708),(1635,1080994217999302821),(1636,614092010897349643393312153734),(1637,633901773785977887723682726069),(1638,13209409044479287418887),(1639,38388006967746293205008422),(1640,1657456062096048176),(1641,73752444818694071368491141),(1642,1607847196761096240),(1643,77378373727311667630719133),(1644,1612356293946564678),(1645,1153060607929024717),(1646,9445746396066469306525),(1647,972878685119127685),(1648,14020088513050473963580),(1649,972878684850667653),(1650,9445602264933327036583),(1651,1540347076876484630),(1652,1585320400316006417),(1653,869296994543485073),(1654,9408708773487305965734),(1655,846777897163235461),(1656,186926976639058),(1657,14647012062339038109700),(1658,4612235519711582486576),(1659,77681158625073231324913800),(1661,1067447680156934276),(1662,8302021240249378193558),(1663,1153027620096901183),(1664,1153027619827474493),(1665,633902377621486703160067530920),(1667,999903582626168977),(1669,9298023808193663434908),(1670,9076874545743393079471),(1671,77380661434325732129390767),(1672,9076626847213997645974),(1673,626473526762809314453939830934),(1674,1612349146651205670),(1675,8523251547150365401238),(1676,7748766889280406320438368174661726),(1677,999900284628361366),(1679,869298094524989503),(1680,1071978770998018193),(1681,77078356174451172697350306),(1682,7969952807730374049939),(1683,38388006850642804537008153),(1684,792725353370058887),(1685,77380587377133458709299353),(1686,1121500773102297223),(1687,38387564200851427920691238),(1688,123314603042287727034376258),(1689,1139516821281816738),(1690,1135011022027219100),(1691,13577312605488041033805),(1692,73752444949314401467441285),(1693,972878686863958164),(1694,633902378211998707192077582498),(1695,9298194926832661831741),(1697,9261373529272213880982),(1698,77380661402821424854696098),(1700,28317776268961662879810841786126476643739688386564),(1701,968371786755506323),(1702,118209647976595),(1703,1116998822943662096),(1704,25994340335139282386731012),(1705,4686035998008270110752),(1706,572010485097414688),(1707,1396163717401862163),(1708,1396149973036507155),(1709,1117010918041362486),(1710,1585336894333083680),(1711,633902378470248625024578281678),(1712,1080994217999442092),(1713,307041168527758110209454997532),(1714,140204712845505),(1715,1026918033095172228),(1716,7261716711983865277774860972449893),(1717,1139531666433941652),(1718,990910129817165981),(1719,73752592536779443454517405),(1720,9335025395928627847325),(1721,9408979025203169960124),(1722,1148536666665402575),(1723,9408979024651468054709),(1724,8117540287063797440645),(1725,136354408882380),(1726,1139547059596730551),(1727,14942159953224739758086),(1728,13208440776058035019846),(1729,14094708658021262041135),(1730,936845489248239749),(1731,936845490053587077),(1732,9408979023552426025150),(1733,114361021636743),(1734,1153061705292939440),(1735,932341889620869256),(1736,8043699247228908609669),(1737,6494033123002691993736),(1740,1585329197751574560),(1741,122060287959175),(1742,208924121587772),(1743,14020097521898996146236),(1744,2843688058649446958809718829738027198740447389),(1745,1878069771674361892),(1746,38085074315869460290191404),(1747,25502392427),(1748,12987016794579310878752),(1749,972895730905170070),(1750,208915598377019),(1751,208915598368797),(1752,9150521906049991196817),(1753,136353871487108),(1754,945882908765622169971961856047),(1755,841831266974903526344485814276),(1756,77077913330981369382453405),(1757,11806353092076257116189),(1758,1040453574210543826),(1759,3099395315889445421062),(1760,959372835784401053),(1761,1108007568553975958),(1762,1153061709319749815),(1763,114859759342582637286236192),(1764,1878069770868924493),(1765,208915598417979),(1766,886461785994385625646570528800),(1767,108211847827261846859669536),(1769,1153061709319692471),(1770,1396170314471628822),(1771,1459212464192790532),(1772,1603340847884836932),(1774,1513271053555212304),(1775,77380587498732848476881044),(1776,115465402853049207104331808),(1777,114861087508179586625601596),(1778,9076766462650871070886),(1779,633901773785923822537653264552),(1780,127008023158934),(1781,972895727079120967),(1782,126044094007425630628061232),(1783,1720444884026376251),(1784,5111771402567281864138860839272596),(1785,125908847091925),(1786,77078356138423477673042082),(1787,8043748802220791185540),(1788,2271899778577775274351287710793772),(1790,1148557009375109293),(1791,14757962747159199006766),(1792,972895731106373767),(1793,19647332235236435579551764),(1794,1139547059999326365),(1796,9150557956290641444996),(1797,1950076232515371016),(1798,1153061708313116865),(1799,136354073264205),(1800,1715930838434857028),(1801,4612235513113841639501),(1802,11437445232199360462895),(1803,4686035998008270094368),(1804,2941239),(1805,5192928282312693409316950403989661),(1806,122408425186410819356295234),(1807,119688342092277903713206338),(1808,38386973864499874327928857),(1809,186923084324932),(1810,1121518367436087446),(1811,1400689310483333182),(1812,1148536114828992693),(1813,1148557008569901229),(1814,1098981675520925859),(1815,9261364504478491115668),(1816,1860020734655873046),(1817,19647332235249081641205782),(1818,118211795656837),(1819,563012080190726176),(1820,1108004270019068111),(1821,1080995317645164735),(1822,972890232742617221),(1824,936845491261546636),(1825,633902378359595188227398795426),(1826,64382089111547529435299997),(1827,1531270608053313561),(1828,1787957642321502212),(1829,11437445226701466550279),(1830,14093884496543895789647),(1831,1612345298024800335),(1832,936845489248256133),(1833,11806208974138261053457),(1835,1148538315999994054),(1836,1531279404347629573),(1837,7261734063094274079615482168401958),(1839,14020088513050138124341),(1840,1153058408234393753),(1841,1585320401457127453),(1843,1153045214564909263),(1844,140752589619407),(1845,4686036006805302992976),(1846,8302021206160155213958),(1848,5192928280497201575421971143008406),(1849,38388006967746293205024828),(1850,972878684850651281),(1851,9408961008054606430392),(1852,9187451443338951557268),(1853,7969822202790551986329),(1854,972878685857325108),(1855,972878686729740421),(1856,92369245626500),(1857,5071211541165059919798140304507026),(1858,1139547610023387289),(1859,633901773121827542679561085076),(1860,5192923331761572848966106428833989),(1862,887301495367737478),(1863,3579091736498884837398),(1864,1540298698834763798),(1865,37783101282035263066349621),(1866,74357129233564152391721113),(1867,4686035996356855111709),(1868,4612122919273859874848),(1869,37782510954692559136620573),(1870,1148557009173881015),(1871,7969822201690033627269),(1872,855780146803818641),(1873,9335174032858675683512),(1875,65289927250955564112724121),(1876,13577312604388260708369),(1877,7785255666367503343748),(1878,4169450602748790964241),(1879,136905774923902),(1880,756688860172394633),(1881,7969822194543208071313),(1882,972878684850552967),(1883,972878684850626695),(1884,756688860172304516),(1885,202866405539872),(1886,131957302001805),(1887,108313439436965),(1888,4612172463818771234852),(1889,972878684850651271),(1890,4538335942979289874454),(1891,37782510954693659118010390),(1892,1148550409084141744),(1893,604183654732200676539210301572),(1894,7859159753297432559764),(1895,29319661241973536102719517),(1896,756691059329900678),(1897,788221753742688392),(1898,100616589467780),(1899,9076770979996407218326),(1900,815243902068105350),(1901,959366237707739270),(1902,609136019573626447386241253544),(1903,1148557007496159389),(1904,945889557857589533980372901967),(1905,8265136760400524206236),(1906,38387896287284599861264464),(1907,1108005919353659542),(1908,77380661294719091550208157),(1909,1148557009912316094),(1911,77380440032880393752739993),(1912,58337681405932864185581713),(1913,10478448724796764299284),(1915,9003042553245705347282),(1916,9445602261634590834845),(1917,28412966877236173258014740),(1918,1035925232349929606),(1919,9445872506202488479932),(1920,1616862093402554430),(1921,32644723813297375276466196),(1922,8449437547608159789189),(1923,1603340847884836900),(1924,436899197472735254),(1925,14020966716623856967712),(1926,1153054010859307223),(1927,12617964804669589348377),(1928,1387141674270367764),(1929,9003002018649834406021),(1930,9187469459386929922181),(1931,3579051193653321211926),(1932,1585320400517308441),(1933,10330613566177009647636),(1934,67),(1935,1531270607113789465),(1936,103670074941846170930438166),(1937,38388006967726499579748405),(1939,1535760461839351828),(1940,1153061708514443439),(1941,77380661375799826956173462),(1942,15237582615368918777926),(1943,990910679572783237),(1944,1013431976714764433),(1945,25691666153874806527926278),(1946,9445881521099398504670),(1947,1031443076219551892),(1948,11363577188362316300317),(1949,1139540463197888669),(1950,7969822195092963901588),(1951,1153061708313141438),(1952,1153061708514320574),(1953,9335178530960543547549),(1954,1148557009912266936),(1955,1116979029519540358),(1956,1148557009711145135),(1957,9335178538108174377117),(1958,30528992813381748808515604),(1959,9076770979996205965462),(1960,127008022667411),(1961,36875853429412795251048468),(1962,9187347846801680384148),(1963,9445854496201354256537),(1964,6789163011584847675537),(1965,1445702214193750041),(1966,9002984002601856114836),(1967,19647332235249081641074710),(1968,309504657153557798708773650454),(1969,1612420065151172678),(1970,9187451432340009697428),(1971,9076798002144061571207),(1972,1121515068901204103),(1973,1080994217999245484),(1974,8191327264457945718919),(1975,1121518367436087431),(1976,9076798001593970114695),(1977,633902378359595187678180262094),(1978,633902378359608698477062373582),(1979,5192928283521914457924095165841624),(1980,115457101809195093984813111),(1981,139102651064525),(1982,12987016787982039588881),(1983,7121289990348714901666),(1984,11363757329598631878676),(1985,118761685901447),(1986,9002857884217955917972),(1987,1130525566757953671),(1988,9445872500154570481852),(1989,11806208975238779346969),(1990,15101255815),(1992,1013431976714764493),(1993,1031445275444158612),(1994,9003002018649833898131),(1995,1013430876934635727),(1996,25692699239116721896177684),(1997,1153061706366836926),(1998,9445872510601273245907),(1999,11437553318590417354774),(2000,11437553318590417379350),(2001,93696436884977388666396697),(2002,1153058410180829368),(2003,15680241429891399680048),(2004,16644120592),(2005,38387453493361538668937248),(2006,4949472509237705193106983221379220),(2007,8892253978219175354504),(2009,9076798003793396162710),(2010,972878684850667655),(2011,972878686863958151),(2013,9335065929974743187652),(2015,7859141737249454194841),(2017,972878685924434070),(2018,1013411082570768534),(2019,828762948092764308),(2020,1148518522240155798),(2021,9224227824150620029075),(2023,11806479192865823432736),(2024,7969952820925654245509),(2025,84628017489329076144701465),(2026,15237433991081509568537),(2027,855785096552456327),(2028,8523251547150365376678),(2029,2576128490155799620174094440783916),(2030,4686036004055785652256),(2031,4686036005155297280032),(2032,15089819494550180372486),(2033,959366236768223379),(2034,1148557008301613246),(2035,123709689569415),(2036,15237433991081979469849),(2037,1040455223679320279),(2038,633901773896676362166604251298),(2041,972861642084851847),(2042,1711437685778194461),(2043,828746454143238289),(2044,77380513828852892930859183),(2045,1468229559052197894),(2046,37783433305411992103944221),(2050,15237573608719688286258),(2051,7859141737249454235781),(2052,828762948495548566),(2053,959382181498790021),(2054,6124994650490130194503),(2055,9002961468658854166676),(2056,77378373745326616365834402),(2057,125908511531156),(2058,4686022490505305563183),(2059,14093884498193632993367),(2060,828755250437603476),(2062,77378373745326615426252953),(2063,936844941103079560),(2064,1013402835159793812),(2065,76473782561670216627486877),(2066,15385156568508619440178),(2067,1153054010859290837),(2068,9224227824150620070045),(2069,169880251416596),(2070,9335174032858675683481),(2071,7121298999747462693033),(2072,11363649242107861958661),(2073,9408979023553500029150),(2074,75566940623003356736667826),(2075,562996686692442132),(2076,12617996332616565071891),(2077,594282856013721352389382185113),(2078,13134590742771008118852),(2079,6896266878942124295345860362944516),(2080,1396163716931960851),(2081,15385147574503235821645),(2082,76472859994756559123423401),(2084,7969961814929628668051),(2085,869295344739205270),(2086,1148555359436914863),(2088,1657386790648406055),(2089,1153061707440685263),(2090,9408879915220948369577),(2091,1711436586065338413),(2092,38385793119740276307787798),(2093,1720444884026613847),(2094,30830486412040401280090116),(2095,2576128491667288936085707345477676),(2096,1013429776952729733),(2097,140204712927415),(2098,30830043577577798159613956),(2099,262463237744553761983627837444),(2100,152464114477142015958780054190553332850734),(2101,210469454010749894714980565017),(2102,1724914395572043808),(2103,15237573608719084118071),(2104,32038674285319895036256262),(2105,14093884489945752133694),(2106,9335174032859279843512),(2107,76472675441733133644497041),(2108,29319808824936074953621524),(2109,14093884489946423287870),(2110,28412966877248818111520788),(2111,262470492037476332790507159556),(2112,7768477347008829157950831796592706),(2113,130881457479341079802462230),(2114,8154433770812364849288),(2115,73752444949314405293146245),(2116,72544293960510363820859540),(2117,9076622342514455814294),(2118,864795044384989340),(2120,119687567288493311217205314),(2121,11363577191111095369757),(2122,120960574496901),(2123,7859137233649826865285),(2124,11437373172956055117849),(2125,63476925073653995207123740383540322310),(2126,972878684850643080),(2128,14093884498193834369086),(2130,7969952807728494739589),(2131,103374594950219900188172295),(2132,6789108968389319131269),(2133,12617996332616565317651),(2134,7969961814929762885768),(2135,56493954600969034386773374402056871957),(2136,314473646016451012195346997273),(2137,534850247008262335703962157190),(2138,609133602681357522099328303254),(2139,972878686863958152),(2140,1013411083510423705),(2141,1035945575865442455),(2142,9076653869361651949734),(2143,1315079681447600149),(2144,1603336999258267693),(2145,831924723608170158330090889241),(2146,101552757571491348361781273),(2147,2251609936497372893390938420232236),(2148,15089914069593136472110),(2149,1900524953319499691610939065681275752275786290126536212498),(2150,9076901570639759335590),(2152,11806353092076257017881),(2153,5213210680429446571823748202168455),(2154,32038674276312695781498884),(2155,208915598770267),(2156,1112492474403037348),(2157,18777597050402363529304283675741339692),(2158,980554900497293905711885549634),(2159,38387453493357689371549721),(2160,314474553079777614694311190581),(2161,1585336894333050960),(2162,108505778346419773397311553),(2163,2292182188181463838263381710028846),(2164,1013430876867567824),(2165,1010197459362780703868869771330),(2166,1720444884026400827),(2167,6896232216620433909786073026838532),(2168,2292174757820739162940200808988716),(2169,15089828501747556081668),(2170,1711436585125765173),(2171,9076653868811761819798),(2172,14093884498193834369118),(2173,11806479219254303899693),(2174,96718677692073663508422681),(2175,1013431976714739920),(2176,936845489248206861),(2177,1153045214564941969),(2178,67798092021284019367320485770694336578),(2179,14905541226988472623148),(2180,945894393560868001294238400574),(2181,8117540287059636330629),(2182,1396146124410445846),(2184,1612356293946564646),(2185,115465624213973144219402278),(2186,6789163013784072274053),(2187,119989097627488584571437060),(2188,1612345298024652847),(2189,65289853400911829846261893),(2190,9482770504546537439401),(2192,968375086297063574),(2193,119989023840511190087385094),(2194,2619734905938841247748),(2195,123615875086332472095555588),(2196,8296352310013454361379438493581316),(2197,8486502177488550289558),(2198,1531279404348096589),(2200,846849518089057877544720277510),(2201,1841981044291584004),(2202,14093884496544365289527),(2203,855786744074911886),(2204,307041168638452088749129302044),(2205,8458775002182810373307018299220034),(2206,11363649248705133256724),(2207,9334809190150695190556),(2208,9335065917328413073584),(2209,15237452002731642806327),(2210,74356059178275094828253334),(2211,8276168942867201469388755357417534),(2212,1153027620096901303),(2213,14093884491595489198127),(2214,7305658333200229924999),(2216,1148522920622260288),(2217,111225344855151932405768231),(2218,1148557008100139191),(2219,124826092322162294972129317),(2220,9445872500154973225117),(2221,1107989974287311011),(2222,9445881521098123124919),(2223,9297848146914723266684),(2224,855785096552431751),(2225,311992929976338370547667230786),(2226,122105418783589787358388268),(2228,17614218290707897049534109230584750124),(2229,9445872500154972741785),(2230,126041290156376220447965188),(2235,9408708777335999340706),(2238,77380661164111953577451682),(2239,69292256571961899991677416072374534150),(2240,9445881505702410117273),(2241,477902285929774019376743424155),(2242,981897979001675909),(2243,17614319690375003757757909580850020358),(2244,77077322904561673680732317),(2245,9408978994412817555618),(2248,1148522920823586978),(2249,1711436585125814325),(2250,12617964804666367746055),(2251,1387176309222187044),(2252,14905446628856040955950),(2253,756690507694350397),(2254,14020912673427993042980),(2257,1098979476296196244),(2258,1603338098971279396),(2259,8855513642150263242902),(2260,13134644792563807584292),(2261,9224475523229704216733),(2264,42041297915283468415186856136252915845),(2265,792729751416569992),(2266,10330320810210796642311),(2267,1013431976714248337),(2270,105015642783906),(2272,42706622005503510368926361760004472977),(2273,5131994385304842168995730452258952),(2274,6678405983748827086872),(2275,1932095923027591238),(2276,11363649248705133297709),(2277,11806425149670295044143),(2278,77077322904561674620346537),(2279,13577312601638340788271),(2280,7969822201691040325780),(2284,76472859994754360032960674),(2286,76472859994754359093379225),(2287,1013411083510292615),(2289,1008906931979452512),(2290,15089819494548301324294),(2291,1878056575655624781),(2292,67102135280663800927461526),(2293,123707340431513),(2294,13577375657532561162287),(2295,7464206541237453797132598775955460),(2296,1315106070867517444),(2297,77378373727311667160957085),(2299,136351724003460),(2301,1116978479696093205),(2302,9187491959788853706900),(2303,5192928284428645734132113135296674),(2304,1589832798251384880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c3e891e51545 0x1764623843f0882 0x52c19389890bae 0x311e285894307ae) (w 0x417a635c2910ec9 0x372c82b82910d0a 0x240419287650e92 0x22145a9884514a2)) (q (w 0x321e39783d7111e 0x408a32bc65713e1 0x32fe18a86f72112 0x217c40790fb0409) (w 0x10fc481897f090e 0x2f0c63e85271cb2 0x1cbc6238c870cf6 0x26242eb85d90a16))) (q (q (w 0x25fe4a1814b07ae 0x1b7c028903d1855 0x22ec19283211e1e 0x22144458845143a) (w 0x52c2858525111e 0x8340538cbe988f 0x70c022819f13a2 0x16dc07991e5038e)) (q (w 0x28748538182814f 0x223c44288430fe6 0x29c29389b51546 0x10fc22084870fa2) (w 0x29e4f7814b0a16 0x223c44286991511 0xb4c0538525188e 0x141c4bf8a6513fe)))) (q (q (q (w 0x17642eb866313fa 0x3c7428583d71312 0x250c0a583511386 0x27bc07589b115b2) (w 0x29e017835913d2 0x3c3a169c1a311cd 0x287487d83251a92 0x240c47b885f108a)) (q (w 0x52c260848521ae 0x211451d8c7c8fa3 0x283c7f4889b11ee 0x3e43e8497f8296) (w 0x30423e8c67b0a16 0x25fc3e88c131c62 0x110421f867b0296 0x27c23e8c50b1786))) (q (q (w 0x139467a497f8cb6 0x207c1ca82b91ca6 0x333489487b71106 0x217c50e890712fe) (w 0x162c86b890311ee 0x10fc33d84c1090a 0xf442858bc30882 0x2b644a187d107aa)) (q (w 0x270c07589b11e3a 0x26d6017835906a2 0x29a436784b90d91 0x1d3c3988395080e) (w 0x225c51288d918fa 0x303a25cc67b1126 0x13044da858b01f2 0xf441ea84b9141e))))) (q (q (q (q (w 0x19ec5e1843f0fa2 0xd444e18f1d0a16 0x26c456c89430296 0x12e6075802f06b2) (w 0x1cf43bf8b6b0a0d 0x198c4fe84b913fe 0x142c4f480a71402 0x250c0a583511386)) (q (w 0x27bc07589b115b2 0x195a053c02f06b2 0x424424387b1154a 0x3e478489ef1e3a) (w 0x3a3c2e88be90212 0x7ac4d8814b0a16 0x2b644a183511386 0x29c075802f06b2))) (q (q (w 0x20f46ea8b3e8973 0x12e46e48685087e 0x2b644a1814b0a16 0xd644f780eb1362) (w 0x217c72944b9805e 0x289c3a7887f1206 0x3c2453483950d0e 0x52c2858e8f0ba2)) (q (w 0x24043a444c183d6 0x149459f8b530dae 0x13022c5c685087e 0x1af425c83d107aa) (w 0x26c41a889c31e3a 0x27bc053858b01d6 0xbc56c83591286 0x45b460a44b98a16)))) (q (q (q (w 0x20343d884b913fa 0x3e4084858b2122 0x3c742858be91d1e 0x27bc07589b10296) (w 0xd444e180a703d6 0xbc56c83591286 0x21405280428973 0x82418a82ef13a2)) (q (w 0x2a944f8904d0c26 0x424424387b1008a 0x30fc292843d087e 0x3e408483af13fa) (w 0x172c2e885cd01e6 0x1cf41e18e8f17d2 0x280425c8a6513fe 0x29c185850703d6))) (q (q (w 0x270c78e850b13de 0x250c0a5897b06a2 0xbc1ac89b115b2 0x914068402f81d6) (w 0xacc20940a7848e 0x91e35b877881d7 0xbe54a865f005d 0x2f3c463890f1939)) (q (w 0x17643518545112e 0x16d403043af88b2 0x17842f588e680c3 0x13062fe86148973) (w 0x29aa309c1db17d1 0x18563aa84250d22 0x30aa32bc2031675 0x283c2a485d90096)))))) (q (q (q (q (q (w 0x142c3f688930306 0x1f461ec8db48d47 0xc2489e820311c6 0x215c484888f0f8a) (w 0x64a4dac52916be 0x29cc0468b971266 0x2ffc4a14a898c02 0x2a8e4af8a89152b)) (q (w 0x22445a989012325 0x142c017867b1546 0x44c8f74aa393fa 0x1524311805101fe) (w 0x238446c83230606 0x23fc42287c5143a 0x142c670890311ee 0x45a2552c2e10cf6))) (q (q (w 0x47242a48a0f096a 0x1b5c7494b5f8642 0x2d7a5b5c391154a 0x21143e28a1d11b2) (w 0x142c48188f711fe 0x2dac21f919305c2 0x19ec1c88aa50e62 0x2d7e0799020954b)) (q (w 0x338448187c50606 0x2dae01782e10722 0x4084609c0f31065 0x18045988aa50282) (w 0x2a540178391139e 0x27f45518aa5805e 0x2a8e4ff89ef0cc6 0x43aa60ac2b323d9)))) (q (q (q (w 0x142c3518a0f2252 0x30ae0ae915e8d47 0x2212551c6651545 0x2d062948b4122ae) (w 0x30fe0eb82ab0ef1 0x239a551c65f1545 0x2cbc8bf4c4789ea 0x372c1ea8964990f)) (q (w 0x289413583210602 0x226c44988450f8a 0x16724b2c2e10722 0x45fa2cec85f0f8a) (w 0x327644d88930f8a 0xc0c0fa8ccd1fc1 0x410c4638bcf1046 0x175c597913b104a))) (q (q (w 0x20f442088430bb2 0x1cbc1eb83211312 0x7d617083910a16 0x32fe2a49163141d) (w 0x33e641b8b531495 0x215c5fa4d059432 0x167459789031222 0xf5c0a7814d0606)) (q (w 0x2fd6397839105c2 0x41c2682c10b1a09 0x18c48c94d0987b2 0x2cbc5128c1f0602) (w 0x25f268ec2e10722 0x152450783230976 0x2a8c45e497d8a16 0x22545e68a0e917b))))) (q (q (q (q (w 0xb844be4aa38ba6 0x23f479987c0979b 0x142c3e38895009e 0x18b43a547c18722) (w 0x2cbc51288250602 0x225444f87c08c5b 0x3ab23e0c5d31546 0x199445e489f83da)) (q (w 0x2a8e7808d14917b 0x14826a0cd3121b9 0x2ce48494d478222 0x36561708d499122) (w 0x121c191868122a5 0x3f8441e88d51a62 0x3fc170845b190e 0x107c8c94d97805e))) (q (q (w 0x2f3441e8a25183e 0xe44419811301fe 0x36d650785cd0ba2 0x152450785cd1b2d) (w 0x20cc089850b12ca 0x2b226cbc02f0722 0x40fc6988b530e62 0x13646cb814f1fc2)) (q (w 0x44c07f850b09ba 0x2b2601783911066 0x365e54685d11b2d 0x1b3c481840b0b39) (w 0x181484886812326 0x1ec445388d50c1e 0xb846cb814f190e 0xe44419811301fe)))) (q (q (q (w 0x2562205cac9005e 0x2dd48c9459d972e 0x30326cbd0931593 0x3cc4af8dd1873a) (w 0x20453a8195172e 0x5e4017850b1266 0x3f144f4878b1402 0x375653089e91386)) (q (w 0x25446e8c0f31ba1 0x21bc0408b97032a 0x1e144e3815d02ae 0x21be285879d0b02) (w 0x29d41b18dd10b39 0x27b40ae8157113a 0x142c43789bd0f0e 0x37545308179005e))) (q (q (w 0x29d47e1459d917a 0x22f40bc8a610b3a 0x197c14489ee8b3b 0x133423f486f93fa) (w 0x42c3cf886e92a3 0x1e2c500872f1286 0x22f4017850b1386 0x142c144459d8b3a)) (q (w 0x1672437c72f0513 0x21bc1d9459d8cca 0x2b8a437c9fd1402 0xe74661459d8b3a) (w 0x1cbc0858288937b 0x81c0168c408513 0x2bfc1ee87b51012 0xa240548cf92132))))))) (q (q (q (q (q (q (w 0x52c68283890736 0x27ac4ff40a99362 0x347a144c8bd0b3a 0x16763a68a0d06fe) (w 0x42c512890f158a 0x2a0416b8893179e 0x1cbc2e987a1141e 0x27fc4e186010ebe)) (q (w 0xe746d0895e938f 0xd144ff897b06fe 0x1d3c33d83b293d7 0x149c5a9890113d6) (w 0x142c0af89430216 0x2b8e4fe89ff0c02 0x23dc470862312fd 0x28744be4b9798fa))) (q (q (w 0xb8448188f7108a 0x224c4be4c4181fe 0x1d3c17e8da3107a 0x3fc33d82e11882) (w 0x1d3c17e863492fb 0x25f457088f7116a 0x142c2c5867b01fe 0x8048868a6892fb)) (q (w 0x174441d88bb0c6a 0x149c5408c111116 0x1b5c398873312fa 0x142c33d858b172e) (w 0x25f601782e1139e 0x5044ff801b0766 0x26c44a1893313fa 0x271c500878915c6)))) (q (q (q (w 0xa2445e89c30282 0xa3c6d24b97805e 0x330e84c83231883 0x20cc447839b108a) (w 0xb845cb810b0a4e 0x27fc2858ae31362 0x5044e38a010f12 0x22f44e1802f0512)) (q (w 0x2e5e4f58c1295c7 0x1e244ff8601022a 0x250c38e834705e6 0xa244e38a01158a) (w 0x22f44e18ae3005e 0x2f0c220897c822b 0x25f61d983478a16 0x1e244fe81151362))) (q (q (w 0x270c01789c71402 0x45645e828913fe 0x2d4c52889010b39 0x40640798527110a) (w 0x174c16b872f0a16 0x27fc3008a010f42 0x33e64f588328b3b 0x2b144e18b972031)) (q (w 0x2e5e4ff86011286 0x1cc43d887bb1a81 0x2f0c2c58c7d0882 0x5340a783b30a16) (w 0x229c4808b971362 0x3cc2938aaf16a6 0x27fc4e7850b2032 0x16743c489fd022a))))) (q (q (q (q (w 0xa245718ac51286 0x45645e89c3005e 0xf3c1bf902f1361 0x283416b874d0296) (w 0x1e8439785d3138e 0x29444e186011402 0x149c5a98901110a 0x167628589ff0216)) (q (w 0x1bdc3a68e5b13e1 0x2ab44f5821b0462 0xfd44ff871d1552 0xe6c8288da4938f) (w 0x3f4c50c83230c06 0x271c4d882e12132 0x2b8c3008a810b96 0x223c3e287f3108a))) (q (q (w 0x222c46c8885120e 0x42c2938b531202 0x27f43af89ff0a16 0xa2408a859d0f12) (w 0x271e45e89c3005e 0x271c0a58cf91361 0x1e244ff810b0c02 0xbc14481150b3a)) (q (w 0x41424e3c8bd1386 0x2a041918da50c06 0xb840a590991fa6 0xd1441989b10736) (w 0x1d7c3c489fd138e 0x21143f988d90b3a 0x42c293888f1116 0x270c017850b022a)))) (q (q (q (w 0x199414489ff117a 0x405c35f8c0e822b 0x229c302850b0e5e 0x149c4428aaf14a2) (w 0x183a144c5d30a16 0x34622cec1e909c6 0x225c5e788c7121e 0x22440ef8bd8917b)) (q (w 0xd2c85c89e8938f 0xc84316883c93d7 0x1cbc1c8850b03ea 0x2fd20fac3d705c2) (w 0x2d7c33189fd16d6 0x27ac4d881f50282 0xbc4ff89cf0e5e 0x17bc8c041f593d2))) (q (q (w 0x28044f481150696 0x7d64e1894303ea 0x198c4fe8aa50765 0x26c46ca895f1512) (w 0xbc4ff89c303ea 0x7d64a189e90a16 0x39c2316c3fb1119 0x22361a5892b04a6)) (q (w 0x26c4331897d13f9 0x24ae4ff814102be 0x25f644a8a531ef1 0x1f061c887c11401) (w 0xc04698862f2009 0x23dc84887c50c0a 0x464c7f087b11206 0x19ec5e188a7029e)))))) (q (q (q (q (q (w 0x142c68e83470b16 0x44c07f82e1139e 0xd1e01783911066 0x20cc08989651b69) (w 0x44c4302458b8722 0x4244249910492cb 0x23444b285d10b9a 0x20f445388d510e2)) (q (w 0x32746438fe10f62 0xd1c205858b029e 0xb8441980ff0226 0x198c4fe888d1362) (w 0x7d449587c10ebe 0x273c08a850b1286 0x27fc4e1839112f6 0x2ffc01741f5805e))) (q (q (w 0x7d64e181f513fe 0xb846038bf712bd 0x2b144bd8b9f1362 0x102e16b8347880a) (w 0x1dc482a85eb0d75 0xf3433b82f122ba 0x280438e83ef239a 0x34d41bf8111181a)) (q (w 0xbe48f9901112be 0x72a2c5c9ff12f6 0x1dd41b987c18e32 0x17bc1658af71a8a) (w 0x34d48be8b1b07ea 0x1812495d18922fa 0x21ba4f5c5271562 0x27a4641892b01e6)))) (q (q (q (w 0x2b144ff897b05f2 0x2a32437c943080a 0x249427190190282 0xa241a380f305aa) (w 0x10145628a010ba6 0x78c55943479286 0xea4492895f09c6 0x2c6c80e8af705aa)) (q (w 0x27f4437834712f6 0xbc56289430816 0x7d420289ff022a 0xea627d8620868f) (w 0x47ca205c7b31361 0x26f44af80a9068a 0x42c4bd850b1402 0x1f0465e40a9805e))) (q (q (w 0x3e6c47387430b36 0x1dd430d861f094a 0x32f227dc3f50bde 0x239c3a18c270dde) (w 0x17bc829861d09ea 0x1ece55381d48b37 0x166c03086b709a6 0xfd42f7877512f6)) (q (w 0x26c41a2858a8b37 0xe7444787c51432 0x2a42cd895f1122 0x27fc08a802f0a16) (w 0x198c4fe834703ea 0x162e2f088e68153 0xb545cf840b084d 0x229c2ce892507ea))))) (q (q (q (q (w 0x28044478aaf0f8a 0x2a44f482890a4e 0xd1c085866313fa 0x454017850b03ea) (w 0x424a054c66513fe 0x29d430d4115965e 0xd1e2f78f7683eb 0x3102205c40116dd)) (q (w 0x142c59f459b8736 0x116483f46b78c46 0x204484d47c188b6 0x45608a883c90df) (w 0x24cc093832112be 0xf5c7e28c830282 0x270c85c89b105c2 0x24ae054802f0f2e))) (q (q (w 0x24ac3af84052239 0x2d2c699823e937b 0x25ec0af83ed2096 0x8fe05489bd1386) (w 0x138c49282d51b61 0x257c0ab860509ae 0x287455788a51122 0x142c0a08a0f1126)) (q (w 0x2a02544c02f0ba6 0x1cd44674a8d8ba6 0x20945ce88c52062 0x242448587c523ce) (w 0x174c2858af11222 0x2a340a6862305c2 0x2a9e27186cc954b 0x241c4928ab391a6)))) (q (q (q (w 0x108468a82af05aa 0x2a3455283cf063a 0xef432d89f10d32 0x3cc4e780a9005e) (w 0x3dfc13d8d6895c7 0xb54069901f1a66 0x18140f184d7124a 0x2abc48388a70c12)) (q (w 0x2b8c4af8891110a 0x2a4017850b2032 0x2a242e9808d12f6 0x27f411f89b113d2) (w 0x24ac4de89c30f2a 0xc0a11fc3b30152 0xf441c083271fc2 0x2094243881d10f2))) (q (q (w 0x1d1c2858b2f23ce 0x188c01782e10152 0xaec6c38924864f 0x439c364492b855e) (w 0xc8c2a483d10c96 0x224c46a83211c2a 0x17442e68327107a 0x26f601782e10a16)) (q (w 0x1ec42c780ff01b9 0x884128881b10f2 0x385419191c907a2 0x21143e288250642) (w 0x26f4507889b1126 0x6c66f847d1256 0x5044e787471266 0x26c46ca895f05c2)))))))) (q (q (q (q (q (q (q (w 0x142c01780a902be 0x163e32d89f10c46 0x1b3c292873b0c55 0x37b430183811046) (w 0x18ae5578413081a 0x13e48d885ab1b21 0xabc15d892b124a 0x2154315487992f6)) (q (w 0xc84420883b11b2 0x44b4534462b85c2 0x472431583d107aa 0x18ae1708b2f155e) (w 0xf543bc90e719a1 0x235419083cf07a2 0x27c438c862b107a 0x172c2e885cd137a))) (q (q (w 0x1cf44e787470a16 0xbc17080a91402 0x163e2c783b28c57 0x208c0d8836f0e75) (w 0x137426c880511c2 0x79483c888f110a 0x4441c788911d9e 0x2744311911512be)) (q (w 0x8c416f82f313e2 0x10045548aad1642 0xbc50089cf0a16 0x27a43be89fd0b1e) (w 0x1d1c5018a010efe 0x26a21b7c23f0152 0xc9e01782e1064e 0xb3e2e8850b059d)))) (q (q (q (w 0x24ae0f682bb0825 0x434c057846f00c9 0x2f1410d892b124a 0x10fc1be446f8326) (w 0x439c05b8f0304b6 0x11bc1e783d103ae 0xb3c42b883d1c2a 0x11432d89f10c46)) (q (w 0x18b4079811b13a2 0x17442e691152032 0x2344bd89cf0b96 0xb843be89fd0b1e) (w 0xdbc4d88d9512be 0x280c500877f13d2 0xbc0548747047e 0x11043e042cf8a16))) (q (q (w 0x142c8738f03087e 0x1024793437d8c46 0xf441be90790a4e 0x2f74502814d08de) (w 0x20f44498e15141e 0x196c4f8805b10ae 0x4454079811b13a2 0x163c04689cf2032)) (q (w 0x257c170877d13fa 0x27a41b789b11b2a 0x8fc5018a010efe 0x142c01780a90e8e) (w 0x8fe4a183b3059e 0x4142167c0b501a1 0x426c832890d11b2 0x1ebc40883d70332))))) (q (q (q (q (w 0x18ac203832086df 0xdf601782e10a86 0x13d41bf8c790019 0x21e430c905909d2) (w 0x257c0a089330b6e 0x234079811116be 0x163e21f918688df 0xc842a18d8112fd)) (q (w 0x142c61e883d1186 0x11bc1d983d705c2 0x27a401780a90b96 0x1ebc578886e88df) (w 0x2214101884514a2 0xf5c2948b3b111e 0x121c812890890df 0x26a631183af15e2))) (q (q (w 0x10fc22087bb12fe 0xb844e7850b10de 0x26240a6814f005e 0x5045af83b307ae) (w 0x27f41eb846f1312 0x29d43bf87931402 0x2cc456280a913d2 0x25fa237c943047e)) (q (w 0x26f64e7886f864e 0x29a40d180b51c1d 0xf3c1e881d303ae 0x257c4de8a89939e) (w 0x172c285802f1b2a 0xacc15c85cd0ba2 0x2cc431582bb124a 0x27f411f8ac51286)))) (q (q (q (w 0x11bc2e98a010efa 0x21e449949bd8152 0x36544af808d137a 0x2cc4315850b005e) (w 0x28043be89fd1286 0x174c11f8ac50152 0x2a24437487988de 0xacc49288790312)) (q (w 0x273c31582bb0572 0x250c5988d9512be 0x142c017823f158a 0x27f42e685d10b96) (w 0x11bc2e98a010efa 0x124c363462b8152 0x22dc311883d11aa 0x121c33e843f167e))) (q (q (w 0x195a249c8d11a62 0x3f843dd86578882 0x53c0a6849310df 0x273c017850b0c56) (w 0x250c11f8b31158a 0x1df44fe85cd0ba2 0x2a423785d31402 0x192c796462b8766)) (q (w 0x14943b4909b110a 0xf5c0cc850b2102 0xc2c0a787af1022 0x21e601780ff0226) (w 0x142c41e8aaf0a49 0x2d6c4828e22916f 0x21e61eb88b710f2 0x451c84d8bd11779)))))) (q (q (q (q (q (w 0x142c2439081075e 0x23bc50748b7805e 0x7b4550892a91df 0x47048e182d2920b) (w 0xb4e702808d12f6 0x2594311821f0e71 0x2874453831f2392 0x221455788450f8a)) (q (w 0x241239cc2e1111e 0x407c2c2490589c6 0x17f427680b50c5a 0x504482892505a6) (w 0xb4e046897b11de 0x206c3d8822112fd 0x21143e283232392 0xb844e78a0f1136))) (q (q (w 0xf44017811301fe 0x3fec367458587aa 0x22ec46c8bdd1e0e 0xae44178835143a) (w 0x206c8e482010cfe 0x53c7f087b110e2 0xb4c1e883d50b0a 0x2a443386bd0f4e)) (q (w 0x1804170835d139e 0x2cc42378d9512be 0x142c11f8ac51286 0x44c07f80f30c56) (w 0x192c84d4585805e 0x28745288c570ed2 0x16162c283b28c97 0x1ebc0cc88110c95)))) (q (q (q (w 0x223c4428203108a 0xf5c28585291676 0x192e185814d029e 0x40324b2c7390a4d) (w 0x224c18f8bdd0436 0x2744057805b107a 0x504492811b024e 0x2a4477890505a6)) (q (w 0x142c6ca895f011a 0x2b14598802f05c2 0x1e9c4fe85850c56 0x250c11f835d0cc6) (w 0x419a169c46f0c02 0x3e6459d838d0406 0x7b420a49bd85c2 0x2cbc1378857012e))) (q (q (w 0x80433f82b9106a 0x1f4c40d838d227a 0x10fc22087ab0f62 0x3654540814d137a) (w 0x2a0204bc50b005e 0xf441ea8097029e 0x2cc456289cf05a6 0x198c4fe85850c56)) (q (w 0xecc2378943047e 0x1e5c2e989e8847f 0x9be3a389c31406 0x1f2c3fa89c50f5d) (w 0xe043e2903100da 0xb4e2948f99111e 0xb4c21f84410f59 0x6040c181dd03ce))))) (q (q (q (q (w 0xb4e0858c3d0fda 0x1b7c36d8b411369 0xb96172858f08df 0x121c40d867d1829) (w 0x1f1481887bb0f62 0x3e64447838d0702 0x5142c2c58f0a52 0xb9461e82d311aa)) (q (w 0xb4e017810b0a16 0x1fb444991950305 0x142c1698c3d0292 0x8fc137810b139e) (w 0x17643c989fd005e 0x27a43bf8a010bae 0x202c3e5458f8152 0x163e2c783b28c57))) (q (q (w 0x2fa23d6c7b7220d 0x25323e5c1eb0216 0x1f1445390311b32 0x27c23fac88f155e) (w 0xb7c5368fc90462 0x292c44287f5120e 0x1c7420087790d2e 0x52c0a285431362)) (q (w 0x273c28587cb0282 0x7ac01785cb0216 0x27f439e826f047e 0x163c2e98a010efa) (w 0x5245f447cb8152 0x42c28587cb0feb 0x9bc11f81eb005e 0x9be1d980a90b1e)))) (q (q (q (w 0xbc2c7c10b1501 0x30f446a85848f97 0x101c36642e585ca 0x23641818ee120e6) (w 0x222c3e28a1d14a2 0x1a7c5f2888f110a 0x1f2c0a2814905ca 0x1616285802f0216)) (q (w 0x12fc11382b3052d 0x15145d3881f220e 0x1f145ce8811227a 0x244448587af0f6e) (w 0xb8c23787630882 0x120434f85850db6 0xbc085850b05ca 0x1f2c0a481450296))) (q (q (w 0x40c43d68766844f 0x22143e28a51227a 0x5140858be5111e 0x2d9214bc7350292) (w 0xacc3508aeb2186 0x272a25fc81f220e 0x12fc89e82010cfe 0x110487987b71106)) (q (w 0xa5c36f82e308de 0x52411384850906 0x42c28587cb028a 0x27f41d98227805e) (w 0x1e5c3c98a011386 0x273c05489e90efe 0x292a14bc26f047e 0x7ac085846f97b2))))))) (q (q (q (q (q (q (w 0xa5c137802f097f 0x163c11f4585847e 0x3132366c02f04de 0xb2c57b9183132e) (w 0xd141f684211696 0x1b340a0814b1362 0x2a42c289c3077a 0xa5c4e3895f12f6)) (q (w 0x142c017826f047e 0x7d62db81f4847f 0xbc088826f92be 0x27a42e5823f0152) (w 0x27a48f58942852f 0x257c81590928b0b 0x26c417081f50d9b 0xbc28582970b0a))) (q (q (w 0x27a42e5823f0152 0x168c2d988e683eb 0x270c56291dc852f 0x7d44a1897b0b0b) (w 0x2fba0fac0a913d2 0x25fc3b1c22108b6 0xf441ea90668f27 0xc848e48bcd199a)) (q (w 0x21143e28a1d120e 0x273c292888f110a 0x2a46e289b105c2 0x44c07f850b047e) (w 0x1e4c3d847ad805e 0x44c3d6843f2122 0x26c417089cf01fe 0x2a42e98a011b8a)))) (q (q (q (w 0x142c01785cb047e 0x15241be88668f27 0x223c4428845143a 0xb8428585291f32) (w 0x2a42e58dc51362 0xbc11f85d31402 0x66c06e887486fb 0x1d8c1e887b10e76)) (q (w 0x1d1c2858623064e 0x25fc01782e10152 0x4244411881d0ff2 0x1e4c1be843f0882) (w 0x17444e7850b1b2a 0x28046e289b10b9a 0x172c11f80a90ba6 0x2b148c540dd805e))) (q (q (w 0x117a0cdc97b1386 0x3cd44f88a6d1c2a 0x241c2498a0113fa 0x14944478885108a) (w 0x273c4688487087e 0x53c0a6886f05c2 0x26c40cd80dd0a86 0x1734500873d1b8a)) (q (w 0x172c0fa85d30ba2 0x273c054802f0a16 0x2cc485c40dd847e 0x226c4228fa11362) (w 0x66e0178a01141e 0x3740cd90630151 0x336a0fac9e91286 0x9ba193c9e914ea))))) (q (q (q (q (w 0x226c3e290930bde 0x7d44d882e1141e 0x8fc054802f0336 0x16144f480dd1286) (w 0x27a44a1897b0152 0x66c0a08b5e8337 0x239a0fac94313d2 0xc9c8ac8e690bc6)) (q (w 0x2f72137c9e914ea 0x287452887bb228e 0x3e64417843f0882 0x9bc4af838f2126) (w 0xb841eb814f029a 0x142c50091eb1362 0x8fc4e780a9005e 0x66c4f480dd1286))) (q (q (w 0x418c4f4419b83ea 0xdf6054819b04df 0xb8436685ef22d5 0x142c0cd837d1362) (w 0x250c11f80a9005e 0x27a42c281f513d2 0x66e4a1897b0152 0x198c4f888bd13f9)) (q (w 0x3f1c09388ed0cb6 0x21147d089b11662 0x283c6a3889b12be 0x3f1a0fac02f1402) (w 0x3aa21bec0f30696 0xdf4540445f8576 0xec42df824086fb 0x1ab460486b50982)))) (q (q (q (w 0x1d8c4f8871913ee 0x3cc07f81130f6e 0x1cf44bd89cf0a16 0x472440f8a8105c2) (w 0xf3c1e883d50f8a 0x283c477895f1136 0xdf44d882e11b2a 0x2a4017850b03ea)) (q (w 0x40720fac629047e 0x2abc448895f077a 0x25ec2858a0f1126 0xbc0fa89c3158a) (w 0x3744a1823f0152 0x37745e441f58336 0x35545ad81ed121e 0xf5c43c843f116e))) (q (q (w 0x1edc40a8fe11106 0xdf601780ff0226 0x2bc44d491e71211 0x16fc8e144938a16) (w 0xdf4249897e8b0b 0xb841eb814f1fc2 0x273c07990191662 0xdf60178a010282)) (q (w 0xf3c5788c3d1211 0x196c4f8850b1642 0x445480c811b13a2 0xbc5008d4712be) (w 0x2a92356c66313fa 0x1ab44d886cd87ae 0x196c4f8866313fa 0x1ab60178a01139e)))))) (q (q (q (q (q (w 0x21ac2938739116d 0x1ec43d787bb102a 0x53421f84410f6e 0x2cc432583d7029e) (w 0x28044e7802f0a16 0x5041be86ad06fa 0x18144638e4e86fb 0x2b8450288a5112e)) (q (w 0xc7439c46ad890e 0x19f44228ae11072 0x2cfc44788850cfe 0x1ec4170850b0a4a) (w 0x53c7f0862310e2 0x83a39dc0ff0226 0x239c79580b509da 0x83e4bd85850982))) (q (q (w 0x19fc2c2c3d122c9 0x83c492889f120a 0x1cec21f86ad0b0e 0x8fc054850b0c46) (w 0x4444af80f30282 0x1af408980ff0f6e 0x273c0a78fe110ce 0x100c62a420f805e)) (q (w 0x2e82356c7190d6a 0x16ac26088e70d66 0x1ab41d882410b7e 0x1af410789f10e32) (w 0x25ec054808d10ce 0x257c1be8629047e 0x50480c8b310222 0x2232107c02f01e6)))) (q (q (q (w 0x8fc4bd89b10cc6 0x25c1e887388483 0x149c3028e151a62 0xb8402d883d114e) (w 0x1ebc43587bb0f62 0x25fc285802f0cae 0x9040a7814d10ce 0x83c1be8141139e)) (q (w 0x270c5628d2a80b7 0x3740cd81f500b6 0x250c11f897b0152 0x16dc6a4895e80b7) (w 0x16e02d83b2812f 0x1fd206ec69115b5 0x140c49282d303ce 0x175c280861d13fa))) (q (q (w 0x273c28585cb0bb2 0xbc02d810b047e 0x66e4f480a90b6e 0x7d6331822713f9) (w 0x2a48318a010336 0x66e4f4805b139e 0x1d7488383a71041 0x1fc4597885d227a)) (q (w 0x7741c7810b0fda 0x61c03590f2841f 0x121c411820f0302 0xe3c085850b012a) (w 0x2562eb85d903ba 0x2d44028ef303a1 0x149c4738141111e 0x440c2d185b30a0e))))) (q (q (q (q (w 0x142c2e58095124a 0xe3c0858179139e 0x28040fa895f03ba 0x8fc4e780a920c6) (w 0x16c0cd802f13d2 0x66e2e984be812b 0x16c4d88095005e 0x37142e584be83eb)) (q (w 0x2a40fa8a01041f 0x254017805b047e 0x89204ac3b31362 0x79c5f441f590c2) (w 0x142c2e59103124a 0x2862112c9e90296 0x23bc204889b0f8a 0xb84085907d141e))) (q (q (w 0x25c11242278296 0xb84085850b13d2 0x7ac5f44097844e 0x142c04a814b012e) (w 0x16c085823f0152 0xd148ec4095805e 0x2544e1897b0152 0x1d5c374859e812f)) (q (w 0x89639f83bd0346 0x239c112861312bd 0x187449284f509d2 0x52c085850b2206) (w 0x2f6a112c9e90b96 0x426450c82d5079e 0x76c42287c5124a 0x2fa4293895f111e)))) (q (q (q (w 0x42c28582250b6e 0x44e20edc14b13d2 0x89e1b3822584ce 0x26c40a581db1501) (w 0x8fc05489e9012e 0x270c017805b0216 0xd145174097812a 0xb043d941db92f6)) (q (w 0xef46dc84270556 0xfd46c487190eea 0x99e0ef8be88483 0x172c2e982411401) (w 0x9b4213424192f6 0x41f447781e9079e 0x99c4af83bd0482 0x76c4d882e10296))) (q (q (w 0x42c04a89c3012e 0xbc285823f00b6 0x25e332805b8152 0x2fe2054c6db1469) (w 0x76e27182bb2402 0x187a11fcc3d1079 0x259424342418b02 0x1eec3d8843f10d6)) (q (w 0x142c32b864b0f5e 0x5340a783d70ba6 0x1fac0c042678616 0x9b60a4845b14c6) (w 0xf4c1ec82b920e1 0xdf61d8875685a7 0xe9e076819f1d05 0xf4e3638c210c19))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc1e7823f2131 0x1cf4388858f0b96 0x1a8a11fc10b0a16 0x110441d8a1d0ec2) (w 0x3e644178b2f087e 0xb84085850b1432 0xa740e744098bae 0x1dc31280e11a66)) (q (w 0x338c0c784250852 0x2a940a083cf0326 0x3ae2070c967151a 0x6540c78ec30106) (w 0x26644c880e101e6 0x24b42c186610cba 0x10fc35b40e19e3a 0x430422c8a6921ce))) (q (q (w 0x360457e87350e6e 0x241c47088bb0606 0x223c442888b0f8a 0x188c4a581110a4e) (w 0x26644b089910b6e 0x142c4c786610cba 0x1cac37682e11e3a 0x38637f80e114ea)) (q (w 0x38225fc14f0ec5 0x2b4429340e18cca 0x141e32c89928a03 0x2614562866501c2) (w 0x50468c40e18cca 0x28744838a510a8e 0x18a62c1902c8c3b 0x24b433289830e2e)))) (q (q (q (w 0x19944c2866501c2 0x192e7158a1081c3 0x164c3b786d11ee9 0x35cc53d85c30922) (w 0x170e39e86ff15b6 0x29dc3328eaf0c51 0x133c60440e181c2 0x2612348c73d0ee2)) (q (w 0x2602070c66501c2 0x379c4c046a3876e 0x1a8c31483610cba 0x3860708665125a) (w 0x96c3a082ed0c81 0x2612314ce2d115e 0x1994543866501c2 0x19060a5858e81c3))) (q (q (w 0x19944c146a38ba6 0x4522351c0e10d46 0x174c4e3894b077a 0x199435183490a16) (w 0x2622351c79101c2 0xd541db814b19fe 0x174c3c889811306 0xedc71682588d5b)) (q (w 0x26041a487910dfe 0x199435186ad0cba 0x168c35446a381c2 0x39a47c4861b0d5b) (w 0x172c311840906fe 0x15f432e86411322 0x263c4c1814b0f22 0x190632c8f1d1326))))) (q (q (q (q (w 0x19041a48c8d0e55 0x18a2320c7910dfe 0xedc8a0842507e2 0x259c4c7835504b2) (w 0x19043c886ff1302 0x96607086650d46 0xd541db86151bcd 0x1d5a1f8c98112ce)) (q (w 0x15f466d8e690d5a 0x163c311840906fe 0x1aa2204c6ff0296 0x16cc2d187251cd2) (w 0x34141bf87570c2a 0x260c4c984091322 0x199437f8967131e 0x1c4c376879101c2))) (q (q (w 0x1a8c12c87171e3a 0xd541db8de68813 0x10241f8458f8f22 0x199437f82590dda) (w 0x52c11f42598f22 0x260c1a483f2847f 0x19944cf8967047e 0x38612c879101c2)) (q (w 0x9dc32c8ef90b85 0x35cc56d865d0ce2 0x267c1aa83b70cc2 0x1bfc29180e11302) (w 0x180412c87910cca 0x38612c86651d5e 0x263c39e87111979 0x964070899f0f22)))) (q (q (q (w 0x3746a240e18cca 0x37660484031756 0x38633280e11309 0x38412cc6651329) (w 0x260c11f899e81c3 0x9de2c1892c847f 0x42a205bc0b704b5 0x16c4cd43f18106)) (q (w 0x16e07089f501c2 0x1aea070c4cb08fd 0x294488943f3853e 0x47c450c4409920e) (w 0x185640485c395fe 0x30da314c3fb04b5 0x336c356464195ce 0x266a356ce690d47))) (q (q (w 0xfec8c846b78cc2 0x1c5c1a7872a8da3 0xe9c14181be8e27 0x1cf4388896d08aa) (w 0x1aec62a47258dfe 0x1cee66a8f068e73 0x267c02d820f047d 0xdac6ab9066841f)) (q (w 0x23841e78e150606 0x80434888450f8a 0x1404354888f110a 0x26542d585bf0a4e) (w 0x12fc32b8623130e 0x8fe285805b05c2 0x7041558189039d 0x123420183a718aa)))))) (q (q (q (q (q (w 0x1d4c47d83b10962 0x1cac4c1823f0eae 0x83c49682770e26 0x148c4cf873d0e22) (w 0x7f44b386ff0a7e 0x6264c886591326 0x9dc38986cd1305 0x264c0c4819b125a)) (q (w 0x261c4ca86ff0cb2 0x6264cc805b1322 0x267c4c185cb1b89 0x7942908d951932) (w 0x16c28581891296 0x12542f186a88313 0x15f42db915919b6 0x15f439e8346841f))) (q (q (w 0x416c172423f8cb2 0x22140a284b314a2 0x168c2938be90d52 0x261c4ca850b0b66) (w 0x1bca1a3c05b131e 0xdae4b0873f092a 0x15f40ee826d068e 0x8fc4cf869900b6)) (q (w 0x26644c8820f1296 0x1bfc4c786591326 0x20ec6ab82e484db 0x3d4c1d7882f0e6a) (w 0xb841eb84bf2126 0x9b44968e851306 0x252c1c7823f133e 0x19644c98623041e)))) (q (q (q (w 0x16c2858189131e 0x26444cc8987132a 0xec420186908313 0x16ac2df87250d52) (w 0x702107c71112ce 0x23ec258848d074e 0x1cf4388820f0ea6 0xf5c249420f8dfe)) (q (w 0x148c107899f18da 0x261c4ca805b0a7e 0x26444c182e11296 0x16dc1b5420f9332) (w 0x12fc7f0820f131e 0x260c4c981fd05c2 0x9dc4a587130cb2 0x3cc0858111125a))) (q (q (w 0x1adc28589870312 0xa7416d41898dfe 0x42da107c0d30196 0xd3c69d423f869e) (w 0x16c0cd898e84db 0xd3c73d419b933e 0x252c0cd892d04ee 0x267c02d898f1a8e)) (q (w 0x2a94422836e8337 0x136434f90731222 0xc2c133814f029a 0x66c4c1865707ae) (w 0x261c4ca805b0a16 0x263c63689911332 0x24620cdc99f0a7e 0x264c34c81db1cea))))) (q (q (q (q (w 0x2462133c659069e 0xc2c4828141170a 0x9dc133898307ae 0x66c079810b125a) (w 0x26644c7899f18da 0x14fc0c4878f0ef6 0x1d4a0c4c05b0d6e 0x1aa20cdc68f0b7e)) (q (w 0x19740c442678bea 0xa765d18af08313 0x260216dc1eb20f9 0x129c47d41898312) (w 0xd1e348873885cb 0x1d4a1b5c371078d 0xb8484942e585ca 0x96c1788b6e86df))) (q (q (w 0xacc8cc43a7a37a 0x124e34d90da875f 0x2f8a280c58b0c35 0x6244cd458b8c82) (w 0xf5c55e83028c83 0x1bfc6b9465785c2 0x1c962b28fea8d9b 0x41d239cc2eb212d)) (q (w 0x1c34322475d8e2a 0x1c363c58cbc8c8b 0x30d20cdc7050335 0x17ec4e647058862) (w 0x1d8e21688628ec3 0x42d23c9c7011ddd 0x10bc82e47ad8e46 0xb161a882c48f67)))) (q (q (q (w 0x25b23e5c3512089 0x468c5e347f58dfe 0xdd600783749017 0x40ea408c33d1a05) (w 0x19a458c48398cc6 0x1f0621787c08cd3 0x124a27dc78b09f5 0x144483c44938cd6)) (q (w 0x218e18c89aa8cd7 0x2c4a433c3db14b5 0x14da437c7090786 0xc4437d853b08f2) (w 0xf0c09b87090b7a 0xa04330867090e3 0x14cc255863f0eae 0x16bc3a985730dde))) (q (q (w 0x1e3c37f8caf0dda 0x86632282188503 0x2f4a31fc3b70f95 0x12441ba4645873a) (w 0xa9e08d82a686eb 0x2b2a3e5c75f10c5 0x100476e48638afa 0x1c5c1a1877b1a1e)) (q (w 0x6244cf887585d6 0x4a457948798cb2 0x110446748838786 0x2644292912d1aae) (w 0x20ec50e8907079e 0x1fac60480dd155e 0x3c6c2e585cd0fda 0x265402d850b05b6))))))) (q (q (q (q (q (q (w 0x252a16dc14b12ce 0xb6c4c78f4b0456 0x264c4c1892d0296 0x3c7402d86ff0a16) (w 0x267c3bd873d0e22 0x8ae0c4865910f2 0x5e41ad82771e89 0x8ae0c4899f0456)) (q (w 0x3b6216dc5cb01b9 0x14844c9894b046e 0x300c10989911a5e 0x2eac10d83cf237a) (w 0x3444405833714aa 0x174c0f58efb0282 0x1c5c1758863131e 0x26644b386ff0686))) (q (q (w 0x20ec54242378cc2 0x1a640ee8a330fd6 0x15f48ac89931296 0x263c2e5878f0cb2) (w 0xf5c0a5830b1312 0x19844cc82371306 0x14844c7423780b6 0x218e4c1913f1d0a)) (q (w 0x14844c786ad12c1 0x1cac37688831296 0x19841ad86ff0cba 0x50463d89188a43) (w 0x263c2e9830b120a 0x19844cc85210f1e 0x9dc1ad886307ae 0xbe402d8237125a)))) (q (q (q (w 0x2dba115c22b0312 0x1994115423785d6 0x148673486f28457 0x1ab637686f70675) (w 0x266a164c5e30591 0x25602d89f5012a 0x1a643d9422b8456 0x341c8f446f38d3e)) (q (w 0xecc4cd4863a37a 0x197e32f899a8767 0x60243cce190ca1 0x10cc23f488383ba) (w 0x12542804433832a 0x22362f58e668a03 0x1dfc1938501052e 0x162c207432793d2))) (q (q (w 0x162e082894a8a03 0x3a3a457c0f31692 0x142c45789470ba6 0x7940f58928915f) (w 0x50449788af116f 0x22f6185899e915f 0x52c15286df17dd 0x260c0a588bc854b)) (q (w 0x202a36fc92d00b6 0x1c5c1a18b49115e 0x1b7c02d86ff01e6 0x1b7e1158189131e) (w 0x3cc0c4815f1015 0x1b7c38b834f0456 0x5040c748af8dfe 0x3cc4cf89830616))))) (q (q (q (q (w 0x263c02d835b0b06 0x22bc36f822b0312 0x125c6a246df9336 0x1c445d086af0d62) (w 0x17f424b46b18ef6 0x1c447a486b11146 0x2cd43bd8b251bfa 0x21d632c88748d63)) (q (w 0x1dec388870901b9 0x2f3c89688ce81bb 0x210c4c98aaf118e 0xc8432c883d1082) (w 0x3a3c18a85cd05be 0x264435887f504fa 0x260c4ca89870a16 0x1a441e7870915b6))) (q (q (w 0xf0c3668b250d52 0x3a3a16fc77b0e22 0x52c4a582df05b6 0x4240f5810501f2) (w 0x142c43a892d1306 0x1c2402d822b01e6 0x1b7c3bd87110c82 0x160c7a2405b92ce)) (q (w 0x1b7c320805b06b6 0x138c63a892a80b7 0x100c12342db83da 0x1ec0c642478bfa) (w 0x263c02d899a85bf 0xf0c3bb8dde80b7 0x652320c78f0b6e 0x160456586f111ca)))) (q (q (q (w 0x24b2358c6ff06b6 0x1904358858b8b16 0x62402d822b01e6 0x6265d1832480b7) (w 0x2baa02dc65d00b5 0x16c4cd422b8d42 0x28743f78ae880b7 0x190642a88591076)) (q (w 0xf5c3528e271c29 0x16e332805a8d43 0x1ac615c82b31041 0x186a02dc05b0129) (w 0x3e5a04ac5a30bc6 0xf5c4c146df89d2 0xdce1b981d48eef 0x262a43ac1411f41))) (q (q (w 0x28e40c048af80b6 0x441c115881e917b 0x144c0a288bc8457 0xe041c6822a917b) (w 0xc2410188e28457 0xebc11548cfa27a 0x234632c899a8457 0x1aa2470c73f11f5)) (q (w 0x2ca2476c5a70b72 0x3a8a477c1230a32 0xfbc34849058692 0xce619c81809253) (w 0x14d2497c7d7103d 0xb1c593403d807a 0x23d45244947884e 0xcda47ac7070e7a)))))) (q (q (q (q (q (w 0x431a0fcc1fb03f2 0xebc20941fb897a 0x12f688383af881e 0x258604d8135038d) (w 0x68c0e490610195 0x25b605a81d692cb 0x16cc4ec497f8bda 0x131406849818b46)) (q (w 0x37fa4c4c0b503ae 0x26a6159899784a2 0x26ae2d385b911cd 0x441a14dc29b04b5) (w 0x26c4b249b58572 0x233e8cc88ce92cb 0x26f61c18393103d 0x26d620789b50829))) (q (q (w 0x27161c38399103d 0x466231bc0230c6d 0x12f625e89b50496 0x319a4e3c3f50d21) (w 0x48c4e849cb8246 0xc2412f8414939b 0x24443b349d9871a 0x196c46849f7908a)) (q (w 0xe3415c86569423 0x250666d8940945f 0xdf638385bd06f9 0x3e4a51ac571122d) (w 0x28d62d78a350ae2 0x125c00980170869 0x1512227c453089e 0x14ea217c42f0862)))) (q (q (q (w 0x145c612443199ce 0x2db2229c5bd0e7e 0xf5c7d08f211746 0x1a5c63145458ba6) (w 0xec01a80ca9473 0x1eac3f08116806b 0x144c85541179e3a 0x54428985468fc3)) (q (w 0xaec48c4151822e 0x268618c89a094b7 0x24a253bc0af0195 0x43481849298e3a) (w 0x169c28b853294f7 0x30a47884a858e0e 0x10f46ec4a878302 0x77c08188309513))) (q (q (w 0xcca550c2e10296 0x75a552c6ef0df6 0x2cc4c481cf0bfe 0xd44104830e8bff) (w 0x2b2e2bd902c957b 0x4c21c813b0a75 0x113c24b8017001a 0x3fb229dc7070d1e)) (q (w 0x21e2347c73d0806 0x1b845f783230dba 0x328c2c742a5854a 0x163e1db83550e56) (w 0x3ca243cc6f50a65 0x15c424a4ad18bfa 0x52c1524adb8b5e 0x2b8606f813a854b))))) (q (q (q (q (w 0xedc55e86711dfd 0x1c1c2d788fb0dee 0x2af62bd87128ce3 0x2b8e38b83490e55) (w 0x3a1a574c6f51f75 0x3eea57bc5730b5e 0x1c1c227853b1f3a 0x125c21c453b8b5e)) (q (w 0x1bd40cd80131633 0x14ec7dd88ef166e 0x18a20cdc5af089e 0x99a227cf4115a2) (w 0x146475542678bfa 0x15e484a8537031a 0x6ee05a81ba8a77 0x14d40ae81570869))) (q (q (w 0x14ee84a85790a76 0x28ca314c12b0b7a 0x1f8408b48ef83be 0x32ac36c861c95a3) (w 0x1c1c43c87568c3b 0x4c41a0896890f3 0x103c15c858492d3 0x362c3124b21882a)) (q (w 0x1f848934b259b0e 0x1164536442f885e 0xbb47784b278d36 0x13e427686a89663) (w 0x2cde34c905a966b 0x3aa314c7070c51 0x3ae59089bd07aa 0x57c7ac4b3b9046)))) (q (q (q (w 0x3cf24a7c94f122a 0x53488b4b3f8af2 0x2d2602487b09683 0x2c825a5c9bd1641) (w 0x2cea5adc8232332 0x3dc3dd4b5f9b32 0x13b41674b6b820e 0x2db64368814859f)) (q (w 0x150636e85410c99 0x18da30eca510c39 0x18ea31bcc650406 0x10e231dc0210046) (w 0x35fc4de4b6f801a 0x1dfc3478fe4972f 0x2e7e28b8c268d1f 0x19c41db844710f1))) (q (q (w 0x19c62b887970b5e 0x206c3db8b411c95 0x152a5d1c3d10b0a 0x40e25d3c14908b6) (w 0x35fc5a54bbd8a26 0x298a5a5c1dd1106 0x116c5314bc38f82 0xf946264a638292)) (q (w 0x1d6c663831487cb 0xcfc39090bc978f 0x35408b47218462 0xe3c0f28be081ab) (w 0xafc3da8826822f 0x42c47908e909793 0x24525e6c5d30296 0x3f6248ac1e503da)))))))) (q (q (q (q (q (q (w 0x1ddc4cf4bd1879e 0x3d0c2558bc68eef 0x35c429a86f50df6 0x21c41e18729178f) (w 0x1ca638385bd026e 0x3a325e9c34f031d 0x1d9a5ecc1951d86 0x2b0a3b3c73707b6)) (q (w 0xd245b04ac382ce 0x2fbe041911a97b7 0x154212cc25913e9 0x154a2aec5150aba) (w 0x1ba42a84bf582e6 0x2c463818b1097f3 0x30261e781730669 0x60260acb9b0a4d))) (q (q (w 0x87c5514c218216 0x1b9c8d54aa387ba 0x1bb43788c32984b 0x30a62f78ee8984f) (w 0x357a150c2a119c9 0x168c30d4c358efe 0x1b2e4b186ca986f 0x26c417081151f41)) (q (w 0x24be4978098822b 0x43321ddc3bb0eb1 0x17848ae49638dca 0x31362308550987b) (w 0x263262aca151bb1 0x15946264c6780b6 0x17947334c4d8bca 0x336c3548c758aca)))) (q (q (q (w 0x319e633898a98f3 0x1c7c2a886f90ca9 0x321e38d903298f7 0x299a646c6ff1ead) (w 0x177c61b4a678dca 0x2fe63728bf8993b 0x1aa404682c10491 0x15a464e8cdb0542)) (q (w 0x31e2150c79718ea 0x31e63cb8569193a 0xb2c09f88391e75 0x10ac63c8c830c7e) (w 0x10d47dd8df71a66 0x4c00b84970872 0x15a464e8cdb001a 0x4fa41cc79718ea))) (q (q (w 0x320c31f82c113aa 0x2cb4212413f8f2e 0x4fc10b866f076e 0x20e412982570542) (w 0x125c21c84351f76 0x32740068013002e 0x15a43cb8cdb18ea 0x4fc1ae86a8827f)) (q (w 0x31d42b48c9d19b6 0x1bb46a1413f8f2e 0x299c58e8752842f 0x1a7c3b442a1842e) (w 0x8c29644978baa 0x22c43f98109030e 0x2e7a31fc8a7155e 0x2a84562466f8b52))))) (q (q (q (q (w 0x5d40b684348ea7 0x61400f818082eb 0x88422d82a4803f 0xe541c2905e854b) (w 0x356400f87ba9073 0x215442c883b0fde 0x614061860c93ab 0x52c7f487eb114a)) (q (w 0x7c5a4818494cf 0x21143f98d59064a 0x17442438ce91162 0xac440d882114ce) (w 0x103c2098395070a 0x41fa533c14b1e12 0x7c0c28ce90092 0x2ae46ac83250ba2))) (q (q (w 0x217441d8fe90fde 0x3c24533885510b2 0x372c40d4a678296 0x16147194b1d9e16) (w 0x61c0238db69693 0x1e9a5cfce590302 0x1d663ac875b0e7a 0x22404181571141)) (q (w 0x31e60ca818f1d86 0x3f2a560c3ed1581 0x3d721d5c7410756 0x542651c6eb0df6) (w 0x6941e5415195a2 0x11c011870495a3 0x6040c3852d0a4e 0xac4159887e995f)))) (q (q (q (w 0x1bc437d85508563 0x331e26e8d36997b 0xdfc1cb89a50621 0x19944bd49a585f2) (w 0x5400580110c4a 0x1c443bd83468023 0x321e2f38c86999b 0x3e42668c6310e9d)) (q (w 0x44c0a94cd58b6a 0x448a0a9c2e101fe 0x19943124cdb81fe 0x22662d6889899cb) (w 0x19a21edc3db1bdd 0x11143264ce787ba 0x326c81844458c9e 0x326e1018b2f142a))) (q (q (w 0x1a6439783eb0d91 0x168430d43eb8cf6 0xaec0f3841499f3 0x340e2818c9099ff) (w 0x2d662b4816116b1 0x2742682c2e11ec1 0x4243db4d0799ca 0x158473c4d0f81f2)) (q (w 0x347643284449a33 0x1b6463e4d1f90ee 0x34d62fd8c389a57 0x6fa4dbc9b70849) (w 0x8048cb4d37813e 0x8ea6a0cc810736 0x15cc73b4d1b9a36 0x95c1bb8edc9a87)))))) (q (q (q (w 0x351e2f6837486ef 0x3d9a6a4c5e51ecd 0x1b642a44d698bbe 0x441c8a5881e9ae7) (w 0xde402f8cec9b17 0x3b3202fc2eb067a 0x4a40c5433d8262 0x365607b87ae9b23)) (q (w 0x368631191191b99 0xc102862b00d9 0x34683462b800a 0x13d47f380171b4b) (w 0x125431085e11b6b 0x12562be87850c36 0xc1a6dcc07314ed 0x4672183c7c3206e))) (q (q (w 0x245a3e1cb2f144a 0x3a2248bc57315ee 0x14d452186f50956 0xf2521c7070a6e) (w 0xb1c65d403d8082 0x2bde1c88be08083 0x23fc18086db19c1 0x3c1c45f88bb0f8a)) (q (w 0x145468c48bf8cf6 0x4514178825a97c3 0x132c267855299c3 0x16a46c7800c899f) (w 0x16a40064d198b76 0xd5c3f34dc58b76 0xea62d683a88fcf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1261025489527685125),(23,761166616981053492),(26,936857034120347781),(27,990895282651873413),(30,990910679572848773),(31,7342691439533838475398),(32,7121294490099111927953),(44,999917878961578119),(45,16979255381),(47,1148524020133961863),(48,1117016417478754461),(56,779215654804922503),(72,250089580634849888059726635013),(74,1153060607929049304),(75,92915846799445),(83,936850438661218446),(84,14093884491596093177907),(86,1216014784571498502),(91,837764099563708551),(106,25388475337674377253666820),(107,1270046982634954773),(109,1531270604228059155),(110,77078356174456123116920994),(112,8818516559115780128904),(117,1000352269977598010409147957277),(118,100067639189659),(119,116010960257179),(120,6936804533562567213203),(138,614073270296196918405652258838),(139,29318849481636657039179805),(140,207993875794555023565875363844),(159,1139534415212847257),(168,6936816843473492692218193844944900),(169,51509329334361160360861263421866418182),(172,6752265019837868286089),(186,7932987261437885997188),(187,13208440781556264263750),(196,1724912745834659862),(204,11437553318590417379366),(205,42540427881791579919349884147113296024),(214,1117016417277452433),(219,66800826171962781559038094),(221,8154397743111568760968),(222,66800826230520022209536142),(229,8855513642150263242906),(237,4169459609949992132625),(248,30225580658762184805892100),(249,1324114369768120326),(250,1787984032748314628),(251,9408979025203170083004),(252,1107986675685154966),(253,2251609936497299083896645445173292),(254,15436906723),(258,1315079681447600132),(259,1315106069726666756),(263,594274090083926928477748560008),(266,8449437547608159715461),(267,1130522268155822230),(268,1153060607123431581),(273,1324087980348203014),(274,307041168638452088749129244700),(275,307041168638461097597651427356),(277,8194407950801318875095517702299680),(278,215427259534881771005071794196),(282,12655038453846748413990),(283,1121500773102297241),(284,105014636109975),(285,1035923583082487942),(286,604172472168378250068537655444),(287,1121515066753228936),(288,9445854485756463677593),(289,8265100717857529208985),(291,1148555360443424943),(296,1806001728584532012),(300,107),(301,102266259734690),(306,1657386792661942317),(307,140202699489448),(309,1878069767647412269),(310,1121515066753228948),(311,1148557009844887648),(315,136903761657880),(320,1139547610023633080),(324,38388006967742993730805780),(329,77078245480477032680243350),(331,1139547060267884750),(333,860289795288826018),(334,11474446833129337110590),(336,633901773380059439514267467926),(338,463918594066161671),(339,999920074092650643),(341,131957436235919),(342,9445602261634590720145),(344,2150158271677774314969489882882095),(354,74356059200793093166407842),(356,136354543165644),(359,113811265822856),(361,2576145826151573220057150113767430),(365,508960088569397265),(367,7969682573058819367045),(370,633901773896676373164203933905),(379,837769598330101906),(383,148568824826192081376132628492),(387,4612068857384620294164),(389,38386973832974677137874966),(390,846777897163456660),(395,1747442840008957956),(403,9408979024651534204952),(408,855785096552431766),(412,1589788262325731348),(414,7859159753297432559769),(419,633902378470275652120437309614),(422,101717107875892),(433,136900540309652),(437,7084410015749225414812),(439,11363577191111229612061),(441,999903583565996174),(442,999912927199961223),(443,621520257145511745897668952232),(444,1148524020133961878),(445,9445881518899099820187),(446,77380587633854580723564701),(464,262462633392378466706752110620),(467,9187302803108221173913),(468,9445818456959042101453),(469,9334921800491271078035),(471,1000352269977598010409617891360),(472,1139514621251829917),(473,2031716),(477,9445872506202152771757),(482,4686022487209387999264),(484,1135012671898681519),(489,34156213174251582665654304),(493,1720444884026351671),(496,14462814842529937571886),(498,9224241334949502181530),(501,38388006967746293205008432),(504,828748653367836805),(505,1080995317645164721),(508,1148522920622260386),(516,15237582624166085640230),(517,1148554806459515033),(523,19647258416744840498020384),(527,37783101318059662709923844),(535,123625283051928447866822660),(536,6937188265686821825131012254384150),(537,564567459035597411044922957960),(538,887298196832829572),(539,896305396087570564),(540,950348591616016516),(541,631425893781140035533712720034),(545,1459212463857246212),(546,108210888628097960200814670),(551,9445881516149313994914),(553,1139532766214004893),(554,1148557009912430780),(558,1468229558850871302),(559,13577312604388260847633),(566,1035945575865442438),(567,3579091736499086163988),(579,15053020595190753755202),(581,923326993851793540),(583,932334193106534532),(585,279808000370424893023302664236),(586,140204444491996),(587,14093884491595690663998),(596,1121517267924459668),(598,77380661434360918514974908),(602,1657386792527716423),(604,1148554259522642124),(606,1000352270494138392211066626080),(607,3800421137435417001991),(608,140204377366732),(615,1076479072627450006),(629,136355616866513),(633,1085481321462112396),(635,114861087508182335874703428),(637,9408956502255955804353),(640,314465182133603519358027694100),(643,16711483494),(656,9445872500154704789672),(666,990910679573102740),(669,9003002016997143945364),(670,9261364524272049627284),(672,13208364209366274596947),(674,38386973832963681350492182),(678,569517405619501529370367164550),(681,999917878962077846),(684,140202229817479),(686,9076811516241478590662),(689,140202162692249),(706,14905446628856175190060),(708,1531276106215890964),(709,756690509506453525),(711,633901773859782871820296167592),(712,15385147559110341443610),(717,311998672742776795077575876647),(718,1585329197751148561),(737,762659319474357768217977626628),(738,1135030266232471708),(740,37783433354953239218593817),(749,1116971878934913049),(750,311992929939422362203222278210),(767,5152286701149666042906178862850184),(777,25692699063457092894621713),(778,960734561463297070718536327172),(782,1022594089789506730268404990039),(786,92368775725188),(787,123709488226454),(788,1139527814586015897),(789,1918659562391637983241),(790,1148539963320803478),(795,881497936505247464562423439365),(797,1603340847749865477),(799,1589817399853654021),(800,97019507005258390101475335),(802,1878069769794920477),(805,9408979014204631015586),(811,38385793119740276307787796),(815,2031845),(820,309519165997544756919495245870),(821,3579078225700204052500),(822,227056332455986),(823,140202431127709),(824,626470203840308021488094978217),(825,1148557009912447198),(826,38386973832963681350451225),(827,1148555905367113890),(836,33853944789819434383802372),(837,9445881522748665798861),(839,77078356151935925822840994),(840,9445881522749001294014),(842,1121499673590669476),(848,38387195225417763256680495),(849,77380587521268990904746152),(852,119860593524904),(853,7969862734086948462728),(854,1130507972356915350),(856,15089945617330784911409),(859,1974440),(860,1144046262788341934),(861,1080995317645164718),(869,11843318662559812943920),(870,1148557009912176828),(872,140200551743650),(879,123709823844559),(881,1909593318791725106),(889,38387564236863727164506116),(898,32039670540121858879045636),(901,1031448024491663570),(902,1148555360443572417),(905,9445854496201421283481),(912,1040435979809628329),(914,127008694296791),(916,636377653938335624569996877981),(924,959367338091946117),(925,34156213174254881670037540),(937,458067134196738088660816535581),(940,5132063721736688662495436910100668),(942,1139547610023649464),(944,9408979020803177095330),(945,3689691126247949647876),(947,1720444882952609847),(954,1153061708313116862),(955,1144014372185055295),(969,9445854479156642119833),(973,77682671415701714238283840),(981,1751936540138848260),(982,67103352950426848959185046),(983,1769950938648330244),(984,1787965337157812228),(985,3763487110841554223108),(986,1751958533056086060),(987,1823994134176776196),(988,3318039),(989,1842008532686258180),(990,7748447747163028619411),(991,1878069768117198868),(992,262474421489161483201370275844),(993,1878069768117198884),(994,3547445),(995,38388006895679902000398401),(996,2435051291319650533380),(997,631405037375556232685008658455),(998,3252489),(999,3318025),(1000,115464222261428487545389103),(1003,3318029),(1004,81304430810679363213336642),(1005,3318031),(1006,3547409),(1007,1769972931565568044),(1008,1540282755446136851),(1009,1612345298024325127),(1010,2629943),(1011,7932915196146662686868),(1012,1153060608666992819),(1015,3449113),(1016,3514649),(1017,3547417),(1018,77078356174462170833584300),(1021,3318043),(1023,3416349),(1025,3514653),(1026,3547421),(1027,3318049),(1029,74357940746170613403664532),(1030,3252517),(1031,3350821),(1032,77380661330747888502218920),(1033,7896026202252887867529),(1035,14352044320389790793794),(1036,14499618272979467206722),(1037,1783483730447679532),(1038,14794766178158820032578),(1039,1819512527466643500),(1040,1842030525603495980),(1041,14942340130748496445506),(1042,1878068121400131634),(1045,2271773491464582780496249394085892),(1048,18135842874288826065534996),(1049,562996686692458516),(1052,21104029996757999467943174895263260718),(1053,3383607),(1055,3449143),(1058,3547447),(1059,940872212773536944972848529436),(1061,3350845),(1062,1711436585125814331),(1064,3350847),(1065,815235655193903188),(1071,3547457),(1072,3252549),(1073,67102135271651103778979985),(1074,3252551),(1075,4685968444562810036279),(1078,3318087),(1079,1139511872942481555),(1080,1139527816062607517),(1081,1896082519909613618),(1082,11437661439067005837365),(1083,14610298737421724516418),(1084,77380587498748243787415740),(1085,1134987379439861884),(1086,684627416702812184),(1087,277330608654923736974124138512),(1089,10330469431197724491796),(1091,2793793),(1092,9150521906048984481808),(1094,1153061707440652495),(1096,1531270608053510173),(1098,208915733127228),(1100,1153045214162231501),(1102,1008886589873487968),(1103,508966138030858257),(1104,657604719426961424),(1105,9408654724793481052317),(1108,828761848849604741),(1110,3579028674007997480992),(1111,139102449369175),(1113,4665489063924366747346849066451097),(1115,702645111263600673),(1116,3449189),(1117,3481957),(1118,3468379716618840866835),(1119,37783101291044111051563044),(1120,309521886228302928163606331430),(1122,3449191),(1123,3481959),(1126,193520556695584),(1127,67132261031769992436841700808414363654),(1128,1892520),(1131,34156213174254881468710950),(1132,3481969),(1133,9335065928322052685958),(1134,202866405654608),(1136,633901773675297423283573186764),(1137,51177427936563469212387987540404125700),(1138,604183654732200676539210301577),(1139,136354073264332),(1140,1445724203889631252),(1141,37782068102212808392048669),(1142,1139532216055480488),(1143,84628386433217747979804692),(1144,38388006882169101775986713),(1145,9297920205609078169724),(1146,9445881522747256512685),(1148,29319919505397767626555414),(1149,633901773896676373164203933900),(1154,9335174032858675683511),(1155,3383655),(1162,702640713217089569),(1163,77380587629365827926139028),(1165,77078282130749907755303060),(1172,9445881522746383933623),(1173,11806425167262682431505),(1175,262466260059102798556430442500),(1176,38388006841633956350369812),(1177,136349710737540),(1178,959359089875525766),(1184,633901772974222062692798234648),(1186,14056991010046415265854),(1187,5192923329947298464133601450803345),(1188,55617266207344130883035289),(1190,2150175607069896720337864199553028),(1191,455613017328971942353361403920),(1192,7969930302377627345032),(1193,73751264213560905203613829),(1200,8117526762517462917253),(1201,1103486374659940518),(1202,68007870329103000978653317),(1204,74357940876775002597507225),(1205,968375085894385718),(1206,999912929481638033),(1207,108210298332287599078989862),(1208,1878047779360841753),(1209,544758907138954726934582444164),(1211,631425893449098665299034153170),(1212,828762948495523990),(1214,38388006895679900658139191),(1215,1013423728363749521),(1216,9335065932723455115348),(1220,7637807827212045525128),(1227,38085074311363111413989420),(1232,101717107744820),(1233,101715093749812),(1234,4949363559935925670955971049431101),(1236,2555863416547921549635402221363244),(1237,1139547059999383758),(1241,9297978754048064987190),(1242,1000352270494138392211066683424),(1243,5192928283823776766255102797684898),(1246,14905446628856040898589),(1248,633902378396380561943999946914),(1250,14905446626656480772125),(1251,9445881522749001294017),(1252,9445881501854723408034),(1253,990909028627619987),(1254,9150544413602230616196),(1256,136349240836228),(1257,77378373745326616365777041),(1258,8296300305348318085153005750108166),(1260,96725429056282854917668884),(1269,3579091735399373602836),(1275,1400689311288639550),(1277,7969952809929598738585),(1281,141295700901952),(1282,12618036870511105556559),(1283,626473226892776360596723966005),(1284,9076653869361651949718),(1285,6936804533563372576901),(1286,1720444885033271358),(1287,1540282755446382614),(1288,231),(1289,13577312605488510509093),(1290,3416421),(1291,34156213174253781957345348),(1292,11363577188362450542617),(1293,9408812373322977894598),(1294,3383639),(1295,18740379517029239962648584),(1296,18740379584583234373206036),(1297,25691961310803128658108438),(1298,3416445),(1299,4612172460518827065376),(1300,194072191909996),(1301,4612235516962065334304),(1302,37783433323428041827393568),(1303,38387564029689350561570836),(1304,131401304367238),(1305,10330568524683647590420),(1306,9445872508401511735444),(1307,1153061708313116883),(1308,1148555358832615535),(1309,1396183508611162134),(1310,13023973324872827199510),(1311,314473646385412919117069566022),(1312,28317776302989068642130713966038496449290116964356),(1313,77380587588822435559547028),(1314,1396149973036736534),(1315,1148557009912430812),(1316,9445881522748330311893),(1317,186922815889428),(1318,9408852906269715611798),(1319,1148536666665402521),(1320,3383679),(1321,3137917),(1322,1121500773102297238),(1323,9002984002601855647877),(1324,972894631594729605),(1325,756683909819277361),(1326,4612235519711716933712),(1327,11363487112521276694553),(1328,12416393280),(1329,15237506057473787895815),(1330,16443154556),(1331,170158797699022534937725346074527881437201),(1332,262470492037476332793191841836),(1333,106115691282594),(1334,1612349146651205702),(1335,14563876948),(1336,14563311640),(1337,14563876960),(1338,14563409944),(1339,936828446482432135),(1340,1245208),(1341,11363649242107862032389),(1342,8117540287063797440665),(1343,1153045214162247888),(1344,423386199433068564),(1345,2531613),(1346,1139531116745236676),(1347,18135916674775919785852948),(1348,1603389776487833701),(1349,7674552683927042113669),(1350,4685909891720541290516),(1351,4686022494356415168544),(1352,314473646385412920766806753312),(1353,119989687923298944350830596),(1354,9150269676428479438901),(1355,1474612),(1356,12416622745),(1357,14228463700),(1358,1736788),(1359,3449141),(1360,29319661129369800717606937),(1361,38387896273771052065546287),(1362,950363987329343654),(1363,13577312605487772336145),(1364,1148519072331514006),(1365,1490998),(1366,1148519072331612310),(1367,3416405),(1368,2892117),(1369,15200626083974212878353),(1370,3579091736498885148704),(1371,1589840494832894014),(1372,3514721),(1373,3579091724402780667936),(1374,9445854496201219956889),(1375,155039394127890),(1376,7932969247590541836438),(1377,1040449725516931225),(1378,12415664152),(1379,1720444885033402462),(1380,1391681011582509109),(1381,9335174032858474356889),(1382,3449173),(1383,210474592166844174227206209548),(1384,76169411036720840517574803),(1385,115465033918161135642271766),(1386,1139529467276443853),(1387,1720444885033402430),(1388,12416393268),(1389,1153060607929000143),(1390,999917878961684615),(1391,15237582613718174720022),(1392,6641530511650326749316),(1393,9445854496201421365431),(1394,1835104),(1395,3137857),(1396,9335183028513058496708),(1397,38387453479834795660148768),(1398,38387896273750158727315488),(1399,255044968012293734397450125334),(1400,14093884491596093440062),(1401,1112492474403037332),(1402,119307481849884),(1403,37781330218939061262123040),(1404,990910679573176468),(1405,34155954870289456265691158),(1406,13208377720165357772847),(1407,11363577185613537116185),(1408,945882303675396962261567692846),(1409,756688860037677108),(1410,1724940787072729168),(1411,1116976830227316788),(1412,38385793097219529056239648),(1413,16980549716),(1414,9187491976833968570549),(1415,7932928714643804070023),(1416,1153058408301519029),(1417,9002857885867424587923),(1418,9002970478057333629075),(1419,968383332164452484),(1420,65894242622850078675615876),(1421,1153061705292906672),(1422,980563370873363782897716543520),(1423,1013431426018943123),(1424,1000352269977598010409483690016),(1425,1148541612990840974),(1426,7674638260567104700561),(1427,13208377720165559361615),(1428,9335025395928627650708),(1429,9002857885867559002260),(1430,105015844151461),(1431,3416373),(1432,477902286077393014560904200337),(1433,1121498023316365366),(1434,119860794556561),(1435,14093884491596093415511),(1436,2793781),(1437,435580207154399965940830382033066233430045),(1438,14563876950),(1439,7859141730650706591892),(1440,14647106643980540108804),(1441,1108004270019068039),(1442,117110270566547),(1443,7748456756011550802067),(1444,8194355942810861777645007886712854),(1445,3568500366793346693032449944603238202729480198),(1446,9002857885867424759941),(1447,4686036006804967432272),(1448,9003002016999425859732),(1449,3514709),(1450,118210453495989),(1451,9076770979995400429718),(1452,123709488152729),(1453,3568273057008844520987282489614878585668354080),(1454,950360688727212182),(1455,3925366735148544090211014647609288722236047389),(1456,9408961008054002262200),(1457,1153061707440652496),(1458,38387564232372776082063408),(1459,4381525419301844682499234724905092),(1460,38388006967746293205024816),(1461,15089733919008555704326),(1462,2679079),(1463,65894242622850079749456006),(1464,7932928714643804045462),(1465,215421214167891416914290016281),(1466,3121461),(1467,4612235486722340921369),(1468,3121509),(1469,169882936098876),(1470,1711436585461653564),(1471,74357940935342691024781490),(1472,972894631258988692),(1473,1445688469291941908),(1474,972861642219094161),(1475,12986944728737794727953),(1476,38388007008281438160666684),(1477,3121463),(1478,1121496924677243028),(1479,1855518784765788192),(1480,38385793119740276106379296),(1481,3121473),(1482,4686035980413936566304),(1483,2150098845719558013830939430526982),(1484,76775054650753708889129102),(1485,1387154318989631508),(1486,3449175),(1487,6896712543703828602035422833614868),(1488,9445881522749001547998),(1489,28317776302992558027903688022702974432708674076676),(1490,38387896201690914952200230),(1491,12618036868861837647879),(1492,8449437548707872874653),(1493,1139514621721690274),(1494,4612235516962065334352),(1495,229256563998780),(1496,4612235510914549776416),(1497,4612235510913610252320),(1498,1387141674270367780),(1499,1878069771338817572),(1500,940942028867029695485570416676),(1501,140200014946457),(1502,1540282755445891091),(1503,139102919516317),(1504,11806488200064608370720),(1505,68623626609927105111567156882696192004),(1506,1396149973036736550),(1507,344406301646204036992263735603516295848084),(1508,33853833920188962826453008),(1509,210562987049040),(1510,38387195238940657437827097),(1511,3514711),(1512,8523224525002509697087),(1513,9187451426842451558548),(1514,9334881264245931221125),(1515,3579091724402914983968),(1516,65289263105109717679243410),(1517,9408961008054002262199),(1518,1540282755446382662),(1519,4612235510912603635741),(1520,1121514519011033236),(1521,19647332235247982129446932),(1522,1531271707766464537),(1523,188572754493472),(1524,3136315805293932101652),(1525,37783433354935644885319712),(1526,37783433354935644281241632),(1527,7969952807728494854277),(1528,136903761657940),(1529,14020088513050473668653),(1530,999917878962077879),(1531,9445602261634255175837),(1532,1103503968993730758),(1533,4612235505416387600413),(1534,14021056788617746677780),(1535,562996687028002841),(1536,1711436586065436741),(1537,9002857885867559002276),(1538,990895284665163916),(1539,562996686222671901),(1540,9076766459352336187455),(1541,7084360464604760547353),(1542,4686035991410395021332),(1543,4612235516961259929620),(1544,1855551773201834004),(1545,671105069659684917),(1546,12545173125540996358164),(1547,869298644079460514),(1548,851279847053607069),(1549,176480005750844),(1550,208915598565436),(1551,1878069769795043388),(1552,10330559516384881221654),(1553,4169450602749797728288),(1554,1103486374928408733),(1555,1112493574183149725),(1556,77380661308229890432319645),(1557,1134991228871409788),(1558,9002839869819446468756),(1559,11363577184513824161817),(1560,1265547233580154912),(1561,9224227824150620029085),(1562,631425893449107672498691563726),(1563,9445872500154973249752),(1564,1148555360644874433),(1565,999903581418209427),(1566,77380661420837475651690679),(1567,631424986976148929156377723030),(1568,38085074315869460290175015),(1569,1585320401456832537),(1570,1148554806459539606),(1571,1117016417277452494),(1572,19647258394216945212899336),(1573,19647258394216945212899348),(1574,1108009217821393103),(1575,1261089811427696662),(1576,4685909891720340357152),(1577,3210116292387652419604),(1578,1878060425154437188),(1579,12618144956902162473030),(1580,106389641590200916993515552),(1581,1878034033519509524),(1582,1540278906014556182),(1583,4686035980413802307616),(1584,1878069772278440037),(1585,1148555359906676919),(1586,10330415389651463372805),(1587,139102583947432),(1588,7674638263315883761806),(1589,14093884496541143916583),(1590,1144031964371361887),(1591,75566940623001156706558099),(1592,1148553160883421371),(1593,1927609364018274324),(1594,140752589611215),(1595,5111711971772919535662975778193548),(1596,972878684850651152),(1597,71939609662750368669941926),(1598,1711436586065731685),(1599,1013431976379195575),(1600,14020088513050473570349),(1601,1013411082570768532),(1602,1400667318371532822),(1603,1148557009174143191),(1604,5111771392894879038909064716451988),(1605,38388006967749042118574128),(1606,9445872513348642807961),(1607,19647332212727234408218646),(1608,123709823836368),(1609,990910679572709445),(1610,209462670016580),(1611,11806479192864883712025),(1612,3579091735399373209620),(1613,15385071001762416197637),(1614,9445872500154771898583),(1615,77378373754333815486300305),(1616,1531271707766267929),(1617,972894631259168916),(1618,77380661164111953577394321),(1619,314470321470415540720478142508),(1620,936845491261546632),(1621,14093884496544566927454),(1622,13245334269153927553118),(1623,6896712543703238274698767224741908),(1624,215421516141055859897210675204),(1625,633897844481704544926036197520),(1626,9076811514592278274246),(1627,9076770979995400183955),(1628,1117010917370028164),(1629,869298643609600157),(1630,999917878962077875),(1631,465527215438950560121555613528082893783062),(1632,31133455808773400576704534),(1633,3456787025699210412184038061023333265229160470),(1634,3136252754899148914708),(1635,13577312605488041173069),(1636,614092010897349643393312153734),(1637,633901773785977887723682726069),(1638,77078356174462170967818414),(1639,38388006967746293205008422),(1640,14020088501502648746021),(1641,73752444818694071368491141),(1642,1013431976446238877),(1643,77378373727311667630719133),(1644,1612356293946564678),(1645,14647097636781151133702),(1646,9445746396066469306525),(1647,972878685119127685),(1648,609124836788429574634028155030),(1649,972878684850667653),(1650,136898996650116),(1651,21104030014093391368996621587340279863),(1652,1585320400316006417),(1653,869296994543485073),(1654,9408708773487305965734),(1655,846777897163235461),(1656,186926976639058),(1657,14647012062339038109700),(1658,4612235519711582486576),(1659,77681158625073231324913800),(1660,9445746397715938083029),(1661,1067447680156934276),(1662,8302021240249378193558),(1663,11806425149670160539665),(1664,1153027619827474493),(1665,123709823836305),(1666,37781330218940160975044630),(1667,9798992004),(1668,2576128482599459764189059174686726),(1669,9298023808193663434908),(1670,9076874545743393079471),(1671,14942245541958624911366),(1672,9076626847213997645974),(1673,626473526762809314453939830934),(1674,1612349146651205670),(1675,8523251547150365401238),(1676,547233879157993619320214716549),(1677,569519520243489608599902273670),(1678,119999095960961312065503310),(1679,59485184138905808780514904822820470850),(1680,1071978770998018193),(1681,77078356174451172697350306),(1682,7969952807730374049939),(1683,38388006850642804537008153),(1684,792725353370058887),(1685,1711436585461653587),(1686,1121500773102297223),(1687,38387564200851427920691238),(1688,123314603042287727034376258),(1689,1139516821281816738),(1690,1148555360644817089),(1691,6936754980772325261457),(1692,73752444949314401467441285),(1693,972878686863958164),(1694,633902378211998707192077582498),(1695,9298194926832661831741),(1696,114859316620751259287593005),(1697,9408961008054606405816),(1698,77380661402821424854696098),(1699,1013423726082072711),(1700,74357239914028594649227399),(1701,968371786755506323),(1702,118209647976595),(1703,1116998822943662096),(1704,25994340335139282386731012),(1705,4686035998008270110752),(1706,572010485097414688),(1707,1396163717401862163),(1708,1396149973036507155),(1709,1117010918041362486),(1710,1585336894333083680),(1711,633902378470248625024578281678),(1712,1080994217999442092),(1713,307041168527758110209454997532),(1714,140204712845505),(1715,1026918033095172228),(1716,74357239927539943622721671),(1717,1139531666433941652),(1718,990910129817165981),(1719,73752592536779443454517405),(1720,9335025395928627847325),(1721,1540298698364862486),(1722,1148536666665402575),(1723,9408979024651468054709),(1724,8117540287063797440645),(1725,136354408882380),(1726,1139547059596730551),(1727,14942159953224739758086),(1728,13208440776058035019846),(1729,14094708658021262041135),(1730,936845489248239749),(1731,936845490053587077),(1732,9408979023552426025150),(1733,8195039304452853096163089016373292),(1734,1153061705292939440),(1735,932341889620869256),(1736,6789217056979600720008),(1737,6494033123002691993736),(1738,118779396986059571631013892),(1739,37782916742518788984291357),(1740,1585329197751574560),(1741,122060287959175),(1742,208924121587772),(1743,14020097521898996146236),(1744,108210667235642776568061984),(1745,1878069771674361892),(1746,981897982155833478),(1747,25502392427),(1748,12987016794579310878752),(1749,972895730905170070),(1750,208915598377019),(1751,208915598368797),(1752,9150521906049991196817),(1753,136353871487108),(1754,123709689569486),(1755,841831266974903526344485814276),(1756,114358941220999),(1757,11806353092076257116189),(1758,1040453574210543826),(1759,3099395315889445421062),(1760,959372835784401053),(1761,1108007568553975958),(1762,995412629462950021),(1763,114859759342582637286236192),(1764,1878069770868924493),(1765,208915598417979),(1767,108211847827261846859669536),(1769,1153061709319692471),(1771,1459212464192790532),(1772,1603340847884836932),(1776,115465402853049207104331808),(1777,114861087508179586625601596),(1778,9076766462650871070886),(1780,127008023158934),(1781,972895727079120967),(1783,1720444884026376251),(1784,5111771402567281864138860839272596),(1785,125908847091925),(1786,77078356138423477673042082),(1787,8043748802220791185540),(1788,2271899778577775274351287710793772),(1790,1148557009375109293),(1792,972895731106373767),(1793,19647332235236435579551764),(1794,1139547059999326365),(1796,9150557956290641444996),(1797,1950076232515371016),(1798,1153061708313116865),(1800,1715930838434857028),(1801,4612235513113841639501),(1802,11437445232199360462895),(1803,4686035998008270094368),(1805,5192928282312693409316950403989661),(1806,122408425186410819356295234),(1807,119688342092277903713206338),(1808,38386973864499874327928857),(1810,1121518367436087446),(1812,1148536114828992693),(1815,9261364504478491115668),(1818,118211795656837),(1819,563012080190726176),(1820,1108004270019068111),(1821,1080995317645164735),(1822,972890232742617221),(1824,936845491261546636),(1825,633902378359595188227398795426),(1826,64382089111547529435299997),(1827,1531270608053313561),(1828,1787957642321502212),(1829,11437445226701466550279),(1830,14093884496543895789647),(1831,1612345298024800335),(1832,936845489248256133),(1833,11806208974138261053457),(1835,1148538315999994054),(1836,1531279404347629573),(1839,14020088513050138124341),(1840,1153058408234393753),(1841,1585320401457127453),(1843,1153045214564909263),(1844,140752589619407),(1845,4686036006805302992976),(1846,8302021206160155213958),(1849,38388006967746293205024828),(1850,972878684850651281),(1852,9187451443338951557268),(1854,972878685857325108),(1855,972878686729740421),(1856,92369245626500),(1858,1139547610023387289),(1863,3579091736498884837398),(1864,1540298698834763798),(1865,37783101282035263066349621),(1866,74357129233564152391721113),(1867,4686035996356855111709),(1868,4612122919273859874848),(1869,37782510954692559136620573),(1870,1148557009173881015),(1871,7969822201690033627269),(1872,855780146803818641),(1875,65289927250955564112724121),(1877,7785255666367503343748),(1880,756688860172394633),(1881,7969822194543208071313),(1882,972878684850552967),(1883,972878684850626695),(1885,202866405539872),(1886,131957302001805),(1887,108313439436965),(1888,4612172463818771234852),(1889,972878684850651271),(1890,4538335942979289874454),(1891,37782510954693659118010390),(1892,1148550409084141744),(1893,604183654732200676539210301572),(1896,756691059329900678),(1897,788221753742688392),(1898,100616589467780),(1899,9076770979996407218326),(1900,815243902068105350),(1901,959366237707739270),(1902,609136019573626447386241253544),(1903,1148557007496159389),(1905,8265136760400524206236),(1906,38387896287284599861264464),(1907,1108005919353659542),(1908,77380661294719091550208157),(1909,1148557009912316094),(1912,58337681405932864185581713),(1915,9003042553245705347282),(1918,1035925232349929606),(1922,8449437547608159789189),(1923,1603340847884836900),(1924,436899197472735254),(1925,14020966716623856967712),(1926,1153054010859307223),(1928,1387141674270367764),(1929,9003002018649834406021),(1930,9187469459386929922181),(1931,3579051193653321211926),(1932,1585320400517308441),(1933,10330613566177009647636),(1934,67),(1935,1531270607113789465),(1937,38388006967726499579748405),(1943,990910679572783237),(1944,1013431976714764433),(1947,1031443076219551892),(1948,11363577188362316300317),(1951,1153061708313141438),(1952,1153061708514320574),(1953,9335178530960543547549),(1954,1148557009912266936),(1955,1116979029519540358),(1958,30528992813381748808515604),(1959,9076770979996205965462),(1960,127008022667411),(1962,9187347846801680384148),(1963,9445854496201354256537),(1965,1445702214193750041),(1966,9002984002601856114836),(1967,19647332235249081641074710),(1969,1612420065151172678),(1970,9187451432340009697428),(1971,9076798002144061571207),(1972,1121515068901204103),(1973,1080994217999245484),(1974,8191327264457945718919),(1975,1121518367436087431),(1976,9076798001593970114695),(1977,633902378359595187678180262094),(1980,115457101809195093984813111),(1981,139102651064525),(1982,12987016787982039588881),(1984,11363757329598631878676),(1985,118761685901447),(1986,9002857884217955917972),(1987,1130525566757953671),(1989,11806208975238779346969),(1990,15101255815),(1994,9003002018649833898131),(1997,1153061706366836926),(1999,11437553318590417354774),(2000,11437553318590417379350),(2001,93696436884977388666396697),(2002,1153058410180829368),(2003,15680241429891399680048),(2004,16644120592),(2005,38387453493361538668937248),(2006,4949472509237705193106983221379220),(2007,8892253978219175354504),(2009,9076798003793396162710),(2010,972878684850667655),(2011,972878686863958151),(2015,7859141737249454194841),(2023,11806479192865823432736),(2024,7969952820925654245509),(2026,15237433991081509568537),(2027,855785096552456327),(2028,8523251547150365376678),(2029,2576128490155799620174094440783916),(2030,4686036004055785652256),(2031,4686036005155297280032),(2033,959366236768223379),(2035,123709689569415),(2036,15237433991081979469849),(2038,633901773896676362166604251298),(2041,972861642084851847),(2042,1711437685778194461),(2043,828746454143238289),(2044,77380513828852892930859183),(2046,37783433305411992103944221),(2051,7859141737249454235781),(2052,828762948495548566),(2053,959382181498790021),(2055,9002961468658854166676),(2057,125908511531156),(2058,4686022490505305563183),(2059,14093884498193632993367),(2067,1153054010859290837),(2068,9224227824150620070045),(2074,75566940623003356736667826),(2075,562996686692442132),(2078,13134590742771008118852),(2080,1396163716931960851),(2081,15385147574503235821645),(2084,7969961814929628668051),(2088,1657386790648406055),(2091,1711436586065338413),(2093,1720444884026613847),(2097,140204712927415),(2099,262463237744553761983627837444),(2100,152464114477142015958780054190553332850734),(2101,210469454010749894714980565017),(2102,1724914395572043808),(2103,15237573608719084118071),(2104,32038674285319895036256262),(2107,76472675441733133644497041),(2109,14093884489946423287870),(2111,262470492037476332790507159556),(2113,130881457479341079802462230),(2114,8154433770812364849288),(2115,73752444949314405293146245),(2117,9076622342514455814294),(2118,864795044384989340),(2120,119687567288493311217205314),(2121,11363577191111095369757),(2122,120960574496901),(2124,11437373172956055117849),(2126,972878684850643080),(2128,14093884498193834369086),(2130,7969952807728494739589),(2131,103374594950219900188172295),(2134,7969961814929762885768),(2135,56493954600969034386773374402056871957),(2137,534850247008262335703962157190),(2139,972878686863958152),(2141,1035945575865442455),(2143,1315079681447600149),(2144,1603336999258267693),(2146,101552757571491348361781273),(2148,15089914069593136472110),(2149,1900524953319499691610939065681275752275786290126536212498),(2152,11806353092076257017881),(2154,32038674276312695781498884),(2155,208915598770267),(2156,1112492474403037348),(2159,38387453493357689371549721),(2160,314474553079777614694311190581),(2161,1585336894333050960),(2162,108505778346419773397311553),(2164,1013430876867567824),(2166,1720444884026400827),(2167,6896232216620433909786073026838532),(2168,2292174757820739162940200808988716),(2169,15089828501747556081668),(2170,1711436585125765173),(2171,9076653868811761819798),(2172,14093884498193834369118),(2174,96718677692073663508422681),(2175,1013431976714739920),(2176,936845489248206861),(2179,14905541226988472623148),(2180,945894393560868001294238400574),(2181,8117540287059636330629),(2184,1612356293946564646),(2185,115465624213973144219402278),(2192,968375086297063574),(2194,2619734905938841247748),(2196,8296352310013454361379438493581316),(2197,8486502177488550289558),(2201,1841981044291584004),(2202,14093884496544365289527),(2203,855786744074911886),(2206,11363649248705133256724),(2209,15237452002731642806327),(2214,7305658333200229924999),(2216,1148522920622260288),(2218,1148557008100139191),(2221,1107989974287311011),(2224,855785096552431751),(2235,9408708777335999340706),(2240,9445881505702410117273),(2242,981897979001675909),(2244,77077322904561673680732317),(2249,1711436585125814325),(2252,14905446628856040955950),(2253,756690507694350397),(2258,1603338098971279396),(2259,8855513642150263242902),(2260,13134644792563807584292),(2265,792729751416569992),(2266,10330320810210796642311),(2267,1013431976714248337),(2270,105015642783906),(2274,6678405983748827086872),(2275,1932095923027591238),(2276,11363649248705133297709),(2277,11806425149670295044143),(2279,13577312601638340788271),(2280,7969822201691040325780),(2287,1013411083510292615),(2289,1008906931979452512),(2290,15089819494548301324294),(2299,136351724003460),(2301,1116978479696093205),(2302,9187491959788853706900),(2303,5192928284428645734132113135296674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37361cf86830e9d 0x20a40a491b5057d 0xa2c40f87df0f6e 0x10526e8c415081e) (w 0x3eca6eac39703c2 0x16a429b4ddb8bbe 0x17fc14c914c9bbb 0x63a2ffc0af1732)) (q (w 0x43fa5ccc34f0af6 0x49429b4ddf8b62 0xc226f3c70f0a32 0x317a130c26104be) (w 0x23cc4ce4ded872e 0x155e0ad855691e7 0x2a3a6fdc5d31c2d 0x11840064dff9d8a))) (q (q (w 0x34045b44df79bee 0x25143a54d0187d6 0x10ac214837f079e 0x1cbc33d8d01055e) (w 0x3406093818c8857 0x2fac703c6db1ebd 0x32ce65987709c1f 0x2a2a70bd0e51b01)) (q (w 0x254604184ed12a2 0x206470f87351955 0xcea70cc86b10ca 0x193410d845716ae) (w 0x373c68f464f8c9e 0x347440d4b579b32 0x347e004813a9a3b 0x25be42288c512dd)))) (q (q (q (w 0x108a6e7c67b1bb1 0x23da1f9c77107e6 0x17723b8c9032106 0x25bc4854e2389b2) (w 0x11124b7c7651222 0x241c5288e199c32 0x38ae0d181d49c4f 0x10666b804113a5)) (q (w 0x38c2aa85990df9 0xce430740e381be 0x16663918e948673 0x1de24e9c1611f65) (w 0x28dc50d41cb8396 0x335e6b9874c946f 0x28de26384c3146d 0x274a533c1eb14cd))) (q (q (w 0x15424e9c7150ade 0x38b638a85610a2a 0x129424884c30b82 0x241c52891088987) (w 0x138c5c34e318d32 0x1f8e3f18e4a970f 0x192e38d864b0d21 0x268e0b089a30325)) (q (w 0x156a325c7810c95 0x154a195c6fb0656 0x1dc23f4e339bee 0x28ee51d91349c7f) (w 0x156a5b1c50316c5 0x179c61a4e4b88ea 0x39560418eaa986b 0x11fa5abcd5d16ad))))) (q (q (q (q (w 0x9fc0554e5b889a 0x39761ed8a6884ff 0x1c8c179816d066d 0x34e60978d389ccb) (w 0x2352737c12f2215 0x4ac0c64c5598aa 0x389406f84369ce3 0x347a21bce2d1ede)) (q (w 0xfc2cf4d1f801e 0x2bc067403f8a66 0x33ac65d8c049cef 0x1d0c7b94c05858e) (w 0x1a2e3be868a9cf7 0x1dcc7f682a91741 0x10dc2544e838e7a 0x3a1e28a85611e2a))) (q (q (w 0x4445cdcb9b1121 0x229c55788b10f8a 0x28545128de29d13 0x315662a86c89bc7) (w 0x5d46f44e8b8d32 0x41c6ca4175889a 0x37a60b081929b2b 0xa6e1b882730535)) (q (w 0x44da746c4f91b71 0x3ff274acceb07ce 0x8c2214ea383ca 0x147e28f8b7e9d4b) (w 0x7425bfc1330085 0x341a754c1a30bc6 0x40da755c1210266 0x257a756cc070222)))) (q (q (q (w 0x276c4d389ff180e 0x276c02d89e4934f 0x14cc2dd8d1e980f 0x347a757c6fb1946) (w 0x145c29c85330b52 0x164628685909a3f 0x3ae62d085ad0d51 0x2fba4b4c70f12d1)) (q (w 0x12745344bef8af2 0x1054207874f0516 0x7ca24ecf0b1b96 0xeea0f9c45d16da) (w 0xacc8e743bb8d26 0x3d8c3bc445d963a 0x239a349c72d0dae 0xc9258ec5a10b5a))) (q (q (w 0x2db6285814b190a 0x34a642c1a103a9 0x1e044944ecd980a 0x26062d789809253) (w 0x241255ec7011579 0x1e4464649058e2e 0x2c361aa8b0c991b 0x31fa58ac70f1629)) (q (w 0x17cc4e94c7f8bd2 0x3b3e2bf8e6893a7 0x2b0261ec7431879 0xf9c1d54ac182e6) (w 0x35a628d8d688757 0x155a48bc78f122d 0x17dc51b45578a3a 0x37963918de4946f)))))) (q (q (q (q (q (w 0x4382738c5751ce1 0x1bfc2c74ee19e46 0x1a3e374868e8b1f 0x130a178c2f106ed) (w 0xe747564377898a 0x14602881f28987 0x14820f9ca75064d 0x93c15843278afe)) (q (w 0xac60828c52849f 0x193a127c24f20d1 0x3c740a945218e46 0x193e0f28b5e82a7) (w 0x2be224ecda70939 0xfe469e4a758246 0x369e1ca8e5298a7 0x3692629c71d18a5))) (q (q (w 0x342a729c1a3033e 0x1cc43a64d0b84a6 0x1dfc5fc8e829d5b 0x2e742a34eed8bce) (w 0x32ac547890b02f6 0x47920bdc5d30d32 0x151e0c38185028e 0x7ac777c14b1d1d)) (q (w 0x9ac2c28bd69de7 0x32c43db839105c2 0x53455785250056 0x326474788a7029e) (w 0x31f20a6c50b0c12 0xd9c1904cb18e5e 0x284746436986d2 0x3bd604f81c49d1b)))) (q (q (q (w 0x7741eb906d2269 0x3bee0918f949df3 0x3bfe4f886651325 0x33e2780c35b0e55) (w 0x19944ce4cf98bc6 0x186c252861e9e07 0x26744fc80969e17 0x28ea787c9dd13f3)) (q (w 0x232c4638845121a 0xaec5e04a3b87ae 0x132485d4f1583ce 0x18840c984330a9e) (w 0x160428180890482 0x3402120c6590cba 0xd0c40540838106 0x15f43c28b628867))) (q (q (w 0x2d8e2d88f2e8a9f 0xcfe175833f12a5 0x167a4a9ccd51bed 0x1c2a680c1a30b4a) (w 0x2e8a790c5170b42 0x68c0e54ba39c2a 0x53c66041cb8e86 0x3fe416e4cc188b6)) (q (w 0x10a421282731966 0x17d43b942dd87de 0x160c11f44298e86 0x3c8e42f8b3a847f) (w 0x30ac80386fb14b1 0x27e44ee8579167e 0x334a615c99d06ae 0x1822669cd390df6))))) (q (q (q (q (w 0x21ea69cc7b12122 0x267243dc16502b6 0x67c6f84f2586ae 0x1c3c28c87bd034e) (w 0x2cfc69288f28f7b 0x279a479c1310322 0x2cfe09881611856 0x23ca615c70f19a5)) (q (w 0x23ce2bc8f25167e 0x27e44f381610fcd 0x44823f3c8f313ba 0x279c096887b06ae) (w 0x1f9c47989dd13f2 0x1f9e3738e2e86af 0x3ed243dc6e9201d 0x2dc2479c1650ada))) (q (q (w 0x14745264b3f85d6 0x26725b8c56902b6 0x15c45e3435786ae 0xf0c38487290f4e) (w 0x1ca609b82190b7a 0xc4c1bf81ff1d81 0x183a5e3c67b0622 0x349630485cd1a62)) (q (w 0x3752717c12b0329 0x205c18b4dd58576 0x205e0f5860e862f 0x29a273cc6ef1cf1) (w 0x23c2760c49b21ae 0x44945b64f258ba6 0x3d7a50fc14b143e 0x3492173c38505ce)))) (q (q (q (w 0x217410e8ab913aa 0x52c15990d1191e 0x52c320421d83d6 0x287462e83208c83) (w 0x114429a4b6d9076 0x31766868edc88a3 0x3262793cd0f103d 0x1fec286859101ae)) (q (w 0xe141ca9107194e 0x3a8c1e28fdf114e 0x35e39786091762 0x70e0e184af037d) (w 0x12be23480892165 0x164624484910b81 0x17060f283971159 0x1de23cfc79f204d))) (q (q (w 0x1e2c61e46ad8d5a 0x22b639e87a88ff7 0x370a16fc12705bd 0x30f638e81730bf6) (w 0x3ca61cb849d0c1d 0x194434b821b0d59 0x1f02356c71d0c9a 0xb72795c54b003e)) (q (w 0xb763c591890082 0x268a796c3d50f69 0x79479449a38ada 0xa0e1418cfa9e67) (w 0x39ea67dc5ef1bbd 0xabc7284e7b8922 0x254e2b289529e6b 0x305a79dc4710c31))))))) (q (q (q (q (q (q (w 0x4747aa4cf799ee 0x334c4b94f3d85de 0x334e0888f8092e7 0x2a5a60bcc17152d) (w 0x19944c643b7876e 0x35a46a480129e93 0x35a601583169a93 0x1ba437783411015)) (q (w 0x32ec60291b28683 0x27bc33289908dd3 0x29a41598df89e97 0xb445358c849bf3) (w 0x77461842d199d6 0x5dc6554c319106 0x3d4e48d8a9682ef 0xe7444886d91765))) (q (q (w 0x3d6630788a7155e 0x3d8633086651331 0x341a75ac0771d69 0x3dd675a8f6382ae) (w 0x204632c87871021 0x3d52787cf0f13cd 0x2cc609b83b51662 0x295a7bbc5f11cf5)) (q (w 0x1cbc5c44a57826a 0x3dfe08588329713 0x2a34191866d1881 0x3c440a590990736) (w 0x1f14422850b05c2 0x42c5258885111e 0x20ec3e290ca8cdb 0x303c60889030a1e)))) (q (q (q (w 0x2a3608582e10e92 0x262a620ccf31c3d 0x263c4c689830cda 0x11be2e9846e8cdb) (w 0xe2414a804f20cd 0x3fc08983c50736 0x1cbc6fd8fdf1d1e 0x142c2e9846f18a2)) (q (w 0xf167c68d06852b 0x352a237c5e31a01 0x48c0cf8dc30de2 0x38e46e245e382d6) (w 0x341c52b8f2f0dca 0x157c28a8d9b0bc6 0xda414782248bc7 0x6040ef83230642))) (q (q (w 0x5460148150844b 0x341a250c4a10d11 0x20c0c6868980ee 0x1c6c2f88fb298a3) (w 0x352e1ce8b7a9a03 0x2be27c0cf6113f9 0x23cc6834af98b5a 0x189a7c4ce7f2092)) (q (w 0x23345cf4f8f82d6 0x4c2f981d6919b 0x34404f84ed14d6 0x2bc7468e950192) (w 0x22ca746c17100e6 0x341c1798f510a3a 0x15b4479912119c6 0x8a44b148b382ce))))) (q (q (q (q (w 0x15c02a83309ea3 0x2be62b88af89f23 0x2a5a7c9d0f514d1 0xc42474dc19b82) (w 0x1b2e36584148063 0x32727caca51202d 0x316a2b3c78f0ace 0x316e5f688570db6)) (q (w 0x277a7cbc6db1cbd 0x2f9c2a54f9980b6 0x2f9e70e84bc8a97 0x3e767978efb1a0d) (w 0x3ec639885cd1455 0xd3c5cc81590329 0x2e667cb830282b3 0x283c36c8ea30231))) (q (q (w 0x1fcc747801f0302 0x229450e8bbd1162 0xc4208cc1eb0c12 0x26a45f64f979832) (w 0x44f436d82e317d6 0x26a633d83910606 0x349420a90f50d61 0x1f1455c88571206)) (q (w 0xe440f58837165e 0x3ed63dd8d2497db 0x1bca6e9c77b1ba5 0x315c80b8a0f009e) (w 0xfb48b0404f8ba6 0x2f665ec85348de7 0x315e0798f970b15 0x19ec50a8a251771)))) (q (q (q (w 0x8fe044823e9773 0x29525d7cbaf1125 0x2e565ca83cf02e6 0x3ca2573cae71419) (w 0x16145b64f979d5a 0xbbc09283149f73 0x3ef61b68a689f77 0x63416f806f0871)) (q (w 0xd6c43d853680df 0x13da16fc7010af6 0xd6e33d8a15144a 0x1c0428a85610a65) (w 0xc8c2cd830289ef 0x52c42188372132 0x3714228459b85c2 0x34946e84451801a))) (q (q (w 0x367420a825f1042 0x1fc455c88550602 0x210c41d8b2f144a 0x41c07b81eb107a) (w 0xe447884d9d8722 0x20841ea821c9b8b 0x8760f58f1d1a4a 0x1fc4512885d1b8d)) (q (w 0xb9a6e3c3950fda 0x355c3e442e787a2 0x429c00f8f1d14ce 0x22c442287f3030a) (w 0xb9c10e88a5143a 0x63a6e8c14b03d6 0x1a046fc4fc19ec6 0xae43a78dcb0cf6)))))) (q (q (q (q (q (w 0x2f8c0148b409bf3 0xb8478e8af71ebe 0xac0274af78722 0x294456687e10a4a) (w 0xae47b88fd143a 0x16140a780290f6d 0x410418083032392 0x21143e28bc50646)) (q (w 0x3e4a027c2e11e3a 0x142c0154f939902 0x4242015c5d30512 0x1340a94fc399b6) (w 0xc2c8578a4a82a7 0x25f44848391155e 0x3f162858f1d1ef2 0xb841908153063d))) (q (q (w 0xc7e7cc89d682a7 0x341a780c7031e01 0x3e660068013002e 0x5846d54fc78b66) (w 0x32948bb8c9e9f93 0xae0158cb0993f 0x2ee26eec5171bb9 0x289433d8de319a2)) (q (w 0x3adc74f8fc09773 0x3f063bd8e8299a3 0x29443db87671b15 0x80407d8855009a) (w 0x103c5c88f5f0406 0x7941c781170a02 0x1ddc710894a809b 0x45e4c789851316)))) (q (q (q (w 0x752280ca3d18b1 0x34da3b3c0b30806 0x67c3b388a31832 0x27c4514a3d8242) (w 0x303a5c8c767037e 0x3f9c5b74c59820a 0x2c625b7c4f509d2 0x466c4ce400d801a)) (q (w 0x265459089989633 0x4e401e900e9a6f 0x2c644c2403d9af2 0x32c13a80aa9633) (w 0x4c6d240ab81a2 0x9d62da8b1f0b4a 0x1b8e31988bb0dc5 0x2c7e21f8c9518f9))) (q (q (w 0xd544a58b311231 0x36009800c9663 0x261478e864f1331 0x22c43f8885d132a) (w 0x1cbc5ef464f8fe6 0x35e62b5898c992b 0x243c3a48ce70ec9 0x339e3978f1d1202)) (q (w 0xae415986c31cb9 0x36643078bc1092e 0x3c740f583d71aba 0x362e48488a710ae) (w 0x251a55bcab70c11 0xeee2df83bb14d6 0x3e624a3c1df1199 0x3e622d5c5ab0b7e))))) (q (q (q (q (w 0x207a2dfc5a70b72 0x43d436386cf051a 0x2cbc51288d91a82 0xa3633d883d1082) (w 0x1e1424a888d04e9 0x28dc30f4da58afa 0x2a5a51bc5e7186a 0x294c6cf435986b2)) (q (w 0xe5c44a4c35a1f2 0x43d425a8ec0912b 0x36045518ee51bb2 0x285434c8f1d0cf6) (w 0x243446c890b118a 0x2424512872f1902 0x2b5447d44b5a1f2 0x1c2e2d7870b1903))) (q (q (w 0xa761eb829d1f45 0x1b24436825f220d 0x236422290a11e0e 0x23fc7278a511172) (w 0x32c452e88f711fa 0x19ec34c90e50c46 0x1e742154e5d8e5e 0x64c73f8f748857)) (q (w 0x188c7494ec1952e 0x30de3c78c369dcb 0x3e8e28e816b0aa9 0x2f8a7e5c3d71a09) (w 0xb4a7e6c2e107ae 0x137471342d388b6 0x19ec63e8a5d11ee 0x297639786230d32)))) (q (q (q (w 0xa22713c72f1c9a 0x5ee397850b02f6 0x1a6435090f11f55 0x80439d46a187ae) (w 0x38627e9c2b90cfe 0x294446c8497198e 0x1a644178835120e 0x24441ed44978c46)) (q (w 0x336c0a9881b108a 0x3f7e28585249c33 0xb846cb8da51295 0x263c32e89910cf6) (w 0x12544468eb89fc3 0x3f844c584958f0a 0xf44796488d931e 0x32d638a8cb49e5b))) (q (q (w 0xcd419b83fd0475 0x3f8676a862505e6 0x1aa27f2c5bd1e5d 0x188430d84f50bbe) (w 0x39ea7f3cc750aca 0xfc29b4feb8e36 0x3fb639f85a70e0e 0xda46b182211695)) (q (w 0x3e8419282b30572 0x21143f98413081e 0x336489a432590be 0x1ddc51d83251222) (w 0x261c0f581731306 0x26140a08457132a 0x1a643c7898f0f22 0x19644c9878d1332)))))))) (q (q (q (q (q (q (q (w 0xc964ce877b133e 0xc9619281611259 0x3d823b0c761152d 0xed454b4b4b8d7a) (w 0x172c7438c6c99b3 0x259c7bf8bb11316 0x2dda7b0c99f0e5e 0x36027d0ca9705c2)) (q (w 0x115c4c886451186 0x2c3465a865d152e 0x26642be86591326 0x25c44964b0d9696) (w 0x14c8508b671212 0x264c0e981d1079e 0x252c5a589990cb2 0x24007898b0a16))) (q (q (w 0x24b42c5861280a7 0x252c029814102ba 0x184a029c98b0a16 0x2642309c50b020a) (w 0x2b1421589718cba 0x14c73681410c26 0x30e44cf8b0d131a 0x252c48c85970b2a)) (q (w 0x9d428186a9133a 0x186c30f84a50d46 0x266432c8993080a 0x1e742be8e691696) (w 0x32c44b840539316 0x267487c8909144a 0x17bc2f4899f18ce 0x19644c980530b96)))) (q (q (q (w 0x1aa2029cb4b1332 0x39a40298cf91132 0x2382029c79d0afa 0x178473d4597891a) (w 0x262a351c6590e22 0x9dc6bc857702f6 0x43e23cec6591326 0x1e744c748e19796)) (q (w 0x1e765a5899900a6 0x26746bc8577115d 0x1a7415e479d8f3a 0x3832367c6c70d9e) (w 0x26dc58d48af8b96 0x26de1fa878706c2 0x260c0ef814b0561 0x19647748c5d1296))) (q (q (w 0x1bdc1fa8bf10e22 0x172c61c89b7125a 0x14c4c78787115e 0xac64b3879d133e) (w 0xd241aa866d152d 0x26dc49682b1161b 0x259c2e588af1872 0x267c3c38053080a)) (q (w 0x267429f85230f3a 0x2c32158cbf100b6 0x9dc29f8523080a 0x14c5f8805b133a) (w 0xab40f48918915f 0x19b40a58a971d1e 0x263c20289671306 0xdfc21249b78a7e))))) (q (q (q (q (w 0x26dc4088a971efe 0xac413b83f5115e 0x14c02d850b133a 0x148c3ce899f0f0e) (w 0x35944ce42b197e2 0x34d43a28cea8f3b 0xac61588d789023 0x20463c388111b19)) (q (w 0x3e9a457c67b1519 0x1d2428688ff1a62 0x143429349b7981e 0x23844848d31155e) (w 0x26dc3408e1d21f2 0x207c3ef8829057a 0x1a6439790151042 0xc643368811133e))) (q (q (w 0x10144b38995130e 0x246429186591326 0xe241cd837f0216 0x263c5a589991efe) (w 0xbc4814481180a6 0x1c5c1a483ed1de2 0x3dfc1bf88111306 0xbc648c865912ce)) (q (w 0xed417683e71865 0x1e6c10982849023 0x87c51288470cf2 0x25bc12e809f1212) (w 0x33ac1e78a6b2142 0x252c1da84051de2 0x264c34c8967055a 0x1cbc5a589990cb2)))) (q (q (q (w 0xd543818b61133e 0x3a52109c2b1152e 0x108476c80af02e2 0x84c17683e71eaa) (w 0x5ec4c68b551306 0xd541da8b61133e 0x24641788a970e06 0x259c0ef81e91296)) (q (w 0x263c15886591326 0x5ee5a5899900a6 0x4a46778ec30c49 0x3adc68342138d56) (w 0x252c0f189191d3e 0x14c4c78f3d0426 0x47468342138562 0x24646688eb71d3e))) (q (q (w 0x84c1da894b03c6 0x84e1588053131e 0x341a178c2b119bd 0x3a040c7811b1d6a) (w 0x130c4a582f10562 0x10145628213152e 0x32920bdc17b125a 0x2246f442138f0e)) (q (w 0x261c52e897085e3 0x1aae32c8993132a 0x2a3c2e9879b8baa 0x84c4cf86990e5e) (w 0x266432c899312ce 0x5ec029898f1696 0x1cbc3cd8a8e8427 0x252c4cf8d270d32)))))) (q (q (q (q (q (w 0x2a5c38183b516c2 0xac432c89931efe 0x14c4c78b4b1332 0x31b21dac37f02f6) (w 0x1a643978a8f05e2 0xac432c8993133e 0x14c4c78b4b1332 0x304c0ca42f182f6)) (q (w 0x1e1c64f8089152e 0xdfc1da892d05e2 0x84e15889670426 0x1cbc80b8e4d0d55) (w 0x19644c9899f0d32 0x138c30788a514a2 0x263c0bd82131232 0xbc65a5899900a6))) (q (q (w 0x2d8437383f51965 0x84c17887870e22 0x3662109c2b11696 0x173c5348ce71572) (w 0x1cbc54790150baa 0x1cb445742f18d32 0x30444838d3515fa 0x19744c886230cf6)) (q (w 0xe6c1c482f1133e 0x2a5c336810b1efe 0xd2456283551306 0x261c291817b0426) (w 0x19644c98405132a 0x2d2c4cc8053131e 0x38b42dd8df682f7 0x259c51585cb1d0e)))) (q (q (q (w 0xbc633d89708427 0x1964109cf770426 0xd26388898b1332 0x3c2469286691451) (w 0xd244c6814b15f6 0x26644ca89871042 0x25c21a4c6591326 0x52c3b883b598fa)) (q (w 0x2632336c6591326 0x1a7410f866d0426 0x1c444c589990692 0xe241cd86591326) (w 0x3bba109c39d1296 0x34d461c898d0b96 0x84c39686d90693 0x2b145a58053131e))) (q (q (w 0xd5454b8787080a 0xac45ed898316c2 0x84e0bd898b0e02 0x1cb40298349131d) (w 0x260c2028ac50db2 0x262c3808b6117b6 0x36fa1a4c2b102f6 0x188c33d86330fc6)) (q (w 0x1974181899101ee 0x21143e289071172 0x137448188f711fa 0x84c1a48bb30e9a) (w 0x14c4c786591326 0x10145628b4b1332 0x2a5c5ed898305c2 0x262c3808b6106aa))))) (q (q (q (q (w 0x33a109c2b102f6 0x109c65d80b309f2 0x3421a4c0a1180a 0x3a1c0eb82d11026) (w 0x1aa42fe80b51f36 0x2f6c4b38efb0692 0x1c045b083610f0e 0xd2633783f50562)) (q (w 0x6de0ea82d1036d 0x1aa42fe80b51f36 0xfd433783490b76 0x77c0f4894b1232) (w 0x1e1c5b08ac50426 0x14c4c7840512ce 0x5ec4c587010562 0x6f60de84268427))) (q (q (w 0xb442e584b512e1 0x2cc405a8a97037a 0x264c4b389951232 0x267c5a589990cb2) (w 0xac457189830426 0x16ec35481ab0e02 0x6f60bd898b0b52 0x23844968f5718d9)) (q (w 0x19644c984e303d2 0x14c4c78b4b1332 0x267c0bd898b0e02 0x24d463c42d18426) (w 0x77c4968ac51d6e 0xac420281bd1296 0x5ec4c58053131e 0x38b20dec2d11232)))) (q (q (q (w 0x23842e58c6d08e2 0x266432c899309ae 0x1aa21a4c99f131e 0x16ec2d48c69016a) (w 0xd863c98a9686ab 0x252c0ef8ff5125a 0x33ac4848a2506aa 0xf3c1f38a6b2142)) (q (w 0xb4448c8349037a 0x263c32c899312ce 0x262c5a5899900a6 0x6f6109899f02f6) (w 0x3fd449689fb152d 0x4ac7b242d183be 0x23844968c6d02c2 0x19644c984e303d2))) (q (q (w 0x14c4c78b4b1332 0x267c0bd898b0562 0x438c4c643498426 0x24641aa84d706ee) (w 0x16ec2d486a90692 0x289455c82d11296 0x10748508909121e 0xf3c20d841914d6)) (q (w 0xac432c899312ce 0x2664029898f0e8e 0x267c0bd898b1696 0xed20dec1bd0426) (w 0x263480b8909144a 0x266432c89930d32 0x6da168c99f0e5e 0x2d416883770bf2))))))) (q (q (q (q (q (q (w 0x16a41a486a91232 0x263c5a589670b76 0x5ec4c5874700a6 0x3aca0dbc1bd0426) (w 0x2b1448c8eb7126a 0x252c0ef81e3125a 0x14c4c78405036e 0x6de0bd898b0562)) (q (w 0x24b4562812b17b1 0x28546e78990837b 0x10f480b89090cba 0x1a642548535131a) (w 0xb464cc86591326 0x315423b82af1649 0x262c22589910cf6 0x84c4cf869902f6))) (q (q (w 0x2d2c4cc86591326 0x6f40f48919087a 0x6dc3808efb080a 0x262c029898f0562) (w 0x2cd423f434982f6 0x142451f845700e6 0x347c299898d18da 0x4dc312834909ee)) (q (w 0x7a448c82d1026a 0x101477d81bd02f2 0x263c15886591326 0x1c045a5899900a6) (w 0x267c397817b1316 0x3a020dec1b70426 0x24d40c781951cde 0x24b456289191d6e)))) (q (q (q (w 0x6f44a581df03c6 0x14c4c78405036e 0x6de0bd898b0562 0x24b46838e351f41) (w 0x5cc0b0816b1306 0x389438a85151ece 0x252c54785cb18da 0x19644c98699131e)) (q (w 0x38b20dec99f0e5e 0x2a3c2e58c6d1bee 0x263c4b385bb0b52 0x1cbc32c89930d32) (w 0x84c0db81bd133e 0x14c158817b1316 0x1faa1a4cb4b1332 0x5c40c0898d1f2a))) (q (q (w 0x3a5459243558282 0x135c2718919015e 0x264c4b38c6d1522 0x263c5a589990cb2) (w 0xd547b4899f00a6 0x1cbc32c89930d32 0x1894095892d01e6 0x263c4cf82d1026a)) (q (w 0x6dc0de83491df6 0x2d2c4cc80530426 0xac40bd898b0e02 0x389c5298cb082f7) (w 0x6f60bd879c836f 0x1fcc48388b116ad 0x1022109c6990fd6 0x3df47d588a5063a))))) (q (q (q (q (w 0x3d32168c69909c6 0xd26220831d8406 0x387c2a984991bed 0x33cc3e482d10b96) (w 0x5040a381431dce 0x14fc1098c21030e 0xa7c72842d18216 0x2d428e84390d72)) (q (w 0x37dc2fc8e391a42 0xeec59a89670d52 0x24641de8bbf1d1a 0xb440ef81e91296) (w 0x42c0de899f0692 0x26644b38995130e 0x260c1708053131e 0x24b42c78a97120a))) (q (q (w 0x1bfc1588715191a 0x2d2c0bd899d0f22 0x19644c989910c46 0xb462d38596837b) (w 0x3dec1688e390d51 0x2d2c0de898b0a2a 0x1e4437f82b10e2a 0x6f632e817b133a)) (q (w 0x1bfc542844b0b2d 0x1cac3a9894a8693 0x21e4377837f077a 0xd24354844715aa) (w 0x263c5a584050b7e 0x24144c186ff00a6 0xac43c8858f152e 0x26740de8c67131a)))) (q (q (q (w 0x894181435582f6 0x3d3442287f30f8a 0x14cc655843d1222 0x52c31186f50e5a) (w 0x1974562899111f6 0xb8437f89950e56 0x266432c89930ba6 0x8964ce8a4301e6)) (q (w 0x1bb43778ef711f5 0x8964ce86ff044a 0x37fa1bbc6d9151d 0xed62e9814b03be) (w 0x2b14298847b0329 0x16f44a583b5125a 0x319c1aa8489044a 0x266434c858f152e))) (q (q (w 0x264c0de898d1696 0x263c48289830cb2 0x26743c882b100a6 0x3f6a1ddc40502f6) (w 0x41ec82d83e7998e 0x294446c83032182 0x229445587c5142a 0x24645c388b1114e)) (q (w 0x1dc232847f166a 0x26544c380f3126a 0x174c259849105c2 0x106473c8aca8833) (w 0xeec32e89910c46 0x16f44a583b5125a 0x26642028699044a 0x2a5c029898f1696)))))) (q (q (q (q (q (w 0x24144c187910b1e 0x319c32c89930562 0x5ec4ce81bd131a 0x2882112c3550912) (w 0xf3c0a5810303be 0x3b7c3488ac51296 0x8944cf871116c2 0x6f44c68c6706aa)) (q (w 0x24142c78983152e 0x5ec4ce86ff0f22 0x1014029898f0562 0x12942348e3e80a7) (w 0x14546f88533126a 0x23bc496417b888e 0x18120dec0f31606 0x37c2112c4d90ba2))) (q (q (w 0x2e02158c6f50e86 0x157c53a43558256 0x5ac61d43bb8b76 0x2a5a20cc3f50bf6) (w 0x17f4149441b969a 0x11c62fe896c8527 0x11de37386f50a71 0x3ae223dc0531335)) (q (w 0x12d630f86210bd6 0x3ae435485e10c35 0xea61d484b509de 0x12d610f82211e4d) (w 0x13be230856d1f91 0x154a2c7c4611f91 0x284c31a459782d6 0x272c312466d8cfe)))) (q (q (q (w 0x42c657467f92c2 0x1276756849c8d23 0x1fcc4588e370439 0x289a355c3d103d6) (w 0xf443348c23080e 0x138c89946b987aa 0x7c15286b91a62 0x3c2457d86ab030a)) (q (w 0x52c4c389951332 0x264a35cc98f03d6 0x1d2432c86bf14c6 0x289450e8d731336) (w 0x2642395c7ed0fd6 0x230c2bb8f3706b6 0x142c328898b1ad2 0x137489485090dba))) (q (q (w 0x3cc4c389951a62 0x434442683e28ca3 0x1a7434c86c30d7e 0x217c51288c70ca6) (w 0x214444d8893112e 0x19444cd43e39a62 0x12400282a507c6 0x43cc025872b0302)) (q (w 0x7ac4c389951a62 0x12e46889928093 0x3c2439581850092 0x426c81eb08b6) (w 0x1892000c04b0292 0x14547ae9087196e 0x14cc02a90848093 0x1aa476b84470092))))) (q (q (q (q (w 0x14542af8d750e36 0x317a024c55f1cae 0xf8e3a389851632 0xe44328c137152d) (w 0x194e4c287471632 0x141a35fc7851e01 0x267c4cc87a30d32 0x11747248da28a0f)) (q (w 0x264c4ca865d1322 0x18fc71b8bff0cb2 0x229c51288b110be 0x7ac30788ab11b2) (w 0x26644c58053130a 0x83a22ec99d0cc2 0x112403f80430422 0x353476c80a10c4a))) (q (q (w 0x11c00e87c8841f 0x6c40c0818701b2 0x11263f988050366 0x223c4818c1d1c8d) (w 0x252c58c858b0892 0x7ac0bc899d130e 0x16242ee46dd930a 0x1b742ac820e8e57)) (q (w 0x117426b84e31232 0x19844cc856b133e 0x262c029899d1816 0x83c0db8970841f) (w 0x19644c98995130e 0x267433089990a7e 0x260c0798bd2841f 0x5841c88ee11066)))) (q (q (q (w 0x1d7c3d28e61152e 0x14c4c286591326 0x11764ce89990c02 0x1eb42a980630a99) (w 0x1892031c1670b32 0x14740b0855919c6 0x3cc628454d949e 0xe4426188331296)) (q (w 0x293c28e854d15b2 0x261422e899f02c2 0x19842b5898b00a6 0x83e107892d133a) (w 0x1234300812b02f5 0x158438085151eba 0x2944580417b841e 0x213c39888f716ee))) (q (q (w 0x1b0c1288a690e9e 0x10541b682b30d8a 0x13640f58e3721fa 0x6c21b85cb0c16) (w 0xacc40f87d70132 0x43f467f841506da 0x6cc0d887bf10ae 0x38dc4a588031572)) (q (w 0x111c27b85bb18e6 0x12644b38995130e 0x14547ae865301e6 0x26140f585610e02) (w 0x17ec3bb425180a6 0x261420783cf1a5a 0x11a4024445d80a6 0x215452890f9133e))))))))) (q (q (q (q (q (q (q (q (w 0x3b6c21b85cb08ba 0x7ac1288a970272 0x3d74329817b125a 0x83c38085610a2a) (w 0x26744b386611332 0x14c4c286591326 0x5046228c6c8093 0x604621817b9306)) (q (w 0x21743f78ab911de 0x310a107c98d10b2 0x371c53488b10ba2 0xf440de8f090fe6) (w 0xa2c69689830296 0x83c2078415079e 0x3b6c496894b116e 0x3cc3298b03026e))) (q (q (w 0x14c4c28995130e 0x94654b8523131a 0x252c22ec5771701 0x12641288c4309ef) (w 0x260c38b84328a9b 0x3caa219c1410296 0x22943f98a1d177a 0x3c244ca854d1162)) (q (w 0x2a5c24c82510866 0x7ac32c89930e02 0x15364c68053130a 0x2c846858b2b1305) (w 0x1dcc3c189990d76 0x246c20783cf0ef2 0x261432c89951632 0x122422e871100a6)))) (q (q (q (w 0x26544c385d11046 0x7ac38084331e12 0x172c6368053130a 0x267424c82510a9a) (w 0x1666024898d152e 0x267424c825108b9 0x97469e460b8092 0x34dc1e785850f06)) (q (w 0x182c4a58b191f16 0x208c2cc83431306 0x172c63685d10e22 0x7ac2198f090a9a) (w 0x26144b38995130e 0x2a5c380898d00a6 0x267424c804904a2 0x26646688a5a8a9b))) (q (q (w 0x3b7420a87770f06 0x322468581e51b76 0x3afc29a85bb1296 0x3efc61689a50dde) (w 0x1e4c6518f5d067a 0x1534496857b15b2 0x148c02989850cb2 0x1241288a970e02)) (q (w 0x2e1a2a6c99d0932 0x1aec48c8c710b96 0x267c3c18cd11332 0xf2c76e89831ef2) (w 0x16ec4a58c891a16 0x30b43778ebf0a6a 0x328c7ae833d1f7e 0x24b42bd8ad90f26))))) (q (q (q (q (w 0x122402989850cb2 0x94454b8701131a 0x29444ce84990092 0x153442e8ab910aa) (w 0x3d43e08cd6867b 0x12644ca894b1632 0x7ac32c89931e12 0x26344ce8053130a)) (q (w 0x60400f845d0092 0x1fbc19e81eb0866 0x215c42c8a1d144a 0x2a5c128854d10aa) (w 0x12640298985133a 0xcf63808049131a 0x514848801d0f61 0x61c62181b30292))) (q (q (w 0x1fb445388030302 0xf2e08187bf18e6 0x1ac48c8b351649 0x29da2a6c9870f62) (w 0x135c06189190142 0xabc2a690910c1a 0x123424c8995130e 0x30e0338145008a)) (q (w 0x206a2ccc39111d1 0x1f14181826105c6 0xa2c061854d1162 0x166487e8415055e) (w 0x7ac1e5894b091a 0x126402989850722 0x5140228987132a 0xe443df87ec8187)))) (q (q (q (w 0x604061818684c3 0x4d4091862504c2 0xf2c4a5845d01e6 0x12644ca898703d6) (w 0x30e02989850722 0x17342e882631f79 0x398c0d981b10516 0x229c401840f082a)) (q (w 0xe443df8c7310ae 0x260c17084be84c7 0x2ad484887b10816 0x19644c98995130e) (w 0x26141c88dfb133e 0x1734751440b80a6 0x43420587c10e62 0x19644c9899501f6))) (q (q (w 0x142427b8053130a 0x12640798ca31eba 0x30c496857b0e02 0x252c095845c8817) (w 0x26544c3840b04c6 0x24b424c8053130a 0x1ba205c98d0186 0x11447ae8efb1d02)) (q (w 0x252c48c812b0b76 0x15ec20581e503da 0x1c0419e80c3125a 0x14c4c2899d12ce) (w 0x1244c6848d0912 0xcf67408b848187 0x19647f9846d1c7a 0x26140f689190912)))))) (q (q (q (q (q (w 0x5e413b804900a6 0x114633d889e8817 0x117654b8ad923a1 0x424417084bf19b5) (w 0x5040af8e8f1306 0x11b62858995130e 0xb840a684bf1f85 0x11b40c7414d8a16)) (q (w 0x20cc0a68983069e 0x261c22e83910986 0x12640298985132a 0x262c4ce86591326) (w 0x102c024898d0186 0xd3c68d8aa88817 0x11b466d8983008a 0xe442618833029a))) (q (q (w 0x19644c98995130e 0x102a0a6c053130a 0x139a205c17904ee 0x61440b80690002) (w 0x287444087f3114a 0x1ec42a488191136 0x3e43e085d12122 0x2fa47848e8f0212)) (q (w 0x7ac60587030866 0x26544c3840b125a 0x264c24c8053130a 0x262c4ce850b0cb2) (w 0x102e024898d0186 0x604519817b0c11 0x223c3f981eb1816 0x26145258aaf114e)))) (q (q (q (w 0x2a5a0bdc98d00a6 0x252c0a6845d8252 0x3ca443b85cb18da 0x26544c3866b1932) (w 0x2d4c480888f10be 0x142c4428a1d140a 0x2abc45386591326 0x263402989851496)) (q (w 0x11b6079817b125a 0x2a5c244c3911065 0x11b40f2894b0252 0x102c079817b125a) (w 0x126402480c31316 0x1260298985133a 0x252c58c81e51f2d 0x28142448a970252))) (q (q (w 0x217c50e88a71202 0x223c4428aaf16a6 0x26744c3850b1496 0x14c4c286591326) (w 0x127c0d940c381e6 0x31cc45388030c1e 0x252c0f282630f7e 0x262c58186530256)) (q (w 0x26744ca89870186 0x30e0798053130a 0x1aa2131c6611331 0x594205cf4f0be6) (w 0x262c28a89351ece 0x274c2c786a888db 0xf8c4c1448d8ade 0x252c0f28b9509cf))))) (q (q (q (q (w 0x3db227bc053130a 0x267c68086a90bee 0x2c64312816509ee 0x2a5c0968129023a) (w 0x1c542b7846d0912 0x26144ce80c3131a 0x30e079804900a6 0x340435485f71c65)) (q (w 0x12dc395412992ce 0x126c55788b10c12 0x60419c87ed0fe6 0x1d7c0948141198a) (w 0x26140f58995130e 0x139a094c53f00a6 0x11b60b881731db2 0x11ac76c8b1909ed))) (q (q (w 0x3b9c35485f90aa6 0x2a5c094899f08da 0x3cc024899d17fe 0x2614061892d03d6) (w 0x3892235c71500a6 0x102e28a87150816 0x3b6c4c18fcb152d 0x102c0a0817102e6)) (q (w 0x102e029898503d6 0x2ddc1e788c30d25 0x252c1708f5f0f7e 0x115c09a8983152e) (w 0x10dc0a081731db6 0x17ec7128f6f1c5a 0x3cc32c899312ce 0x1c544c2892d03d6)))) (q (q (q (w 0x102c4cf80530ca6 0x11ac4c58049125a 0x2a5a205c99d0186 0x193c0de443794aa) (w 0x295421489830f06 0x83c240840f079e 0x26140f58a9704a2 0x1c440298653131a)) (q (w 0x262c337894b0b0e 0x240a235c0f302f6 0x229c7998ce90892 0x1efc240844990ae) (w 0x19bc4a5846b0796 0x7ac4ca89870b0e 0x262c329898d130a 0x11ae02980f302f6))) (q (q (w 0xf2c3df84830891 0x2dcc4c143cb83d6 0x2e40eb83cf0802 0x252c09a81230c4a) (w 0x3cc4ca89870796 0x11262fe84b303d6 0x6f4327878306f5 0x29540ec89830352)) (q (w 0x2e4107840f079e 0x3b6c09284831296 0x112454b8251026e 0x11ac35484b30bfa) (w 0x194c4c6898503d6 0x14c079817b1316 0x127c12840b98e22 0x261c1e581b30c1e))))))) (q (q (q (q (q (q (w 0x26344c281eb132a 0x3cc0bd898b0ca6 0x22c43f687ff00a6 0x4dc240894b0fe6) (w 0x26141308a9704a2 0x14c079817b1316 0x6f66fd899e826f 0x4dc0c081410172)) (q (w 0x26340bd898b0ca6 0x14c4c281eb01e6 0x14fc6bc840a8173 0x2674061892d0172) (w 0x37244b840b98092 0x366413140c3914e 0x37dc6d540c38186 0x4de4b38ee70d52))) (q (q (w 0x83e26e8681144d 0x2672128c48d1259 0x7ac12840c38186 0x314a128c053130a) (w 0x1c0c1a182eb185a 0x1bd412342618f06 0x72c354437b9aea 0x259c36888a306f6)) (q (w 0x394c0df440b8bf6 0xefc18a86fb1aea 0x162c2058211014a 0x5c431286610252) (w 0x24b4605870302d6 0x4dc0298659091a 0x44d2052c7150ad6 0x2084653821f0312)))) (q (q (q (w 0x175462f8487072a 0x1ddc3978d5501ae 0x260c17380a5133e 0x261c09b814102e6) (w 0x261432c8993132a 0x15ac128871500a6 0x9444ce898b0186 0x1aa2052c0490172)) (q (w 0x4a62c980c38bf2 0x18946fb80e90a3d 0x259c7128f6f1c5a 0x7f409487010e2a) (w 0x2f842549013089a 0x2e40248659014a 0x19ec7088c7c814b 0x264c31186611332))) (q (q (w 0x260a094c72d0cb2 0x3a0476a892d11e2 0x4de2e5898d133e 0x62602989850bfa) (w 0x142448c81ed1d1d 0x5040c48a571fa2 0x172c4c68053130a 0x15dc26284c90e02)) (q (w 0x198422889988313 0x14c4c28fd11232 0x84632e89910aee 0x1cc33d889f1231) (w 0x146433086251332 0x14c4c2853908fe 0x19744c885770e02 0x17f41c881bc84a3))))) (q (q (q (q (w 0x1fcc0c28433152e 0x24b40f586091162 0x14c4c2806700ee 0x17f44cf41bd8b96) (w 0x230c4849113077f 0x198410d899906b6 0x1c042e581bd00ca 0x132432e899109a2)) (q (w 0x2a5a032c6591326 0x1bf474981bd85de 0x1c4433081291332 0x188c3808053130a) (w 0x25f2094c6591326 0x1ef44c18a970722 0x1894094899f168a 0x94421e852f00ca))) (q (q (w 0x26440fe81890422 0x19644ce85770cba 0x263405c8053130a 0x132430085c7014a) (w 0x1242c986a9098a 0x4a674c8ab480cb 0x15ec76189730329 0x259c0f5892d15b2)) (q (w 0x2a5c3808053130a 0x8463218eca8313 0xf453e85350df6 0x1c0456c857b05be) (w 0x84443d4251952e 0x14dc37d8535007a 0x2f341df403d8e02 0x1aa401e83431306)))) (q (q (q (w 0x14c4c285370a2e 0x94449686591326 0xf62bb8701152e 0x7ac1c885fd1ec1) (w 0x2ec2108c053130a 0x37e44cc42518e62 0x2aec4538a250cc2 0x26144ca89870c12)) (q (w 0xe442e5825100a6 0xb7e2598053130a 0x17f401a813700dd 0x7940f6894b1232) (w 0x1314108892d05be 0x145c28c86a909a2 0xf42bb85350a6e 0x26744b3870100ca))) (q (q (w 0x2e40248053130a 0x31e201ac0a5131a 0xa544c181ed069e 0x261c133899f1f8a) (w 0x26145ff892d132a 0x2ffc13b84c300a6 0x24b201ec053130a 0x202c0a0815f0232)) (q (w 0x3f144c187170686 0x1cbc3e38ea308b6 0x26144c38267133e 0x172c32c899300a6) (w 0x262c01e8a970e06 0x2e4024899d006a 0x46201ac0a5131a 0x32201ec54b08b6)))))) (q (q (q (q (q (w 0x1894737803b18ee 0xa9c29a867f05f2 0xd42bd8ff30312 0x7ac49681e51296) (w 0x14c4c281ed1232 0x3ac4064403b8172 0x27c0dc827303a2 0x1be59a8a8a80cb)) (q (w 0x1940df819f0c4a 0x252c7f98491013e 0xd405a803b03ca 0x7ac49680b90af6) (w 0x14c4c281ed1232 0x11c40378e808077 0x25f44cf803b0da2 0x2d424889670722))) (q (q (w 0x2674052898d1306 0x15ec0ac81e51296 0x24640f5892d0172 0xee029898503da) (w 0x2b640c78e9f1d01 0x2e42bd803b152e 0x7ac49681ed1232 0x3fca01dc053130a)) (q (w 0x7ac496862504ee 0x14c4c281ed1232 0xec2c882a700de 0xd43008491016a) (w 0x24640f2894b0172 0x26140f5892d03da 0xa6c064403b80a6 0x1e0c0e5406583aa)))) (q (q (q (w 0x3f144cf87110852 0xe9c12d898306e2 0x14c4c2865912ce 0x1b540e5406f9296) (w 0x20aa08cc7790852 0x260c6fc84bf1c2a 0x4641e78401081a 0x1d3463686db0e22)) (q (w 0x240450286051b96 0x215c41e8893114e 0x135c7ef8c1f16a6 0x9cc02180d3087a) (w 0x3fc037825d04f2 0x2cc60c8a970912 0x6fc2ca837f00ca 0x6c03d809b0382))) (q (q (w 0x264c4b38995130e 0x246402989850cb2 0x142c4a581a30b0e 0x160c0c64043931a) (w 0x10c7408089125a 0x24b40f689191316 0x26140f286a903d6 0x15ec6ee406580a6)) (q (w 0x1aa4032806f8e02 0x7ac4a5892d0076 0x14c4c2899d03ca 0xd405280b90092) (w 0x2f4021833c8077 0x10e037898b0356 0x1c4416d83cf0395 0x3f14330899f1332))))) (q (q (q (q (w 0x10c48c826d1306 0x6ac02989850cb2 0x10e4c6806f1316 0x19634284df144d) (w 0x10e0bc82770085 0x343c4228a1d214d 0x161445888a5030a 0x38dc6e8821d0d56)) (q (w 0x5ec131806f8296 0x267c173866f1316 0x26544c38bcd0296 0x19644c98053130a) (w 0x4664c68043125a 0x343463687430ef1 0x10cc62b8e8f07fa 0x302c381834305d6))) (q (q (w 0x14c4b3850b02f6 0x4de38b898d125a 0x4dc4c587011bb9 0x46602181191306) (w 0x97453384b5143d 0x1e0c3b98e43079e 0x1c443a1806f1332 0x260c18582e7133e)) (q (w 0x42407c87030866 0x262c0bd8c0b026e 0x10c49681190aee 0x259c4ca89870d52) (w 0x19644c98053130a 0x37444c14043931a 0x4664ca83cf0802 0x2f1c7f08f051321)))) (q (q (q (w 0x264c1a182eb1a5a 0x1ba09bc7030cb2 0x46409b898305ce 0x26144ca89871c6e) (w 0x14c60587030866 0x3a3c63682630e22 0x5ec60587030866 0x26342858053125a)) (q (w 0x2a6413b91d080df 0x94443b411982f2 0xe44107814d2122 0x19844cc8119152e) (w 0x14c4c28995130e 0x410c45341198966 0x31b439780d70c12 0x261c0378119133e))) (q (q (w 0x261432c8993132a 0xec021898d00a6 0x12405c80a5006a 0x2b6463c406f933a) (w 0x19ec8c9845f01af 0x197433089911332 0x229c4558a2511b2 0x15ec02989850c12)) (q (w 0xe4406b41199316 0x266433d820f113e 0x261432e86611322 0x35e4c5857b00a6) (w 0x6540c78c2b1d01 0x3d020a6ca9715b2 0x38dc4cc817b8f06 0x2bdc1e785850313)))))))) (q (q (q (q (q (q (w 0x35c2e690911046 0x26544c3811918da 0x12cc4c68053130a 0x15ec0a6826d1306) (w 0x6245d140d79316 0xf5408380f71b3a 0x2dcc1738a87079e 0x26544c3814b05c2)) (q (w 0x37ec4cf86591326 0x24b402989850722 0x124021806f01ae 0x2944c680b9006a) (w 0x26a208cc03b133a 0x3ec45f68e931ad2 0x19744c886230cf6 0x19644c98995130e))) (q (q (w 0x5ec4cc820f0966 0x267c08c89830802 0x14c4c283911bf6 0x10c03780d7125a) (w 0x263405c80350092 0x4664ce803b014a 0xd0c175823d026d 0x374209bc9670e2e)) (q (w 0x38dc09b89830d72 0x18040298985132a 0x1c0454b86591326 0x24b408c86bd1316) (w 0xec024804301ae 0x1bc05c899d006a 0x13ca09bc0a5131a 0xc5448c827104f6)))) (q (q (q (w 0x1b444c186f714ce 0x9843b78e1b079e 0x1c44357878302f6 0x26144b38995130e) (w 0x31b401e414d80a6 0x10cc09b8999029a 0x35c4968119152e 0x10c037898b0e02)) (q (w 0x1240298985130e 0x263401a86591326 0xec4ce80b9014a 0xf3c11b8776807b) (w 0x36ea021c053130a 0x267c636804315ce 0x3fd2021c053130a 0x267c63690f914a6))) (q (q (w 0x289417891928093 0x398a037c053130a 0x98c4c2806f114e 0x267401e894b00a6) (w 0x43407d8a9280df 0x3c440a083231036 0x260c61f82e107a2 0x1c042bd81590562)) (q (w 0x1c4471b86bd0c02 0x19644c9894b0092 0x103c14583cf107a 0x17346fc89030f8a) (w 0x261c4ca806f0ba2 0x215c20a8a5b131a 0xec01e8b1904c6 0x267405c80a5006a))))) (q (q (q (q (w 0xf2a01ac053130a 0x203484840498206 0x43433d8681040e 0x28943df87c32326) (w 0x262c024892d006a 0x38dc03785d10986 0x26344c28995130e 0x14c58c82631296)) (q (w 0x2674052803b007a 0x296c27185c0806b 0x262c2bd8cd11232 0x2152024c053130a) (w 0x2cec4118b411f72 0x17342e887c12122 0x9443e0812880df 0x38dc08780fd00de))) (q (q (w 0x1744791406f841e 0x149c64c866b111e 0x124285820f00de 0x2b640218bbb1306) (w 0x19644c98995130e 0x2a5c4c68053130a 0x22c46d4874e8087 0x6043f687f3144a)) (q (w 0x469c40499896 0x26544c3860f1b32 0x2f0a000c0f50202 0x10543a786810d82) (w 0x229c452885f144a 0x40407a80011162 0x24b42198f090092 0xd454b87030086)))) (q (q (q (w 0xf44a58b1904c6 0x2e4052898d0076 0x19644c9899d132a 0x18a000c053130a) (w 0x3b3c4c04035869e 0xf61a98a968077 0x51c0a1801d0f6d 0x2c840c081870366)) (q (w 0x77442f87f3100a 0x223c4818bfc8087 0xacc1b689968093 0x38dc0218c97081e) (w 0x77440281b110be 0x20140d94043872e 0x82454b40638092 0x2e617c82f680df))) (q (q (w 0x2a5a06bc30f152d 0x22a454b41018626 0x4665048a96821f 0x2a5a094c311152d) (w 0x4c454b41378686 0x53618a8a968263 0x2a5a0acc30d152d 0xbe409d417b9416)) (q (w 0x4ce0998a968277 0x2a5a090c121152d 0x49454b411d823a 0x4b60968a96824b) (w 0x2a5a09cc139152d 0x1c2454b41898e06 0x7063878a968373 0x2a5a103c351152d)))))) (q (q (q (w 0xbac54b4209841a 0x84617c83cc841b 0x2a5a10ec2f9078d 0xeb454b423785da) (w 0x98617c8364847b 0x2a5a136c3c3152d 0x299454b42718782 0x9de6018a9684e7)) (q (w 0x2a5a13cc695152d 0x2f5454b428b9016 0xac660c8a96854f 0x3b216fcb8d152d) (w 0xde454b40ed85f2 0xbb66778a9685d7 0x2a5a177cbbb152d 0x2eac54b42f1985a))) (w 0xc2e6648a9685ef 0x2a5a186cd11152d 0x215842a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138555176583265),(3,1805979735667294212),(6,981900731069595794),(8,163),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1261025489527685125),(21,314474553079768624538963320887),(23,761166616981053492),(24,7637681711578803675270),(26,616563660990074482533644697753),(27,990895282651873413),(29,9445872500154905600084),(30,106115288473652),(31,2787925302296982284059550938786404027631575174),(32,77378373727311666691154065),(33,71947021164987797618148173428207853588),(36,1945623764205535252),(37,1376358),(38,11601929382714265939000422430406207455094871834653),(39,8782545832198088765692615363829798),(40,459410047710519335),(41,16711688360),(44,999917878961578119),(45,16979255381),(47,1148524020133961863),(48,1117016417478754461),(49,37782068079683264107937804),(50,37782658542151550118395921),(55,95119098552372),(56,779215654804922503),(65,972863841443692677),(72,250089580634849888059726635013),(74,1153060607929049304),(75,92915846799445),(82,1135044009724805217),(83,936850438661218446),(84,14093884491596093177907),(85,62871669594184056575164548),(86,1216014784571498502),(91,837764099563708551),(92,837769598262722613),(97,1004422578101125288),(106,25388475337674377253666820),(107,9002857885867223318580),(109,1531270604228059155),(110,77078356174456123116920994),(112,8818516559115780128904),(113,4990076945549871644891738849583251),(117,1000352269977598010409147957277),(118,100067571884085),(119,116010960257179),(120,6936804533562567213203),(128,9002839868169239298100),(135,828757449729155124),(138,614073270296196918405652258838),(139,42207532650866908750585110443909169177),(140,9076653869361651695668),(142,84122639949876),(144,86321663205428),(146,117107988783156),(148,9002857885867223187508),(150,84122639835188),(152,117108257234996),(153,86321663090740),(155,136901614297140),(156,117107988668468),(157,5756068780064155664437),(159,1139534415212847257),(166,9002857882567748780084),(168,6936816843473492732752789715984390),(169,767548819398283230912360677397),(172,846777896022474804),(186,8523364153084907806882),(187,115465624213973144219402310),(189,6936804526965497307188),(196,16712114228),(204,11437553318590417379366),(205,42540427881791579919349884147113296024),(214,1117016417277452433),(219,2576175538829649066693219771400258),(220,16980549684),(221,8154397743111568760968),(222,12013690932),(224,16443416628),(225,923341288241315988),(229,631423777828923345248166854813),(237,4169459609949992132625),(248,30225580658762184805892100),(249,1148557009844174872),(250,1787984032748314628),(251,9408979025203170083004),(252,1107986675685154966),(253,2251609936497299083896645445173292),(254,15436906723),(258,1315079681447600132),(259,106115288604724),(260,92919806599220),(262,12282388532),(263,4612194978516762591264),(264,9298010295745312423989),(265,46691709497771323011076479373328007200),(266,8449437545956878884916),(267,1130522268155822230),(268,1153060607123431581),(270,7084401006900166230069),(273,1324087980348203014),(274,1585329197751656527),(275,307041168638461097597651427356),(277,8194407950801318875095517702299680),(278,215427259534881771005071794196),(282,12655038453846748413990),(283,12550823988),(284,105014636109975),(285,1035923583082487942),(286,103916399468596),(287,136901479833745),(288,9445854485753913090193),(289,8265100717857529208985),(291,1148555360443424943),(295,18611342099260499994968268333807779889),(296,4612122919274396745760),(300,107),(301,102266259734690),(304,7084382990302365024309),(305,16711483504),(306,1657386792661942317),(307,140202699489448),(309,1878069767647412269),(310,139100905775156),(311,1148557009844887648),(312,139100905906228),(313,16442687540),(314,123709890871453),(315,9002857885867558862900),(316,1121499673590530100),(319,918838238302544004),(320,1139547610023633080),(321,130302598029444),(324,38388006967742993730805780),(325,74357940746170611323273268),(326,1000349550337257283003001471029),(329,9408965512752537256086),(330,2576175536713696768907899732140064),(331,1139547060267884750),(333,105016045478050),(334,2576145825245948874594892160344089),(336,633901773380059439514267467926),(338,463918594066161671),(339,9334881264244320411700),(341,131957436235919),(342,9445602261634590720145),(344,851275997957562420),(354,74356059200793093166407842),(356,136354543165644),(359,113811265822856),(360,77380587606847829990662357),(361,172882219891467661308025227170367893020711),(365,508960088569397265),(366,5172623587974355446208614662160541),(367,1121496923536261172),(370,633901773896676373164203933905),(371,4611978784842451255318),(373,1148524020133707828),(374,846777894210412596),(375,140200014716980),(376,9002839868169843277876),(379,1139514621251829812),(383,148568824826192081376132628492),(387,4612068857384620294164),(389,614092010897349643391298748468),(390,9076626847213594787892),(395,262470492258846274375257702404),(398,30528992813381748808384517),(399,1139533865390080096),(402,77682671357171964398723196),(403,9445872500154704396441),(405,74357129229051205103542439),(408,855785096552431766),(412,3579028655863706599444),(415,9002835366219214913669),(416,7785350257353310781588),(419,633902378470275652120437309614),(420,633901773859764859622555058389),(422,101717107875892),(426,972894631258988697),(427,138550613057660),(428,136901614182452),(429,1878069771674361924),(432,9445854479155769581620),(433,136900540309652),(436,1396149423549374486),(437,7084410015749225414812),(439,11363577191111229612061),(441,999903583565996174),(442,999912927199961223),(443,4685968444013859725344),(445,9408947481861890367663),(446,77380587633854580723564701),(464,262462633392378466706752110620),(468,77380661380305078804193448),(469,1139516821147631763),(471,1000352269977598010409617891360),(472,1139514621251829917),(473,2031716),(474,38387453493357688700248089),(475,139101174472756),(477,968391031631618195),(482,123709487726724),(484,1135012671898681519),(489,34156213174251582665654304),(493,1720444884026351671),(496,14462814842529937571886),(497,58034638150142336042459168),(498,9224241334949502181530),(499,33615953909756782696645977944067175188302676811820),(501,38388006967746293205008432),(504,828748653367836805),(505,348491517940618170736226026941536013877432),(508,1148522920622260386),(516,15237582624166085640230),(523,19647258416744840498020384),(524,1148536115432759443),(525,9002857885867223064628),(527,37783101318059662709923844),(533,5050877122664404126937432707620965),(535,123625283051928447866822660),(536,6937188265686821825131012254384150),(538,887298196832829572),(539,1121500773102043188),(540,950348591616016516),(541,631425893781140035533712720034),(545,1459212463857246212),(546,108210888628097960200814670),(551,9445881516149313994914),(553,1139532766214004893),(554,1148557009912430780),(558,86321931657268),(559,13577312604388260847633),(567,1126023616599310493),(568,1148531717184864401),(571,1130522268021588116),(573,1581224),(579,15053020595190753755202),(580,562996687028002836),(581,923326993851793540),(583,932334193106534532),(585,279808000370424893023302664236),(586,9408960997608641962152),(587,51344007483018528566253314883191324734),(590,7708107968794697991290052766302240),(592,4132561619850535206916),(596,1121517267924459668),(598,77380661434360918514974908),(599,534855084076622375872529350801),(602,17614360242809067532637432951517421589),(604,1148554259522642124),(606,1000352270494138392211066626080),(607,3800421137435417001991),(608,140204377366732),(609,68725181423645),(615,1076479072627450006),(629,136355616866513),(631,14430101657),(637,9408956502255955804353),(640,21103786620222760761853058180589027350),(643,77682855991268429306069103),(655,74357940935342691024519315),(656,7261637493191042687327402715832418),(666,990910679573102740),(669,9003002016997143945364),(670,9261364524272049627284),(672,13208364209366274596947),(674,38386973832963681350492182),(675,1012719580079057849254460727304),(677,3579091736498079531030),(679,140204444491921),(681,999917878962077846),(683,9076770979995400216723),(684,140202229817479),(686,9076811516241478590662),(689,140202162692249),(691,1139547610023682263),(706,14905446628856175190060),(708,1531276106215890964),(709,756690509506453525),(711,118761685901465),(715,999917878962077843),(717,71116253667620108876413680918311673876),(718,1585329197751148561),(725,139103053660317),(735,139103053717710),(737,762659319474357768217977626628),(738,1135030266232471708),(740,37783433354953239218593817),(749,1116971878934913049),(750,311992929939422362203222278210),(753,122060220833949),(767,5152286701149666038388835004514439),(777,3210116290738384977937),(778,960734561463297070718536327172),(782,1022594089789506730268404990039),(786,92368775725188),(787,123709488226454),(788,1139527814586015897),(789,1918659562391637983241),(790,1148539963320803478),(795,881497936505247464562423439365),(797,1603340847749865477),(799,1589817399853654021),(800,11843201538727830822919),(802,1878069769794920477),(805,77078356084376432981581986),(807,5699951367879614256070743099367453),(808,117108525670452),(809,7859177758897701101629),(811,38385793119740276307787796),(815,2031845),(820,309519165997544756919495245870),(822,111234309995293603084910637),(823,140202431127709),(824,626470203840308021488094978217),(825,1148557009912447198),(826,38386973832963681350451225),(827,1148555905367113890),(836,84122438541444),(837,1148557009375371469),(839,9408979012007419863202),(840,6896712543703238274698768634085401),(848,95043005503197988831226887479019586316129837317980192),(849,9445881520549575532763),(852,119860593524904),(854,7261734054629727131314445433454662),(856,15089945617330784911409),(859,1974440),(863,77078208586990535132487833),(869,279807698323392388059114111008),(870,1148557009912176828),(871,7464679435843839591967668968980496),(872,140200551743650),(879,123709823844559),(881,36876222449883555029352498),(884,544751954929962656136533475464),(889,869295895434543239),(898,32039670540121858879045636),(901,5192923331761572848959509090705618),(902,1148555360443572417),(905,9445854496201421283481),(912,1040435979809628329),(914,127008694296791),(916,628950013370527898150555263133),(924,959367338091946117),(925,34156213174254881670037540),(940,5132063721736688662495436910100668),(942,1139547610023649464),(944,9408979020803176939572),(945,3689691126247949647876),(947,1148539962515472529),(954,1153061708313116862),(955,1144014372185055295),(975,1085491220020109505),(981,1751936540138848260),(983,1769950938648330244),(984,1787965337157812228),(985,3763487110841554223108),(986,1751958533056086060),(987,1823994134176776196),(988,3318039),(989,1842008532686258180),(991,1878069768117198868),(992,262474421489161483201370275844),(993,1878069768117198884),(994,3547445),(996,2435051291319650533380),(997,631405037375556232685008658455),(998,3252489),(999,3318025),(1000,115464222261428487545389103),(1004,81304430810679363213336642),(1005,3318031),(1006,3547409),(1007,1769972931565568044),(1008,1540282755446136851),(1010,2629943),(1011,1130504673687797908),(1012,1153060608666992819),(1015,3449113),(1016,3514649),(1017,3547417),(1018,77078356174462170833584300),(1021,1148541614736023735),(1025,3514653),(1026,3547421),(1027,3318049),(1030,3252517),(1031,3350821),(1032,1126006022265544861),(1036,14499618272979467206722),(1037,1783483730447679532),(1038,14794766178158820032578),(1039,1819512527466643500),(1040,1842030525603495980),(1041,14942340130748496445506),(1042,1878068121400131634),(1048,18135842874288826065534996),(1049,562996686692458516),(1052,21104029996757999467943174895263260718),(1053,3383607),(1055,3449143),(1058,3547447),(1061,3350845),(1065,815235655193903188),(1071,3547457),(1072,3252549),(1073,67102135271651103778979985),(1074,3252551),(1075,4685968444562810036279),(1078,3318087),(1079,1139511872942481555),(1080,1139527816062607517),(1081,1896082519909613618),(1082,11437661439067005837365),(1083,14610298737421724516418),(1084,77380587498748243787415740),(1085,950360688592978068),(1086,684627416702812184),(1087,277330608654923736974124138512),(1089,10330469431197724491796),(1091,2793793),(1092,9150521906048984481808),(1094,42374193220476379182647484059966955573),(1096,1531270608053510173),(1098,1711437685778292765),(1100,1153045214162231501),(1102,1008886589873487968),(1103,508966138030858257),(1104,657604719426961424),(1105,9408654724793481052317),(1110,77682892880257378365997248),(1113,118209849516185),(1115,702645111263600673),(1116,3449189),(1117,3481957),(1118,3468379716618840866835),(1119,37783101291044111051563044),(1120,309521886228302928163606331430),(1122,3449191),(1123,3481959),(1126,58492928527080002236423593118987919380),(1127,67132261031769992436841700808414363654),(1131,34156213174254881468710950),(1132,3481969),(1133,9335065928322052685958),(1134,202866405654608),(1136,38388006967746292936851536),(1137,51177427936563469212387987540404125700),(1138,604183654732200676539210301577),(1139,136354073264332),(1141,37782068102212808392048669),(1142,1139532216055480488),(1143,84628386433217747979804692),(1144,38388006882169101775986713),(1145,118209849270407),(1146,9445881522747256512685),(1148,29319919505397767626555414),(1149,633901773896676373164203933900),(1155,3383655),(1162,702640713217089569),(1163,9335174029560744943764),(1172,1148557007093506231),(1173,11806425167262682431505),(1175,262466260059102798556430442500),(1176,38388006841633956350369812),(1177,136349710737540),(1178,959359089875525766),(1184,633901772974222062692798234648),(1186,14056991010046415265854),(1187,58492928527080002236423593118786592788),(1188,55617266207344130883035289),(1190,2150175607069896720337864199553028),(1191,455613017328971942353361403920),(1192,65289632094028340084744325),(1193,68010268689594547740885149),(1200,8117526762517462917253),(1201,1103486374659940518),(1202,68007870329103000978653317),(1204,9076757451603191283865),(1205,968375085894385718),(1206,999912929481638033),(1207,38387896273771049448300582),(1208,16711483492),(1211,631425893449098665299034153170),(1212,828762948495523990),(1215,1013423728363749521),(1220,7637807827212045525128),(1232,101717107744820),(1233,968358041651511348),(1235,9298276022417515315250),(1237,1139547059999383758),(1241,9297978754048064987190),(1242,1000352270494138392211066683424),(1246,14905446628856040898589),(1248,633902378396380561943999946914),(1250,14905446626656480772125),(1251,9445881522749001294017),(1252,9445881501854723408034),(1253,990909028627619987),(1254,9150544413602230616196),(1256,136349240836228),(1258,8296300305348318085153005750108166),(1260,96725429056282854917668884),(1269,3579091735399373602836),(1275,1400689311288639550),(1276,138546787311701),(1281,141295700901952),(1282,12618036870511105556559),(1283,626473226892776360596723966005),(1286,1720444885033271358),(1287,1540282755446382614),(1288,231),(1290,3416421),(1291,34156213174253781957345348),(1292,11363577188362450542617),(1293,9408812373322977894598),(1294,3383639),(1296,18740379584583234373206036),(1297,25691961310803128658108438),(1298,3416445),(1299,4612172460518827065376),(1301,4612235516962065334304),(1302,37783433323428041827393568),(1303,38387564029689350561570836),(1304,131401304367238),(1306,9445872508401511735444),(1307,633902378470248625024779616471),(1308,1148555358832615535),(1309,13245334262553636167702),(1310,77077212170041940461641873),(1312,28317776302989068642130713966038496449290116964356),(1313,77380587588822435559547028),(1314,1396149973036736534),(1315,1148557009912430812),(1316,9445881522748330311893),(1317,186922815889428),(1318,9408852906269715611798),(1320,3383679),(1321,3137917),(1324,972894631594729605),(1325,756683909819277361),(1327,11363487112521276694553),(1328,12416393280),(1329,15237506057473787895815),(1331,20771337609743961784390301034488209425),(1332,262470492037476332793191841836),(1333,106115691282594),(1334,1612349146651205702),(1335,14563876948),(1336,14563311640),(1337,14563876960),(1339,936828446482432135),(1340,1245208),(1341,11363649242107862032389),(1343,1153045214162247888),(1344,423386199433068564),(1345,2531613),(1347,18135916674775919785852948),(1348,1603389776487833701),(1351,4686022494356415168544),(1352,314473646385412920766806753312),(1354,9150269676428479438901),(1355,1474612),(1357,14228463700),(1358,1736788),(1359,3449141),(1360,29319661129369800717606937),(1361,38387896273771052065546287),(1362,950363987329343654),(1363,13577312605487772336145),(1364,1148519072331514006),(1365,1490998),(1366,1148519072331612310),(1367,3416405),(1368,2892117),(1369,15200626083974212878353),(1370,3579091736498885148704),(1371,4685968444013859553312),(1372,3514721),(1373,3579091724402780667936),(1374,1153058408100192409),(1375,155039394127890),(1376,968380035106267314),(1377,1040449725516931225),(1379,1720444885033402462),(1380,1391681011582509109),(1382,3449173),(1383,210474592166844174227206209548),(1384,76169411036720840517574803),(1385,115465033918161135642271766),(1386,1139529467276443853),(1387,1720444885033402430),(1388,12416393268),(1389,1153060607929000143),(1390,999917878961684615),(1391,15237582613718174720022),(1392,6641530511650326749316),(1394,1835104),(1396,9335183028513058496708),(1397,38387453479834795660148768),(1398,38387896273750158727315488),(1399,255044968012293734397450125334),(1400,14093884491596093440062),(1401,1112492474403037332),(1402,119307481849884),(1404,123709353992340),(1405,34155954870289456265691158),(1406,13208377720165357772847),(1407,11363577185613537116185),(1410,1724940787072729168),(1411,1116976830227316788),(1412,38385793097219529056239648),(1413,16980549716),(1415,7932928714643804070023),(1416,1153058408301519029),(1417,9002857885867424587923),(1418,959370087072440467),(1419,968383332164452484),(1420,1135012670489198653),(1421,1153061705292906672),(1422,1117016417478811854),(1423,37783433377473435775156301),(1424,1000352269977598010409483690016),(1425,1148541612990840974),(1427,13208377720165559361615),(1428,9335025395928627650708),(1430,105015844151461),(1431,3416373),(1433,1121498023316365366),(1434,119860794556561),(1435,14093884491596093415511),(1436,2793781),(1437,435580207154399965940830382033066233430045),(1438,14563876950),(1439,7932928714644005372054),(1440,14647106643980540108804),(1441,1108004270019068039),(1442,117110270566547),(1443,7748456756011550802067),(1444,8194355942810861777645007886712854),(1447,4686036006804967432272),(1448,9003002016999425859732),(1449,3514709),(1451,3992312529213392841441051100831297191230849056),(1452,123709488152729),(1453,3568273057008844520987282489614878585668354080),(1454,950360688727212182),(1455,3925366735148544090211014647609288722236047389),(1457,1013428677709635717),(1458,38387564232372776082063408),(1460,38388006967746293205024816),(1461,15089733919008555704326),(1462,15237402456538739040278),(1463,8302016733900568805522),(1464,1148541614467260563),(1466,3121461),(1468,3121509),(1469,169882936098876),(1470,1711436585461653564),(1471,59244043621148172366184581),(1473,1445688469291941908),(1475,12987016787982039621649),(1476,4686036004055584063548),(1477,3121463),(1479,1855518784765788192),(1480,5172564151134810639860319990743185),(1481,3121473),(1483,2150098845719558013830939430526982),(1484,940927521757171778295085572116),(1485,102770058244431842166153236),(1486,3449175),(1487,6896712543703828602035422833614868),(1488,9445881522749001547998),(1489,3456759802611396243640586916833859183545827332),(1490,38387896201690914952200230),(1491,12618036868861837647879),(1492,8449437548707872874653),(1494,4612235516962065334352),(1495,188574633771068),(1496,4612235510914549776416),(1497,4612235510913610252320),(1498,1387141674270367780),(1499,1878069771338817572),(1500,1878069771674361916),(1502,1540282755445891091),(1503,139102919516317),(1504,11806488200064608370720),(1506,1396149973036736550),(1508,33853833920188962826453008),(1510,38387195238940657437827097),(1511,3514711),(1512,8523224525002509697087),(1515,3579091724402914983968),(1518,1540282755446382662),(1519,4612235510912603635741),(1521,19647332235247982129446932),(1522,1531271707766464537),(1523,435582533445409076593525453312685498605600),(1524,3136315805293932101652),(1525,37783433354935644885319712),(1527,959367885968556165),(1529,14020088513050473668653),(1530,999917878962077879),(1531,9445602261634255175837),(1532,1103503968993730758),(1533,4612235505416387600413),(1534,14021056788617746677780),(1535,562996687028002841),(1536,1711436586065436741),(1539,139104865665236),(1540,9076766459352336187455),(1542,4686035991410395021332),(1543,4612235516961259929620),(1544,1855551773201834004),(1546,12545173125540996358164),(1547,869298643609600052),(1549,176480005750844),(1551,1878069769795043388),(1552,10330559516384881221654),(1553,4169450602749797728288),(1554,1103486374928408733),(1555,1112493574183149725),(1556,77380661308229890432319645),(1559,11363577184513824161817),(1560,19647332181191590783664148),(1562,38388006967746293205286972),(1563,9335174021314206458072),(1566,140202162692279),(1567,631424986976148929156377723030),(1568,21103644608692608973194863281422131204),(1569,1585320401456832537),(1571,1117016417277452494),(1572,19647258394216945212899336),(1574,1108009217821393103),(1575,1261089811427696662),(1580,37783433354946641343520793),(1581,6510963000425403027725480324497428),(1582,609138741132487128346504085672),(1583,4686035980413802307616),(1584,1878069772278440037),(1585,1148555359906676919),(1586,10330415389651463372805),(1587,139102583947432),(1589,14093884496541143916583),(1590,1144031964371361887),(1591,75566940623001156706558099),(1593,1927609364018274324),(1594,140752589611215),(1597,71939609662750368669941926),(1598,1711436586065731685),(1599,123709488275639),(1600,42540427933790804778689811469167141074),(1601,1013411082570768532),(1602,999903583431532686),(1603,1148557009174143191),(1605,38388006967749042118574128),(1607,19647332212727234408218646),(1608,123709823836368),(1609,990910679572709445),(1610,4686035998006323953693),(1612,3579091735399373209620),(1613,15385071001762416197637),(1614,9445872500154771898583),(1615,77380661164109754352812177),(1616,1531271707766267929),(1620,936845491261546632),(1621,14093884496544566927454),(1622,13245334269153927553118),(1623,6896712543703238274698767224741908),(1624,1711437685778686053),(1628,1117010917370028164),(1629,869298643609600157),(1630,999917878962077875),(1631,465527215438950560121555613528082893783062),(1632,31133455808773399570071559),(1633,3456787025699210412184038061023333265229160470),(1634,3136252754899148914708),(1635,13577312605488041173069),(1637,633901773785977887723682726069),(1638,77078356174462170967818414),(1639,38388006967746293205008422),(1640,7969822201690033651857),(1641,11363757346091440709661),(1642,1013431976446238877),(1644,106115556941876),(1646,9445746396066469306525),(1647,972878685119127685),(1648,609124836788429574634028155030),(1649,972878684850667653),(1650,136898996650116),(1652,1585320400316006417),(1653,869296994543485073),(1654,9408708773487305965734),(1656,186926976639058),(1657,14647012062339038109700),(1658,4612235519711582486576),(1659,636364051456599914313369657480),(1660,1153045214363582677),(1661,1148541614333493405),(1662,8302021240249378193558),(1663,11806425149670160539665),(1664,1148538315999994006),(1665,123709823836305),(1666,37781330218940160975044630),(1667,9798992004),(1668,2576128482599459764189059174686726),(1669,1135012671898640540),(1671,14942245541958624911366),(1673,626473526762809314453939830934),(1674,1612349146651205670),(1675,8523251547150365401238),(1676,547233879157993619320214716549),(1678,59485184138905808780496886024922054700),(1681,77078356174451172697350306),(1682,1010265461698437987236072407072),(1684,792725353370058887),(1685,1711436585461653587),(1686,1121500773102297223),(1687,38387564200851427920691238),(1688,123314603042287727034376258),(1689,1139516821281816738),(1692,58488181990140950046975194948603789316),(1693,972878686863958164),(1695,9298194926832661831741),(1696,114859316620751259287593005),(1697,9408961008054606405816),(1698,77380661402821424854696098),(1699,1013423726082072711),(1700,74357239914028594649202823),(1701,1391681012521934877),(1702,118209647976595),(1703,1116998822943662096),(1704,25994340335139282386731012),(1705,4686035998008270110752),(1706,572010485097414688),(1707,1396163717401862163),(1708,1396149973036507155),(1709,1117010918041362486),(1710,1585336894333083680),(1711,633902378470248625024578281678),(1712,1080994217999442092),(1713,307041168527758110209454997532),(1714,140204712845505),(1715,1026918033095172228),(1716,262470492258846274375257702421),(1717,1139531666433941652),(1718,990910129817165981),(1719,73752592536779443454517405),(1720,9335025395928627847325),(1722,1148536666665402575),(1723,9408979024651468054709),(1724,136903761657942),(1725,136354408882380),(1726,1139547059596730551),(1727,14942159953224739758086),(1728,13208440776058035019846),(1729,14094708658021262041135),(1730,936845489248239749),(1731,936845490053587077),(1732,9408979023552426025150),(1733,1030004500249650748741904687129),(1735,932341889620869256),(1736,6789217056979600720008),(1737,6494033123002691993736),(1738,14499438108649850052614),(1739,37782916742518788984291357),(1740,1585329197751574560),(1741,122060287959175),(1743,14020097521898996146236),(1744,108210667235642776568061984),(1746,140204444491933),(1747,11806479192864682352657),(1750,208915598377019),(1751,208915598368797),(1752,9150521906049991196817),(1753,136353871487108),(1754,123709689569486),(1755,841831266974903526344485814276),(1756,114358941220999),(1757,11806353092076257116189),(1758,1040453574210543826),(1760,959372835784204340),(1761,1108007568553975958),(1762,11363757335096324431892),(1764,1878069770868924493),(1766,1711436585461194781),(1767,13134644792563942072388),(1769,1148557009912258743),(1770,11806479219254303629329),(1771,1459212464192790532),(1772,1603340847884836932),(1773,9076811514592278274198),(1774,9002997515050206601364),(1775,1013431976244936861),(1776,115465402853049207104331808),(1777,15385147566807593812028),(1778,968378385771675814),(1779,990910679572979859),(1780,972895729361297544),(1781,972895727079120967),(1782,4686035980413466574877),(1783,1720444884026376251),(1784,5111771402567281864138860839272596),(1785,125908847091925),(1786,77078356138423477673042082),(1787,981902929958592674),(1790,1148557009375109293),(1792,972895731106373767),(1793,19647332235236435579551764),(1794,1139547059999326365),(1795,37176867309135595300978710),(1796,9150557956290641444996),(1797,1950076232515371016),(1799,309517653216830649460676886550),(1801,4612235513113841639501),(1802,11437445232199360462895),(1803,38388006967746293205090369),(1804,95042731471617848091569129998354697651034539937669126),(1806,122408425186410819356295234),(1807,119688342092277903713206338),(1808,38386973864499874327928857),(1809,20937633108370245921905885530626293826),(1812,1148536114828992693),(1813,999919526551462030),(1815,7969952807728763314312),(1816,15237582624166085443646),(1818,118211795656837),(1819,563012080190726176),(1820,1108004270019068111),(1821,1080995317645164735),(1824,936845491261546636),(1826,64382089111547529435299997),(1829,9076798002693817385110),(1831,1612345298024800335),(1832,936845489248256133),(1833,927853683961716870),(1834,950348592085876873),(1836,1531279404347629573),(1837,7969952820925654171781),(1838,314474553079791145836574588993),(1839,14020088513050138124341),(1840,1153058408234393753),(1842,968375087236694163),(1843,1153045214564909263),(1845,4686036006805302992976),(1848,8301994186211859808392),(1849,38388006967746293205024828),(1850,972878684850651281),(1851,936845489248239751),(1853,77380661402831324217852123),(1854,972878685857325108),(1855,972878686729740421),(1857,633902378470275654318923940002),(1858,1139547610023387289),(1860,1589817401732931613),(1861,38387564223370526038982704),(1863,3579091736498884837398),(1864,1540298698834763798),(1867,4686035996356855111709),(1869,37782510954692559136620573),(1870,1148557009173881015),(1872,855780146803818641),(1873,4612235510914549817373),(1874,1459212463857246217),(1875,65289927250955564112724121),(1876,1013430323218923662),(1877,99516339626118),(1878,208915598630972),(1879,4949442797770842810075605229568135),(1882,118759605084295),(1883,972878684850626695),(1884,1013431426489106600),(1885,202866405539872),(1886,131957302001805),(1888,972878684850552884),(1890,4538335942979289874454),(1891,37782510954693659118010390),(1892,1148550409084141744),(1894,544756488549360163585615036552),(1895,140752589545625),(1896,756691059329900678),(1897,788221753742688392),(1898,100616589467780),(1902,609136019573626447386241253544),(1903,1148557007496159389),(1904,38388006967746290789048373),(1905,8265136760400524206236),(1906,37783101291044111588532277),(1909,1148557009912316094),(1910,5172640920948294292569191284785314),(1912,58337681405932864185581713),(1913,29319919505398866802827289),(1914,8117414164280441520273),(1916,314473646274561299195126587417),(1917,9003002018649833971859),(1918,1035925232349929606),(1919,1884262),(1921,16913473660),(1923,1603340847884836900),(1924,436899197472735254),(1925,1153045214564909261),(1926,1153054010859307223),(1927,138552828133500),(1928,1387141674270367764),(1929,9003002018649834406021),(1930,96718751551107551914565649),(1931,3579051193653321211926),(1932,1585320400517308441),(1933,10330613566177009647636),(1934,67),(1935,1531270607113789465),(1936,125909182669013),(1938,38388006895679900658098201),(1942,14352044306644888641580),(1943,990910679572783237),(1944,1013431976714764433),(1945,63145470000283397004500115044417675293),(1946,936828446616625201),(1948,11363577188362316300317),(1949,1013431976714764487),(1951,1153061708313141438),(1953,9335178530960543547549),(1954,1148557009912266936),(1955,1116979029519540358),(1956,16711860310),(1957,1867876),(1959,9076770979996205965462),(1960,9039760381214232797353),(1961,77078282130749906077515828),(1964,37782510914157413711216669),(1965,1445702214193750041),(1967,19647332235249081641074710),(1969,84122774061188),(1973,1080994217999245484),(1974,8191327264457945718919),(1976,9076798001593970114695),(1977,633902378359595187678180262094),(1978,972878684850675844),(1979,77380661402831324217827543),(1980,115457101809195093984813111),(1981,139102651064525),(1982,12987016787982039588881),(1983,562996686692458521),(1984,1966192),(1985,118761685901447),(1986,9002857884217955917972),(1987,1130525566757953671),(1988,972895729361526937),(1990,15101255815),(1991,123709488226451),(1992,855785096552194183),(1993,4237311749177297981555786200275051154778791982),(1996,14631420108),(1997,1153061706366836926),(1998,9003002018649833971846),(1999,11437553318590417354774),(2001,1108007568621101203),(2002,1153058410180829368),(2004,16644120592),(2005,38387453493361538668937248),(2006,4949472509237705193106983221379220),(2007,8892253978219175354504),(2008,4612172460519565484064),(2009,9076798003793396162710),(2010,58488323989294119036182413722093928452),(2011,972878686863958151),(2013,9002970478057132163219),(2016,631425893781221133864861925538),(2018,314474552489409757186928074780),(2019,1139534415615705294),(2022,38385793119740276307656724),(2023,11806479192865823432736),(2024,7969952820925654245509),(2025,34156213151735781605679149),(2026,15237433991081509568537),(2027,855785096552456327),(2028,8523251547150365376678),(2029,2576128490155799620174094440783916),(2030,4686036004055785652256),(2031,186922815889476),(2032,74357424237336548663672964),(2033,959366236768223379),(2034,1139529467276009605),(2035,1153045214430683304),(2036,15237433991081979469849),(2037,77380661375804228358594775),(2038,5131999341297973902823682334802054),(2042,1711437685778194461),(2043,828746454143238289),(2052,828762948495548566),(2053,959382181498790021),(2058,4686022490505305563183),(2074,75566940623003356736667826),(2078,13134590742771008118852),(2084,7969961814929628668051),(2088,1657386790648406055),(2091,1711436586065338413),(2097,140204712927415),(2101,210469454010749894714980565017),(2103,15237573608719084118071),(2104,32038674285319895036256262),(2107,76472675441733133644497041),(2111,262470492037476332790507159556),(2117,9076622342514455814294),(2118,864795044384989340),(2120,119687567288493311217205314),(2121,11363577191111095369757),(2122,120960574496901),(2124,11437373172956055117849),(2126,972878684850643080),(2128,14093884498193834369086),(2130,7969952807728494739589),(2134,7969961814929762885768),(2139,972878686863958152),(2143,1315079681447600149),(2144,1603336999258267693),(2146,101552757571491348361781273),(2148,15089914069593136472110),(2152,11806353092076257017881),(2154,32038674276312695781498884),(2155,208915598770267),(2156,1112492474403037348),(2159,38387453493357689371549721),(2161,1585336894333050960),(2162,108505778346419773397311553),(2164,1013430876867567824),(2166,1720444884026400827),(2167,6896232216620433909786073026838532),(2169,15089828501747556081668),(2170,1711436585125765173),(2171,9076653868811761819798),(2172,14093884498193834369118),(2174,96718677692073663508422681),(2176,936845489248206861),(2179,14905541226988472623148),(2184,1612356293946564646),(2197,8486502177488550289558),(2202,14093884496544365289527),(2209,15237452002731642806327),(2216,1148522920622260288),(2218,1148557008100139191),(2221,1107989974287311011),(2240,9445881505702410117273),(2242,981897979001675909),(2249,1711436585125814325),(2252,14905446628856040955950),(2258,1603338098971279396),(2259,8855513642150263242902),(2260,13134644792563807584292),(2267,1013431976714248337),(2270,105015642783906),(2274,6678405983748827086872),(2275,1932095923027591238),(2276,11363649248705133297709),(2277,11806425149670295044143),(2287,1013411083510292615),(2289,1008906931979452512),(2290,15089819494548301324294),(2299,136351724003460),(2301,1116978479696093205),(2302,9187491959788853706900),(2303,5192928284428645734132113135296674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a187cd5b152d 0x353454b43119ae2 0xc566658a968627 0x2a5a19ec8e5152d) (w 0x37f454b43439aee 0xd4e52c8a9686a3 0x2a5a1b2ce45152d 0x34b454b42ad855a)) (q (w 0xde621d8a9686e3 0x2a5a1d3cd23152d 0x38a454b43ad9cfe 0xf066b68a96877f) (w 0x2a5a1e1cba9152d 0x214c54b43c79cc2 0xf367d68a968797 0x2a5a1e4c2f90791))) (q (q (w 0x38d454b440b9fc6 0x10a68058a96881b 0x2a5a121c243152d 0x86454b4433a092) (w 0x10ee39c8a968433 0x2a5a224d0d9152d 0xbe48464451a116 0x11b687b8a9688d7)) (q (w 0x2a5a240cd13152d 0x37d454b448d9a2e 0xb161628a968923 0x2a5a264d1c5152d) (w 0x3c454b44d19146 0x139e5798a9681e3 0x2a5a279c949152d 0x21c454b44f79626)))) (q (q (q (w 0x37606e8a968a5f 0xdaa2a6c86f152d 0x3e1454b436b85f2 0x160e3908a968af7) (w 0x2a5a0cdc2f90335 0x2c4454b45878ce2 0x165617c8ae08b23 0x2a5a2cccd91152d)) (q (w 0x2c5454b45c19bce 0x17e02f8a968b8f 0x3aba2fec2f9134d 0x25a454b42f985f2) (w 0x190e5bf8a968c17 0x2a5a335ceab152d 0xd5c54b4671967e 0x19fe3f38a9686af))) (q (q (w 0x2a5a349c87b152d 0x1ca454b433f867e 0x1aae7c48a968d2b 0x2a5a35cccf7152d) (w 0x3eec54b43418682 0x1b0e64f8a968d77 0x2a5a362ccd1152d 0x2e4454b46d5947a)) (q (w 0x1c0e6b78a968dbb 0x2a5a384c811152d 0x1b8461746bf8d7e 0x14a601180210a52) (w 0x3ce227fc4ff01a5 0x198c23d470f85c2 0x188c34c84448e43 0x16a42dd8f988e53))))) (q (q (q (q (w 0x16ee0a187b68b53 0x1cae10f82b31611 0x1a8470e863f1b31 0x28bc8cc83810f6e) (w 0x42c8358143028e 0x1dd2350ca231aaa 0x1ce638c8779115a 0x3c0c48b866518cd)) (q (w 0x1e142be8f03146e 0xa5c77647498cb2 0x1c6c2b286b308ce 0x159451b4753990e) (w 0x1d4c51b476f8efe 0x1dfc0088c070aca 0x1d244ff877f146a 0x1d4e32e865e8e93))) (q (q (w 0x199c053869306a5 0xe40d984630206 0x32c055808f1fa2 0x27c4544847e8073) (w 0x27bc01c865b099a 0x3754492403992be 0x201445c899b0072 0x1d3c48188fd10be)) (q (w 0x2be42b88619163a 0xe5c4fe89ef0cf6 0xe64e1895f03ba 0xe5c5dc88571ba9) (w 0x24944e1895f011f 0x12e401c8a78814f 0xe63a4875315f2 0x3752055c0bd1f51)))) (q (q (q (w 0x19ec05589251836 0x270c4af839713de 0xe428180a68157 0x27f43a989ef0156) (w 0x2ee442b40398e92 0x16c4798892519fe 0x270c57c84b90ae2 0x1acc39d89f0814f)) (q (w 0x15ec33340ab8d2e 0x2ac26a805d0caa 0x4c0a6846503fe 0x1bbc37d86f916de) (w 0x170429b8f9d1bba 0x29c1bf83910382 0x16c479889250576 0x29e400889c30072))) (q (q (w 0x19ec57c84b90ae2 0x1d244fe875313de 0x399a01cc57109f6 0x1a8c7cc85eb0ae2) (w 0xe601c878515f2 0x187c02ec4e91b69 0x17bc3c2857d0d46 0x37542a78918814f)) (q (w 0xd6a055c90310be 0x289486b8a69087e 0x316c67f40bd8cf6 0xd4e1c881e70576) (w 0x239c057819f0915 0x72c23881d703a6 0x4438e840123ee 0x119618983c488c7)))))) (q (q (q (q (q (w 0xac414c82a301a1 0x1743928fea8547 0x12e62f3861f1e1a 0x18466e8c470c41) (w 0x2222266cc750aca 0x102226ac4d709c6 0x8e43bc44098ba6 0x154c359865b18f6)) (q (w 0x119c38f85510dea 0x1b743b382b08473 0xe6c10088be89d3 0x164c25288e689f7) (w 0x153e79789cc894b 0x15ee28a855f1ae9 0x3a8a2bec0f51179 0x28945cc45938db2))) (q (q (w 0x13d48744655965e 0x5401f80168cb7 0x165409d86270aa6 0x159437286ed1e26) (w 0x4a01fc65b0a2a 0x11a42b2862719fa 0x177c01f8fb28d47 0x170406f8627002e)) (q (w 0x3e32d8565001e 0x1b9438a8f1313a1 0x3c7c685150aca 0x3c79d855c801f) (w 0x341a007c5650bd2 0x196c28a85651a92 0x1a8a01fc11f212a 0x1b94299843502ca)))) (q (q (q (w 0x425408f8011007e 0xfe32d85150aca 0x48c2b28f2f0789 0x2742007c03f001e) (w 0x352429a844d0952 0x145400785370dca 0x167a01fc5650cb6 0x5c2ef8fb301ce)) (q (w 0x1b943738c4d007e 0x159432d800f0a6e 0x3e3c00b400f8a2a 0x5e00785ad0b42) (w 0x14c423f80590061 0x14e422683c48063 0x37dc2f28bf90062 0x15940088f9900ba))) (q (q (w 0x3c2d685a10a2a 0x16cc6fb400f802e 0x11d42aa40178b46 0x3dd41e5818e8063) (w 0x435201fc3ad1d6a 0x2edc1ad8daf005a 0x27e202cc67b144a 0x1bc408040df80b6)) (q (w 0x353c6c940e78dca 0x3052091c255124a 0x122a12acb2f155e 0x7da093c1270236) (w 0xe3c7af41f78dfe 0x1b6c77c43c585c2 0x27921e5c3d71ebe 0x251472f44359e92))))) (q (q (q (q (w 0xcdc198820d079e 0x1cbc8728d150436 0x444223ac67b0d32 0x1a64420896f118e) (w 0x46920ccc3d70332 0x19744cd448b9176 0x146428b800c8953 0x28745288ad2801b)) (q (w 0x2ae400f8fb48a2f 0x13b47cc45198fe2 0x174c34c85168a63 0x1cf43b691fe8a2f) (w 0x167e000899a8abb 0x1fc68345ad931e 0x9f473b80cd0d76 0xabc22a80dd1d7a))) (q (q (w 0x131c48c837f071e 0x1b44495840f0826 0x3bac15583cf1c76 0x196438389670ce6) (w 0x266c029898503ca 0x2b6401f40cd8d7a 0x2f341c78a71125a 0x3343bb899f081e)) (q (w 0x19644c985231306 0x266c029898503ca 0x50452f8436807f 0xf3c36d87c50a2e) (w 0x2adc54788b1114a 0x33634c81e50c12 0x16e4366821d074d 0x3334133825304ae)))) (q (q (q (w 0x259c633899b1dd6 0x99a06ec47b0802 0x196477580dd0d16 0x3762008c671336) (w 0x186210ec6eb16a1 0x17cc061425389ae 0x3e647f685508187 0x2b5471c8b430186)) (q (w 0x1c542b0851512ce 0x3c4c740c39336 0x2964cd80c3014a 0x26143bb8e7312e1) (w 0x19644c9875f00a6 0x3cd476a40c39336 0x2d4278897f0d92 0x2cdc48c83cf0cd2))) (q (q (w 0x37543e890ed0eca 0x23fc42f8a5111b2 0x12cc4a5890311ee 0x261c75c85b10e9a) (w 0x2944c68053130a 0x19644c986990e5e 0x94c36342579336 0x19a43a588ff11b2)) (q (w 0x1d9459b85d907b2 0x26144c38cab21da 0x15cc052898d00a6 0x19644c986990e5e) (w 0x30e06182571336 0x24245128d9f12e1 0x2662061c99b0186 0x1862061c0c30d6e))))))) (q (q (q (q (q (q (w 0x16c477d870316de 0x194c58c83911bba 0x261438089670186 0x1d1c4cd857300a6) (w 0x30c24a899e8187 0x185a061c99b0ae6 0x1e3c2d78c3700ba 0x266c2b980c31e06)) (q (w 0x19e469886c68187 0x115478489d511b2 0x9c40a5864110b6 0x1b444c18261007e) (w 0x6ac4c3899501ba 0xf3c029898503ca 0x1abc4cc86971dd6 0x259c3888e8311da))) (q (q (w 0x3d1433987010ef6 0x26340bc899b0002 0x94e061898f014a 0x1bf429c863d03f9) (w 0xdd407780ed126a 0x134c39e865903a2 0x259c3888e8311da 0xd3c33987010ef6)) (q (w 0x3bac1fd8f4515b2 0x266c061898f0002 0x2b644c183c50282 0x3d14129892d069e) (w 0x14c4c281e50356 0x263c0008eeb079e 0x266c2bb899b0186 0x1984066899881db)))) (q (q (q (w 0x19644c98bcd1306 0x14c4c280a5131a 0x8fc48c40cd9336 0x24b4029898503b6) (w 0x266434c8c6d019a 0x266c32c89930cc2 0x267c061898f014a 0x217c01f40ef81da)) (q (w 0x19644c98af11222 0x31b44cf8001131a 0x1ddc061898f014a 0x14c4c280ed01de) (w 0xfe4cd82631336 0xfc4a589670c51 0x266c061898f0002 0x3be3888fc081db))) (q (q (w 0x260c0768bcd1259 0x14c4c286591326 0x3bc4cf80a5131a 0x401f894b0b7a) (w 0x266c38080c3131e 0x6d40e840ed92ce 0x2cd476a80af1b72 0xd2452181db1232)) (q (w 0x1a642bb8fe51f3a 0x261432c89930d7a 0x3bc636899f00a6 0x401f894b0b7a) (w 0x266c07689670e02 0x98c061898f014a 0x27c53b41d19336 0x24640398b3510c6))))) (q (q (q (q (w 0x26142298ed503b6 0x3f9434c8c6d00a6 0x1e344cc85771f3a 0x19644c980ed03a2) (w 0x16f4077899f014a 0x263c000803f1296 0x266c4b387010186 0xb4402e8620807f)) (q (w 0x1c043c785af0187 0x12a44cd85770d7a 0x2b6409886c481db 0x36ec495838f1232) (w 0x2444314885f1296 0xf5c5e68af1125a 0x261432c899312ce 0x172c052898d00a6))) (q (q (w 0x260c4cd8577007e 0x227a0e8c0ed131e 0x1eec3e484870cfa 0x3c243278185003e) (w 0x52c57d82a50afa 0x864496894b116e 0x26144c3899506c2 0x172c052898d00a6)) (q (w 0x12a44c886bd007e 0x263c4c186591326 0x7444cf877b01da 0x16e413340ed9336) (w 0xdac6664219807e 0x23d4521812b08d6 0x3b4130821903ee 0x7444cf877b1e8a)))) (q (q (q (w 0x15dc35e80530cb2 0x3744cf40ed9336 0xfc2e580a5019a 0x3edc49a40dd9296) (w 0x15dc06e892d069e 0x1eda0e8c0ed1336 0x1fac45a84bd0c6e 0x43b468441f790aa)) (q (w 0x7dc52884090ed2 0x7ac31186991fa6 0xbe476a833a83ef 0xdf447d8f6b0466) (w 0x1dec2ae8a4711ea 0x22f40fb899f0e7a 0x4ac022892d03d6 0x7442de8fe51f3a))) (q (q (w 0x261c4b3899501e6 0x263402989850e02 0x172c32c8993014a 0x26442bb86bd007e) (w 0x3b438b83190952 0x16f406e41d19336 0x266c55e8a43125a 0x41dc1fe85fe83ef)) (q (w 0x3e7448c8ed500e6 0x3740ed85bd1fca 0x14c4c2870112ce 0x294300803f0b96) (w 0x7dc3bd899f0d32 0x1af42bb80ed03a2 0x3764cd86591326 0x6445f780771fc1)))))) (q (q (q (q (q (w 0x374496834f02be 0x1c5c2bb865903a2 0x24b203bc99b01da 0x267c4a5860b019a) (w 0x1dc09b83790a5e 0x12a401f85cb12ce 0x1de4cd80ed0e2e 0x266c2bb878f0c41)) (q (w 0x1e3c168805d0b5e 0x1c042548077131e 0x266c13186bd1336 0xc0444a815080ef) (w 0x1f145128b9d1e22 0x2444484890b0442 0x1ddc3978a0d174a 0x2944c68523133e))) (q (q (w 0x19644c9803f0b96 0x266c02989850722 0x260c1708077133a 0xea44468998819b) (w 0x2af41b08983019a 0x2674029898502f2 0x1dc000898f0ae6 0x23c44cf40cd9336)) (q (w 0xfc2e58053130a 0x2944c689831336 0x1dc4ce80cd125a 0x44c7803f0bde) (w 0xfa052c99b00ee 0x266c000898f0bde 0x30d413140cd80ee 0x16441c880cd133e)))) (q (q (q (w 0x19644c98991014a 0xfc2e58053130a 0x44c78573133a 0x296254899b00ee) (w 0x30d46e786531925 0x28544cc86110ae6 0x14c2838ac71212 0x2943c2899f0f32)) (q (w 0xfc2e58001131e 0x19644c98077133a 0x12a44c8403f9336 0x35e4290403f807e) (w 0x32ac36b899b120e 0x1da43bb8173079e 0x1de4c6875f0d32 0x2963a1851b08dd))) (q (q (w 0x54a066c5e91319 0x15bc01a40dd8216 0x15541928550806b 0x10c02440ed8e2a) (w 0x5461c78fcc8087 0x3d6c0a9c3d71b75 0x14b424d8cae83a3 0x7de7e280de83b7)) (q (w 0x86625b83910939 0x266a119c47b1309 0x56c3128cdf0e4e 0x189c2f28f6d18ea) (w 0x15b42da85a50d52 0x2d642398c9084a7 0x15b47688161031a 0x1f0a129cf8d04a6))))) (q (q (q (q (w 0xe448c98c1f0c62 0x17ec0774257944a 0x98e00086ff12ce 0x125c1108e190605) (w 0x260c3bb82e10332 0x1d441d88713050e 0x261c4b3899506fe 0x3f4c00086ff02f2)) (q (w 0x19644c9899f0d32 0xfc4c58053130a 0x1d5a0ccc4a91322 0x59447982170e4e) (w 0x6640e38ed108d2 0x15b429f84a91d7a 0x433089990dfe 0x94c4c7899b04c6))) (q (q (w 0x189439388f28333 0x71e38a856d0aae 0x246452d89071565 0x259c22b84af1b02) (w 0x2644129898f0ada 0xa82133c6990952 0x5840418267038e 0x19644c9856d0332)) (q (w 0x19844cc8053130a 0x266c131899f0002 0x1aaa0ccc253131e 0x6662b6819915b2) (w 0x15b42c785ab0b3d 0x6660cc8253131e 0x9d411c8da50ccd 0x179c2b286b70952)))) (q (q (q (w 0x71e2f385650c32 0x1c9473d87851335 0x1adc2f381c700ba 0x3cc0a641c78e36) (w 0x1fd41308be904fa 0x504194850908aa 0x133c50d83b1197a 0x19cc6af82a90996)) (q (w 0x1dec7d285fb1dd6 0x19640008d790dfe 0x1adc29f84a912ce 0x263c23d898503d6) (w 0x24b401f898b038e 0xe920e3c99b0332 0x212c4da866d21da 0x387442f88d3121a))) (q (q (w 0x241c463810b1a62 0x233430786091196 0x1a646ae8d9916ae 0x285455786230426) (w 0x331c3368a688473 0x368487685cf0baa 0x241c528807711b2 0x22c445288ab10be)) (q (w 0x26443118987132a 0x8e403bc6990952 0x262c4c38995142a 0x8e62548991007e) (w 0x8e445388c316ad 0x264c3a386230d32 0x26544cd86590002 0x6ac2548991130e)))))))) (q (q (q (q (q (q (q (w 0x267c35b89990a7e 0x8cc0cc892d038e 0x94e3a087088473 0x24b411c81eb0465) (w 0x397402541998332 0x12a44c88995133a 0x267c35b89990a7e 0x12e23d8985038e)) (q (w 0x12c2db878f1fcd 0x12e4cd8199131e 0x1de4538a1500ed 0x116c24391e5181d) (w 0x385c2eb85d9163e 0x2654053899f0e5e 0x19644c9850b130e 0x19ec4cd8053130a))) (q (q (w 0x12a44c886b71332 0x262c025898d01be 0xe1405e4199807e 0x242415982b9017b) (w 0x2b1c6458c35164e 0x37c33d90e50d32 0x29e053899e838f 0x261c4ca8199038e)) (q (w 0x19644c984a91322 0x262c4cd8053130a 0x2664025898d007e 0x57c23a41998d6e) (w 0x39ca119c34f0e2e 0x260c3bb8afd1072 0x43940e38b1f0466 0x24b46d2899f0e5e)))) (q (q (q (w 0x188c35b89990332 0x19640298993130a 0x26444c389951336 0x263428580df0952) (w 0x16b401f898b0096 0x12e01f804b18ce 0x66628581050459 0x1afc120870f1665)) (q (w 0x385c4cf87110f0a 0x224281847f08ae 0x2464496843d14e6 0x22e46ea8ca11b9e) (w 0x23f442f87c5159a 0x16b458c874f1206 0x14c0008993130a 0x266433d899b0cb2))) (q (q (w 0x264402d80df0d6e 0x252c01f898b0952 0x1f1438741c78096 0x1d3c4cf89030d7e) (w 0x267458c867b1cba 0x262c2548991132a 0x1c54025894b007e 0x14c4c286591326)) (q (w 0x8b60e3898d0ad6 0x26343c78567064d 0x267a116c22d038e 0xd3c4ce85e708ea) (w 0x260c742803502ce 0x1c542548991045a 0x19644c981c7131a 0x8b64cc8053130a))))) (q (q (q (q (w 0x26444ca8e5d014d 0x19644c981c70952 0x29e4cc8053130a 0x2fd2066c1c70199) (w 0x1740668617002e 0x29c4ce878f0ace 0x71c4c6856b12ce 0x2bf443689bc814f)) (q (w 0x50451d83cb0e52 0x5c7e385530966 0x1a640ee86230c2e 0x1e3c2b3805d0bd2) (w 0x26544cf83e3133a 0x264c254899112ce 0x26342b589990cb2 0x8b449681dd038e))) (q (q (w 0x14c4c2804b1296 0x1d3a00bc0a71306 0x267458c867b0156 0x12a44c880170ede) (w 0x71c4c6804b1296 0x266402989850cb2 0x357c77180ee802f 0x19643bd8f770dfe)) (q (w 0x26344b385fb0e2a 0x263c01f8001038e 0x2b6473e40a78096 0x26342b58117125a) (w 0x261c3bb849706de 0xfc4c58983133e 0x264c0298985131e 0x12c4a581c70cb2)))) (q (q (q (w 0x2ae4ca84a91322 0x84c066caaf173d 0x2654496858b1b16 0x264431181c7130e) (w 0x79401f898b0952 0x12c4a58053130a 0x175432c89931306 0x267c4c789990156)) (q (w 0xf32077c017014e 0x1bec28e8439025a 0x2b641e3816101da 0x2ac2e58d9b01de) (w 0x267c3bb849706de 0x259c4ca8983014e 0x264c2548991130e 0x26342b589990cb2))) (q (q (w 0x261401f898b038e 0x1d1c025894b00a6 0x5c4c780010dfe 0x172c5c38918814f) (w 0x267c03b8035047e 0x7944c680011ba6 0x14c4c2804b1296 0xd60e386591326)) (q (w 0x84c46185d50199 0x24b42c58b570c12 0x267c34c8077006a 0x26344c389951ba6) (w 0x19644c98623038e 0x44cc84a91322 0x263c0f2803f1316 0x252c0298985002e)))))) (q (q (q (q (q (w 0x424a000c0a70096 0x14ac37086d91a96 0x200bcc7316a6 0x119c5ac40018cc2) (w 0xfe2d18fc6806b 0x266a025c05d14fd 0x199402940018002 0x159464e804a80a7)) (q (w 0x16c21a404b8f2e 0x188404a805c80ef 0x1e5c01d857f0f2e 0x14c4a1403b80ee) (w 0x31d44a0403b8076 0xec09f8565193a 0x14c603403b8f2e 0x198c2c3404b8096))) (q (q (w 0xedc43c844b0002 0x12c2b885af0f2e 0x1e5c56d804a80a7 0x15c4790819a80ef) (w 0x16bc3cb80c2812b 0x2543cf85710e0e 0xec0bc879700ee 0xee029804b0b5e)) (q (w 0x2025c2c10001 0xd7c000405386ba 0xa0c39f875a80ef 0x32427e81ad04fe) (w 0x32b46c0409581a2 0x2ae245888a814f 0x59429f8b3d15b9 0x1d546b087568187)))) (q (q (q (w 0x68475e81c48193 0x3b63a085bd1e86 0x20ec5288c6b1789 0x106c4e840ef87ba) (w 0x402437282b109ee 0x3f5c106897b08da 0x3d441584117869a 0x47dc099817b067e)) (q (w 0x45e1a6897b022e 0x209fc5830001 0xd34000419b8416 0x71e1188000838b) (w 0x82e0a181470f55 0x22c410587c50c29 0x42c78e860f0672 0x138c0f1860e8427))) (q (q (w 0x21e043800083c7 0x3102116c6650001 0x8c6701843f0882 0xf4a119c3771931) (w 0x2c143b242398cf2 0x9066638a68847f 0x1a82130c10b1061 0x7ac170872b07ae)) (q (w 0x99e8648d3084c7 0x200bc111002d 0x824000427d8cc6 0x9fe66c81588413) (w 0xa0e0dc83b70251 0x2037c06f0001 0x129c23f407580ea 0x2344d142878956))))) (q (q (q (q (w 0xaa621a8001080a 0x56e0ad816513a1 0x20b2c2490001 0xba01ec03d1906) (w 0x90c4ed802f93ea 0x41b1803d0552 0x90e1628000807b 0x92600086631f01)) (q (w 0x41548665005d 0x401e81311536 0xe742858c0c805f 0xaa61ce874e807b) (w 0x37da160c3671bdd 0x11a428a8f7b1fda 0xb463408e6a858b 0x291206ac02901a9))) (q (q (w 0x19644f142f993ee 0xccc11482b0864b 0xc9e1a6820d22b6 0x134404d80331da5) (w 0x5a416f82f110fa 0xdc421b83330992 0x1c741068189026e 0x244c45b89430802)) (q (w 0x440f281ed05de 0xca62b88b6285bf 0x31721a4c43b0001 0x4dc3c28f3f012e) (w 0x24fc38e820d1286 0x4dc6a1434f8802 0x342c76e435d8382 0x250a1afc20d0836)))) (q (q (q (w 0x24e41a7893706ba 0xd3e16f893b02e6 0xd3c236912b0675 0x1c7410685ef0802) (w 0xb7e17782df1276 0x834000834d1559 0xd34193817a8677 0x25648f18401131e)) (q (w 0x5ec683434f8e3a 0x100438e834d064e 0xcec0b781690002 0x4dc04b835e82f7) (w 0x10144aa895f0312 0xd244ab895d0e3a 0x5cc0b781690032 0xd3c0bd840120c6))) (q (q (w 0xb7c0f581dd0676 0x25c200813e812f 0x22740f28018812f 0x4de28589308033) (w 0x341a09fc9a123bd 0x24920bdc12d023a 0x16044af81e11fee 0x57c09f817b1a76)) (q (w 0x1b94178413f9342 0x3e4402b91bd066e 0x39c08c417b841a 0x27440878033237a) (w 0x16641a08b4702f6 0x444d0815f23fa 0x256209fc13f08ba 0x13cc48a891d03c2))))))) (q (q (q (q (q (q (w 0x1ec01980e708a2 0x444d0812d0316 0x227203dc15f027e 0x62c1a0817b168e) (w 0xb7e00889a108ba 0xc9e0c487170515 0x247419dc9a11fed 0x1ec16f895903c2)) (q (w 0xd5a1a4c13f02be 0x275c18f89df026e 0xc7e5878000826f 0x4c408e8019026e) (w 0xb7c4ac834901e6 0x268404b820d13da 0x4de03d815f027e 0x245400c8af51d6d))) (q (q (w 0x4fc4d0845d023a 0x200cc1e500f6 0x7b40f28319129e 0x4fe4d081370032) (w 0xcec0bd8b471141 0x640c58341027e 0x444d0813703da 0xc7a00cc07b02be)) (q (w 0x13f453b407b841a 0x25fc0e78013036a 0x1bb4237832f00ae 0x2009c0af0dde) (w 0x6fa02bd1bd00e2 0x4de04d82ed12ca 0x4fe48981eb1239 0x5ee0f381ed1275)))) (q (q (q (w 0x227413c8b2d1a51 0x4cc09082b1013e 0xcdc18691bd07ee 0x27a438b8437064e) (w 0x9e20dac20d12ea 0x27c0388d291ace 0x4cc26482b10786 0xc9c19b830d237a)) (q (w 0x444a18717086e 0x6ac10681b503d6 0x1c600c817b027e 0xac40198ed30665) (w 0x4a4080809b237a 0x62438b803385e2 0x444a184c910fa 0xca0dac1ab041a))) (q (q (w 0x478c0c487170266 0x6d40f5897513d2 0x4fc038816f02d2 0xce00c820d02f6) (w 0x1c605985031ca1 0xa640388ce523ed 0x32a09fc16902de 0x4cc10a809b067a)) (q (w 0x11bc8fb81ad022e 0x258c55286ed0e2e 0xff4059813f0666 0x4cc09b413f841a) (w 0x5a40b782b11a0e 0x4de019813f0022 0x132443e833f0001 0x250c0c4816f02d2))))) (q (q (q (q (w 0x248a09fc1ab0032 0xccc10d8ccf0cc2 0x247c78191bd06fe 0x854153810f0836) (w 0x2284490800b0266 0x5a432c81890e2e 0x79c492892702de 0x25c1068137027e)) (q (w 0x25e11780008017 0xcdc09981211142 0x79c4928717064e 0x132209bc00b041a) (w 0x1c5c1938337012e 0x6410681371286 0x341a09bc00b0356 0x484099813f812e))) (q (q (w 0x83438b8327066e 0x3c44e841218016 0xff48de82b1021e 0x1c44e840f192f6) (w 0x1bbc11d8efd168e 0x4642468331022e 0x139a038c66b01e2 0xcc47c880130546)) (q (w 0x3aa40d680570232 0x4844bd8071015e 0x2e019800b026e 0x4e4af81dd1285) (w 0x9da019cfd70001 0x8b4009405780de 0x2e0e280190016 0x662f885f71f31)))) (q (q (q (w 0xeaa038c3590001 0x131425240f185ea 0x486378832a822f 0x2262099c71b1eed) (w 0x70438141378ae2 0x6262b284b882f7 0x33820d6c78b1851 0xac06f41b583f2)) (q (w 0x6fe38d837a8057 0x38a0e7c6a51545 0x88466040e381ca 0x7e6216831681cb) (w 0x346210ac42d1ad1 0x5436a421b8136 0x8be32c8738802b 0x2c1a11dc3910ca9))) (q (q (w 0x17d40e5427999e2 0xa5614a80de8397 0x320214cc7070e15 0x42429442a38e0e) (w 0x5e1ce8016854f 0x2fea16fc2e11691 0x2176c0df0e5e 0xb3400042cb8596)) (q (w 0xb5616a8000859b 0x216bc2d70001 0x81c00042f5868a 0xb6616c8000840f) (w 0x2161c2c30001 0x22c0004245848a 0x23604680008117 0x2040c0810001)))))) (q (q (q (q (q (w 0x1e4000407d80fa 0xc361a5800080f3 0x2114c2290001 0x4144a34001810a) (w 0x10841148cba810b 0x5cc1f6896b0662 0xc1218bc31905ea 0xc7e08381830042)) (q (w 0x27604e82cd1b09 0x2a1a193c2d909fd 0x250c4af80130206 0xe5c021432b8722) (w 0x250c4fa895f23f6 0x100c35a822e8087 0x12146db8762845f 0x11c00387f9033a))) (q (q (w 0x136c04c400781b2 0x1c70f824d0c0e 0x3c7c44884a30e0a 0x28643e9883716a6) (w 0x11c6a887ab0f62 0x3a2412a87ed030e 0x2862003c0d90216 0x1c6a881b31506)) (q (w 0x9543f68187008e 0x2b3a003c0d90216 0x8c00e82ff0dc2 0x2a7c5cd401d8042) (w 0x1c0d88801159a 0x9543f68187003a 0x17543b540078216 0x2f142e18291173e)))) (q (q (q (w 0x20ec5288acd153e 0xf7408587fd1002 0x93650889f081b3 0x20fc17fcbc5043e) (w 0xcbe3db89c507ba 0x1a4470f86a70ed5 0xbfa19dcf1f0946 0x242c19d888f108a)) (q (w 0x27141ee87b1065e 0x244419d42ff8f6e 0xcbe41e8845155e 0x1bfc3c880771f49) (w 0x19644f989bf13c6 0xcbc5e2821f05fe 0xf741ce80df071e 0xbfe1c383991036))) (q (q (w 0x29445e282910ed5 0x1a444478885108a 0x67424284830b1a 0x42c06c82ff035e) (w 0xe6440d83dd0fee 0x2fc30340d9870e 0x2fe3ea8e1f0132 0x6bc05f849f0c1d)) (q (w 0x223c5578805114e 0x36436c8abf0a4e 0x1fdc1cc810b030e 0xa4470f876a817f) (w 0x2f140f8843f0db2 0x29441828f1f1122 0x1fac5978aaf1076 0x20241ee80bf0fda))))) (q (q (q (q (w 0xb84679820b1036 0xe1c0858143028e 0x2ce472c40bf8732 0x1a06cc2e114f6) (w 0x3782003c1df017e 0x3f6c36c8a511162 0x10fc3f587f30732 0x30841308a2317d2)) (q (w 0xb8406c8007198a 0x108a05fc1df020a 0x23240bb419d840e 0x25c7534177921e) (w 0x59c0c88f4708d2 0x6be186808d0ada 0x2c820f8c08d0319 0x38042a742919706))) (q (q (w 0x14542de855f1652 0x71c17a8cec85ff 0x10e4e78042865f 0x9fa19dc2c31c81) (w 0x341a13fc2070ca2 0x58e84e819302c6 0xb7a19ec15d1ec5 0x1a0443b88231682)) (q (w 0xe443a6874f0e62 0x2b0c0e38b5c85bf 0x38c219fc30d02ce 0xd065288af11bd6) (w 0x3e7a0b1d0a502c5 0x8240ac43458282 0xbcc09f4349825a 0x341a179caad1552)))) (q (q (q (w 0x75c0cf81a1016e 0x1f7c1f040b783a6 0x19ec6a090f50697 0xf643528ad6869b) (w 0x1407b88e2869f 0x1a1c1008634800b 0xd5e2e98ba68403 0xd661f782d70845)) (q (w 0x96a1aec03b1371 0x109c3a286b50596 0x3e621afc7730eea 0x1721b0ccf90bda) (w 0x15c430f861b0b42 0x17ac2f08f9886c7 0x341a1b5c13706c6 0x1ea040c0750102))) (q (q (w 0x9c402b407b838a 0x121a02bc1b9038a 0x1bc27942718d62 0xdd618690ac86e3) (w 0x34405080b11f31 0x57451840a19cee 0xdde05a8f988163 0xdc656c837109a1)) (q (w 0x1084165804b09a1 0xbd416e437987ea 0x34040938f9885bb 0x13bc2ac816103e2) (w 0x2a9a093c56d0022 0x1dfc0c4437b8576 0xe9602e8c9086fb 0xcc41f8811b027d))))))))) (q (q (q (q (q (q (q (q (w 0xc34200815f0316 0x11a47b8413f811a 0x35c0ac86fb0cd6 0xea621f903c874f) (w 0xeae5578a2517f9 0x3b021d8c01b03f1 0xa6c0b243c38afe 0x2846834165865a)) (q (w 0x14c214dc2d51b0e 0xa6e14d832d89f2 0xb5421043c78116 0x33641038378879b) (w 0xf860ef8d9886f3 0xf8e0ca81570101 0x34a1f8c23701ad 0xcba1fbc09f059a))) (q (q (w 0x27041af432f841a 0x17bc1fa870d1636 0xd7e029878b0e32 0x72465d874507c9) (w 0x34c06582c719d6 0x17d40d184e88197 0x9ac25091928347 0x9ae1c48dac8393)) (q (w 0x1edc68781431e35 0xb142a842c79e3a 0x145438d8f7b0032 0x11da00cc55f0022) (w 0x370c7b98141189e 0x3e64223855f0e36 0x357a1f2c57b0266 0x3a405c43fb8f02)))) (q (q (q (w 0xfa426586fd0ab6 0x1e046c48ba103fa 0x1c6c39e864b0e0e 0x2e61fd80110a2a) (w 0x342074c12f1a0d 0x34616c8faf06ee 0xb2c02581730369 0x14e0298420836b)) (q (w 0x89e18182270609 0x1f1416389d90b09 0xeba182c85f0fe6 0xdde42f87f3058e) (w 0x26c04f86d1016d 0x1f9406e43e98022 0x3767e683d7081e 0x13ac7d480d11249))) (q (q (w 0x5042e582f881a3 0x1cb410b8f8707ae 0x3bec1518b171362 0x157c7f28f9d05fe) (w 0x1e9c00885150cbe 0x35ec1628e08842f 0x14542af8f7b1e26 0x276c58580110547)) (q (w 0x3e640fe80e2858b 0x4ec7a78f7b1be6 0x2902071c5150b2a 0x37141e882b90052) (w 0x43f420a8e15176a 0xe4442f88450f8a 0x16ec148402985c2 0x51c08582e104c2))))) (q (q (q (q (w 0x3e6209dc2e104c2 0x17430c42618be6 0x20ec43a834085f3 0x2efc17c43fb87ae) (w 0x1bb423742f98bd2 0x26c21fec51b1bb6 0x40c0098c7f02a2 0xe92204c95f1286)) (q (w 0x26c439181731bb6 0x40c009838f1f9a 0x4521d2c95f1286 0x8fa08ac14102ce) (w 0x1f14113423f8d32 0x18347d588b107ba 0x5d4071442385c2 0x157c6b585331e26))) (q (q (w 0x4439187070a2a 0x2cc078825a81c7 0x4438382a282eb 0x10b6394824c8547) (w 0x36c426a83f702e9 0x138c4928fa905aa 0x28020bac01109ae 0xeec6bd44379aca)) (q (w 0xeee26b85e31b62 0x258404d807d0dd1 0xee477a44398022 0x10ee40685c28773) (w 0x2fa216ec01105b9 0x36405f80070a1a 0x27ba003c10303be 0xaa433d80bf9be6)))) (q (q (q (w 0x3dfc3e289db1206 0x14fc00383b281b3 0x1e21b89cf13ea 0x38c4d842c5858a) (w 0x38e4a1895f058a 0xcc437d80310241 0x172c0b983ed1582 0x77c4fe86990466)) (q (w 0x27a417a87230206 0xc621b89db1286 0x250c16289b101c6 0x28444f8895f13d2) (w 0x40c06c8f1081c7 0x6dc05f40d9873a 0x2fe4e789f50a7e 0x276c05f8c3d1401))) (q (q (w 0x27f406c89b113e2 0x2642c687d8817f 0x138c13480250362 0x3a6c183880509ba) (w 0x2fc0248f5900c6 0x284407189ff073a 0x77c4fe89cf13ea 0x250c4af810313d2)) (q (w 0x2662fb80b8804b 0x2bf41ed82650481 0x20d44838a5111b2 0x2e63118699105e) (w 0x291205fcafd1a39 0x241c42288d307ce 0xe641c380bf1196 0xb8408180b90606)))))) (q (q (q (q (q (w 0x2a4205cc6230d32 0x135c05c85cf0e6a 0x4226814108fe 0x37dc70489ef0aa6) (w 0x28042fc855f0cbe 0x27d429f83190132 0x27f44f881df139e 0x396a04cc0110966)) (q (w 0x154465c81170002 0x1c8c2af8df71e9e 0x16fc2dc80991362 0x444af85150b4e) (w 0x1c01889b08133 0x250c4f8809913b6 0x2844012895f13d2 0x3c4461e89b0800f))) (q (q (w 0x280415489030f8a 0x197c4f781b70cf6 0x273c4fa853f13e2 0xeca018c39d0206) (w 0x2e615480998cf6 0x40c78887c51206 0x284401840d9873a 0x9400385c513fe)) (q (w 0x27f44f4894312be 0x962de82a2800f 0x36cc04d807d1b1d 0x1f616a80b503ae) (w 0x1f145578db70c29 0x18fc2ea81470416 0x108c19c88b1114e 0x3a82071c10b0c1e)))) (q (q (q (w 0x3c41dc825b14d6 0x3ea414d816b033e 0x5d407181e9124a 0x273c4fa8699177e) (w 0x1d1c0d589fd080a 0x276c4f484370022 0x27c44a18007004a 0x29ac0458122822f)) (q (w 0x7a449280b500fa 0x1a640ba85f901c6 0x27f420289cf13ea 0x944ed87470356) (w 0x38144f8894313d2 0x10dc0088007022e 0x6d418b40259422 0x1f64d882f50e46))) (q (q (w 0x178a012c007004a 0x1a643978a8f0b96 0x294c13540b593fa 0x17547ed8a692142) (w 0x39ac47086830b9e 0x249416a83bb05a2 0x273c4fa80b503d2 0x27c439789fd202a)) (q (w 0x366431f8212816b 0x2a3c2e78e1d1a62 0x19e460840e38e5e 0x66c04f8a51050a) (w 0x109c1e78a6b2142 0x38c0f4892505aa 0xe6c4f78821103e 0x3dfc0db837f0712))))) (q (q (q (q (w 0x405405a89db0216 0x27d429f89f10d32 0x4439789fd139e 0x1c3af87a11422) (w 0x250c4f4802513fe 0x2d62fd85e2813f 0x84c61f872d18f9 0x229c31f8141144a)) (q (w 0x38e085860f0672 0x138c49282d51b61 0xfd420c80e309ae 0x2d44ed871b0bf6) (w 0x72c1e340e393fa 0x7a449283f50832 0x944ff800701c6 0x280438d894313d2))) (q (q (w 0x1c03e8a11013e 0x2dec788400784fa 0xe241cd881a804b 0x640a88a00813f) (w 0x3192071c9430206 0x95409d87ed003a 0x27fa08bc103071e 0x45c4ed80d901c6)) (q (w 0x250c0f589cf13ea 0x85c50040e393fa 0x270c2de80190e0e 0x240c014824c8033) (w 0x644ff867b2326 0x273c4fa865f13de 0x270c4fe894303d6 0x93200cc9e9000e)))) (q (q (q (w 0x27f44e789f504c6 0x18fc0a383048053 0x138c2ce83391162 0x45e08581eb05b6) (w 0x135c1fb833b04b5 0x36cc30783e90c5a 0x442fd801b0c7e 0x223c0a383768243)) (q (w 0x1774286858917d2 0x3664304860f09b2 0xb1a091c10b03d6 0x1fcc1d78c21028e) (w 0x7ac09188b110be 0x2fa42868d308247 0x432440d8cf30672 0x4ec1e883d5071a))) (q (q (w 0x273c29f81210246 0x2494500810b03d6 0x3ea44fa89fd022e 0x644ed8029022e) (w 0x250c4fa80e312be 0x27a400389c313fa 0x35f401889fe8033 0xa64fe89431422)) (q (w 0x7444787c511c5 0x1a4415c82b3008e 0x136420a8883030e 0x366430788570fda) (w 0xa44ed8e8904aa 0x273c4fa838f0206 0x764fe894303d6 0x172c5f383e51401))))))) (q (q (q (q (q (q (w 0x1fcc55c86091422 0x240c48084dd10be 0xe4433d9193144e 0x197c4ff87a913de) (w 0x7ac4e789f505fe 0xa64f489c313fa 0x12f46cc8e1d0c11 0x1fc43f9885d1162)) (q (w 0x2abc453859c8063 0x55400180db00da 0xe02387cf0f72 0x2cbc55782a721dd) (w 0x11c00184bd10ae 0x7ac01881871842 0x143471140038216 0x149c6cc86090c1e))) (q (q (w 0x1fb43f98aaf1162 0x18fc55790ee8063 0xfdc43140db914e 0x1674307892509ae) (w 0x61c023806701b6 0x5cc2fd80311842 0x26c44e789f50a7e 0xc0088a010216)) (q (w 0x744af802913b6 0x14fc4fe80191362 0x270c0f589cf13ea 0x9f44f48943000e) (w 0x27c01681f48007 0x2bfc2968cb11802 0x2cbc5578a2501de 0x20cc39787ed0fd6)))) (q (q (q (w 0x1a40f740078216 0x27c40f87b1100e 0x8c6de89f1202a 0x149c29685090a1e) (w 0x159430089cf13ea 0xe6c1c484c30e5e 0x276c4a1810b1066 0x270c01d89ff001e)) (q (w 0x10ea00cc0030bd2 0x240418f809f1962 0x22145a987c501de 0x60c0c08019111e) (w 0xb8408588330e5e 0x27f400789db000e 0xc4e1803b13fe 0x239a003c9f51286))) (q (q (w 0x50400cc62707fa 0x15942f48cd5000e 0x3c4ed84c312be 0xc4e1803b13fe) (w 0x276c261895f00fa 0xec4ff8a01001e 0x62003c0031386 0x376c7cc40198aca)) (q (w 0x62200ec5650c4e 0x1c00180298f16 0x4412d40079386 0x1f60088a6a808f) (w 0x19da04fc01117ed 0x4415840db8022 0x3be0088c1681c7 0xfe208bc0111975))))) (q (q (q (q (w 0x4469941218022 0x4ee00882f68247 0x27220a8c0111a89 0x4467541558022) (w 0x62600888da82d7 0x1d820cdc011091d 0x441b2419f8022 0x6d60088df68357)) (q (w 0x12020f7c0111de1 0x4424841f58022 0x84e00891bc8417 0x41da10bc01109a1) (w 0x4431442418022 0x96e008853a84ab 0x6b2131c0110d1d 0x4402041ad8022))) (q (q (w 0x99600886d08083 0x3952134c0111d99 0x444a9426b8022 0xa6e00886b8850b) (w 0x2c5a151c0110559 0x4422742a78022 0x2de00880b6855b 0xdc2158c01106f1)) (q (w 0x440b242c58022 0xb4600886c282cb 0xd7a121c0110485 0x4406542f78022) (w 0x4600881a28197 0x276a003c27d000d 0xc1eb906b0812 0x257c1c780131286)))) (q (q (q (w 0x3e620d1c2e1000e 0xdf450042ff88de 0x68e00189b10346 0xe940b98627052d) (w 0x68c00380030aca 0xc148318a00860b 0x24ba0d1c0030346 0x6cc1b680270946)) (q (w 0x215c401840f0362 0x191463982bb0566 0x27f471b88eb002e 0x5e4ff838f13ea) (w 0x257c00981a304fa 0x3c4ed810b000e 0xbe2013c9430006 0xc0d1c5650b6e))) (q (q (w 0x10f477242f9804e 0x1d4c23089ef08fe 0x284479889f100c2 0x140c26687a30bce) (w 0x215c67f89251f52 0xbe44ff83910f7e 0x1594003840513fa 0xc00789db0216)) (q (w 0xe13e80271286 0x1e530808d1bd1 0x54a013c0030ada 0x1861c783fb10aa) (w 0x27f403085631401 0x1864f880030ada 0x6c4155819703b1 0x200c0b085fb0ef2)))))) (q (q (q (q (q (w 0x20dc39e83cf0e36 0xdbc00b8be31402 0x1844ed811101ba 0x794001853f05c2) (w 0xc344594017871e 0x9c00b89b100c3 0x2844001895f13d2 0x15a40038002802f)) (q (w 0x46dc49240078006 0x189c0f085e9052e 0x3b8408a8fcd13fe 0x276c08889fd0006) (w 0x376003838f001e 0x374500837d0bf9 0x257c00b800f05c2 0x37401a89f081bb))) (q (q (w 0x186201ac0170006 0xc2b485e9052e 0x32ac2e58f0a81bb 0x3fd439788f714a2) (w 0x1d7c06e89ff0f46 0x1014001856913fa 0x2934135837481bb 0x28042b4816716e2)) (q (w 0x189c00389f101ba 0xc0b3801d09ea 0xd44d8833f0e46 0x1e4af8003002e) (w 0x1a00bc2e10bf9 0x1f4212400784fa 0x63c08d8080803b 0xa1c15040358326)))) (q (q (q (w 0x3814473811b054e 0x13bc5df818d0106 0x3b844ff856d02c2 0xc04681af1362) (w 0x9c20287a7000e 0x1a013c9fd1402 0x27c40138003024e 0x335400c402784fa)) (q (w 0x9c2b481610bd2 0xe5088003000e 0x1e04f82cb0039 0x334a00ccf830335) (w 0xa00ecff516ea 0x2f3c5024003845a 0x116405381770db2 0x176405340278ba6))) (q (q (w 0x471a040c72f08b2 0x176405381770db2 0x20bc113408388b2 0x2a841ee851716d6) (w 0xc0a06ec14b054a 0x8d4417835716d6 0xf7c17a828f0c3a 0x1b6c39b80dd1362)) (q (w 0x27d44e78cab15e2 0x270c01d89e90ba6 0x37600189e513fe 0x2dac3d882030611) (w 0x1f145ce8357177a 0x4562e989111216 0xec4f489cf01ba 0xc4f289ff1386))))) (q (q (q (q (w 0x145c45a90c081bb 0x49e311814b1fb6 0x18741d188a51885 0x26c41ef82f50496) (w 0x1a6457882c1024e 0x207442788490ba6 0x27a401389f5139e 0x49e4ff89c30076)) (q (w 0x18240ba81df12bd 0x49c4878ab921c6 0x270c01d89e90ba6 0x121c42780dd13fe) (w 0x27d44e78877103a 0x27a432f89ef004e 0x27944ff89c30076 0x237466340278006))) (q (q (w 0x5ac6d840dd89ba 0x16f407684d71396 0x257c49290e3077a 0x243c0ef81e91572) (w 0x1a6439a8b37151e 0xec4f485d313fa 0x27bc06e80270cbe 0xec4f485d30cbe)) (q (w 0x1a6460389431386 0x27944ff8a1113e2 0x9e50089fd0006 0x1b6c5318b6b17c5) (w 0xaec67f8aed10aa 0x3cc2076c69903ce 0x174c4f485af0ae2 0x2dac46741278b96)))) (q (q (q (w 0x23642728ba720a2 0x243408a87c5173a 0x2bc469789111216 0x441c0768925024e) (w 0x206441184871102 0x3f4c4fa89cf10ee 0x1a64603865f13de 0x3b600189e51402)) (q (w 0x27a46ef845300b9 0x2d9208ac5cb0ba6 0x257c08a822b218a 0x441c1c0838f04e2) (w 0x206441180ed1102 0x1a647e989f5139e 0x301c32f89ef0106 0x20e00189e51402))) (q (q (w 0x3b615d84e10d95 0x49c08a89250026 0x54e32f89ef0cfa 0x1862076c1e701d9) (w 0x59e49285030592 0x27a42d7857101da 0x12644a1815301ba 0x3b632f89ef0cfa)) (q (w 0xaec46b8d0915d5 0x1a647e9862303ce 0x15c47ce804502ce 0x45414e80dd13d2) (w 0xe041c7895f0b7a 0x20c24c867d01da 0x197c4f7894313ea 0x27c45008699180e)))))))) (q (q (q (q (q (q (w 0x2c2c00189e51422 0xc4f289ff01be 0x472a041c02713fa 0x2ba206ed07107b2) (w 0x10f43ac8a070ae2 0x3c1c8d285bd0cf2 0xdfc1c782fb12be 0x209422d82e301ba)) (q (w 0x188c7e980a71a2a 0x2854462865f13de 0x2444484890b10be 0x175c2888b37053a) (w 0x9c20280830e6a 0x301c58589f10d32 0x27d44ff80df1422 0x279450089fd1286))) (q (q (w 0x2f944ed40278006 0x384c01681f88107 0x188c5a78dcf1e0e 0x148c32f89ef0cf6) (w 0x1764041872f13ea 0x294456688b921f2 0xc4f288f711fa 0x29e65883b28107)) (q (w 0x9c12689430106 0x29a041c9fd1402 0x20c59b8909144a 0x9c00189e5049a) (w 0x330a013c9fd1402 0x14f2041c14b05c2 0x224c74840a78dce 0x960a587bf004a)))) (q (q (q (w 0x2c8c0ea81690351 0xfbc3b987450ff6 0x3764e1878b0e3a 0x3f547f4828f0699) (w 0x235446987c5144a 0x22c88040ed91be 0x201449281b305aa 0x289c48184d709c6)) (q (w 0x40c1ce81df0552 0xe6441d8082822b 0x77c47788310fd6 0xec4af89e90206) (w 0x27d44ff8c071dbe 0x52c17089c30ebe 0xc720a9c00313ca 0x1f34430806d1d4a))) (q (q (w 0xb3c473406da122 0x249416a806d0932 0x2ae40c1859d00ce 0x27d44e7859b0fe2) (w 0x27940a582e11386 0xaf467a40678006 0xd2c513873303d2 0xc8c84c8083043e)) (q (w 0x1edc6988829051a 0x41c07b8b6b1b2a 0x27d44e785cd00ce 0x188c33d852305c2) (w 0x279427d82a50296 0x19e32f89ef0006 0x3df441e8c9b0f91 0x2ae404181830fc2))))) (q (q (q (q (w 0x166c01287f1179e 0x2eb2012c67b0296 0x1b627181e91d8a 0x1b8a041cec51455) (w 0x34c46eb87310a22 0x21a4414806d0d9e 0x940838b6b1b2a 0x273c337806701da)) (q (w 0x148c170875f13ea 0xa940a586230cf6 0x257c32f89ef09f6 0xc4f2815301b2) (w 0x27a43c5836a804b 0x270c4fe802500cf 0x964a18027049a 0x142c2938b530b35))) (q (q (w 0x54c01289db0216 0x9c3af894313ea 0x2492012c00313ca 0x77c1e984e3019e) (w 0xaac14f86790962 0x257c4f485cb0d2e 0x292432f88fb05ca 0xec8aa8e9d068e)) (q (w 0x301c585873d1dbe 0x27944ff80df1406 0x270c1f7875f13fa 0x7e46e740cf8e3a) (w 0x6043f68a151936 0x1ccc7c940d98cf6 0x22ec34e849311fe 0x188c33d8dd9142e)))) (q (q (q (w 0x10e48fb82f281db 0x4d410e415385ea 0xbd417987cb089a 0x24a44d541358282) (w 0x33e4e189ff019e 0x249407683b108c5 0x273c06c81e90c06 0x17342e5864713ea)) (q (w 0xc4f284fb0ba2 0x26c13440d993fa 0x249423184ed00fe 0x1374473833903d2) (w 0x172c32380d90932 0x27f433d811512be 0x341c21c892481b3 0x1ec4076804509c6))) (q (q (w 0x27d44e79091042a 0x13ec2e885cd0a46 0x41c4fe800313ca 0xbf45db416781ee) (w 0x19ec6cc8a27114e 0x26c065417789ba 0x118c276847100fe 0x5dc0f4892500ff)) (q (w 0x3640b3849911ce 0x172c323852307de 0x4544af866f168a 0x27f432f89ef0cf6) (w 0x1fe1f7807e8137 0xce40bb821501d9 0x1fc49284e303d2 0x27d44e7809b0b52)))))) (q (q (w 0x17442e586470a46 0x173433d811512be 0x27bc00189e509f6 0x318203fc9fd0cbe) (w 0x1ab461f88c30e5a 0x1c7432381410a86 0xfbc03f85cb0c46 0x944d880cf1386)) (w 0x27bc013824d0c8e 0xc4f289430cbe 0x7f93fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1122437),(1,1761333),(2,51177427936563469212387987540739776516),(3,1153027620096901277),(5,100609676443681),(6,117112150016204),(7,15101255893),(8,9408825852231861542964),(9,1116978479695929377),(10,9408839363030676545588),(11,9298276022415903875125),(12,972895730904744068),(14,4686035991408583024669),(15,1261025489527685125),(18,9150666008037685649461),(19,1144050660901322805),(20,140202833797313),(21,38387564191842029173121079),(23,12953264180),(24,46691689215361719137991076747621433364),(25,104465954168967),(26,972878685119127702),(27,990895282651873413),(28,9408920465211793801364),(29,16980385985),(30,38388006850642804067246100),(31,139103322218702),(32,9445602261634724896913),(33,614065413200891307575592263745),(35,12483674284),(36,1945623764205535252),(37,12953460911),(38,11601929382714265939000422430406207455094871834653),(39,8782545832198088765692615363829798),(40,459410047710519335),(41,869299194305052825),(43,139100503253044),(44,8458074323888633480603781931827229),(45,16979255381),(46,15101280465),(47,1148524020133584948),(48,14429905049),(49,37782068079683264107937804),(50,37782658542151550118395921),(51,1148554258717089888),(54,2535581007549913520267016389443601),(55,11611185204),(56,16711622708),(58,10268778631),(59,16711688377),(60,1122439),(61,118209782014004),(62,12953575596),(63,614090802893723069976767103029),(64,38388006967746293205229647),(65,37782916796577929712893974),(66,7140250064340820585500926894383129),(67,10268844169),(69,1187977),(70,1253513),(71,4612194980714980286481),(72,250089580634849888059726635013),(74,344406966341324140223095160666468404756612),(75,12282290311),(76,136347831378029),(78,114360820310149),(79,1153027619828400285),(80,65894131807251809006846087),(82,1148541614736203933),(83,1130524467246309524),(84,14093884491596093177907),(85,1535784104560721956),(86,1216014784571498502),(88,1076444433715691663),(90,140202162692253),(91,8191210147224778621060),(92,14020642457453907583005),(94,4649875533854591020211433216285087605102854188),(95,487303127007551872439725255637095915380780),(97,122060220342407),(100,633901773896676373164203671724),(102,8458458083185007224679361182638100),(103,42374172997506639050850192975834120217),(104,1117025213370048528),(106,25388807397082652425232390),(107,9002857885867223318580),(109,140204578291884),(110,631424381738394780109743702080),(111,8322211925),(112,8818516559115780128904),(113,103915527053364),(114,3800470679781909127175),(115,1112490274037334068),(116,959350843269857414),(117,1000352269977598010409147957277),(119,106115557081140),(120,139101174456467),(128,9002839868169239298100),(135,828757449729155124),(138,5030515464343879735484939076083737),(139,106115557081245),(140,9076653869361651695668),(142,84122639949876),(144,140200551833772),(145,139101174472878),(146,117107988783156),(147,76473708635032298984300631),(148,9002857885867223187508),(150,84122639835188),(152,117108257234996),(153,9445881515601102069975),(154,42373605023177790974885965358669438999),(155,140752589594829),(156,117107988668468),(157,139100905914420),(159,140200014749849),(166,9002857882567748780084),(168,9445881518899099713708),(169,631424381553886812475372052625),(170,1153061706769375416),(172,846777896022474804),(173,1117010915356762244),(177,7969952807730508144776),(178,57733181584621353059934344),(181,106115355779217),(186,76473708544966902567149649),(189,8117540287063797243956),(196,1139534415078260870),(204,3210116310531607601177),(206,9445602264933595480116),(207,1148557009375387700),(209,139103322169501),(213,7859141735599918260276),(214,1148541612991119517),(218,119861197504711),(219,2576175538829649066693219771400258),(220,16980549684),(221,8154397743111568760968),(222,12013690932),(223,1148536666665377967),(224,16443416628),(225,923341288241315988),(226,12416639028),(227,15503646887),(228,69293716905456990943825920168158445572),(229,77078097879507244091424925),(231,4686022490508392587311),(232,2576106205723566224386490624090137),(237,6896712543703238288210665618481172),(241,1585329197751181329),(247,7121298999747664085137),(248,118757524684948),(249,1148557009844174872),(250,76473819184913245789143092),(251,38386973832974677137874972),(253,2251609936497299083896645445173292),(254,15436906723),(256,13134644785966536368173),(258,1315079681447600132),(259,12953526324),(260,11074052148),(261,9408979020803647176756),(262,12282388532),(263,4612194978516762591264),(264,9298010295745312423989),(265,12819292332),(267,1148513574035103796),(268,7708107968795214513634915515801632),(269,66801010639403517983391877),(273,1324087980348203014),(274,1585329197751656527),(276,12282355879),(278,249),(279,77077876478042664596930735),(280,778587062603543563924094323620244463963240719766211731476),(281,38387453493361539004235796),(283,12550823988),(284,71633024271776728593596448),(285,15385147566805177770004),(286,103916399468596),(287,38387896287284599861149758),(288,9335043388883103547537),(289,1107991623890296884),(290,1515697),(291,1148555360443424943),(292,112),(294,2031718),(295,18611342099260499994968268333807779889),(296,4612122919274396745760),(297,1139516821147459636),(298,139102516387993),(299,15385147562958229348405),(300,107),(301,1098999269652897940),(304,122609976590540),(305,1148557008301686995),(306,17114325164),(307,18777495616067495222806128876532965422),(310,139100905775156),(311,1148557009844887648),(312,2292174755704676234238833057022001),(313,16442687540),(314,123709890871453),(315,9002857885867558862900),(316,12544902946952722399284),(318,241),(319,959372834509135924),(320,1139547610023633080),(321,9334921797192131969076),(322,8302034752147771941021),(324,38388006967742993730805780),(325,74357940746170611323273268),(328,67128305961886399807326534551321444372),(329,9408965512752537256086),(330,314468810091766587698415312928),(332,633901773896658350518551879890),(333,77681158625073229311574068),(337,1153027619828146228),(338,463918594066161671),(341,131957436235919),(342,1153061708514320556),(344,140200685838388),(353,11879702673),(354,1148513573028438068),(355,8215069165220513699564082417418244),(357,12953460909),(358,11879686289),(359,113811265822856),(360,9445881489759491203124),(361,172882219891467661308025227170367893020711),(362,12953460881),(363,16174817457),(364,16174686353),(365,508960088569397265),(366,77078097879504493567467677),(367,34712057837009096355254970493663254546509002539012),(371,4611978784842451255318),(373,1148524020133707828),(374,572004987136548893),(375,140200014716980),(376,9002839868169843277876),(377,1148519072331382916),(378,12953526455),(379,1148544913673560217),(383,9224385462233481183389),(389,614092010897349643391298748468),(390,12416639129),(391,1117010918040322100),(392,9335025395928627650612),(393,118208037281844),(394,633901773785977887723682725940),(399,93097618525725993520513029),(402,136903559790678),(403,1085480219870068872),(404,123709353599109),(405,614065413200886770986723483670),(406,14631444625),(407,1148544911525994548),(408,855785096552431766),(412,3579028655863706599444),(414,10268893316),(416,1022603762376758858507896021054),(417,9408979024651468054580),(418,11437661439067005837362),(420,846777895284154420),(423,14093884498193162969135),(424,1148557009375043636),(425,309519165960538665034744758289),(426,972894631258988697),(428,77380661380287484738863287),(429,1878069771674361924),(430,1139534415010627648),(432,9445746398265492545740),(433,140752589668565),(436,1396149423549374486),(441,999903583565996174),(445,13577312605487772475409),(464,262462633392378466706752110620),(467,4990076944340798125206684914917428),(468,13134590742771008184397),(469,1878069769794977812),(470,972878684850528308),(473,2031716),(474,38387453493357688700248089),(475,139101174472756),(479,1148536114828992564),(480,990910129816969268),(481,1013411081496887348),(482,19647332212729982784610326),(484,1135012671898640437),(485,2576138386119663353243921593606166),(486,869299194305118353),(489,34156213174251582665654304),(493,1720444884026351671),(496,12987016787980898770969),(497,972878684850675860),(501,38388006967746293205008432),(504,9002857887516893413428),(505,348491517940618170736226026941536013877432),(507,936843840786145416),(517,959351393092788276),(518,118211795263540),(523,19647258416744840498020384),(525,9002857885867223064628),(527,37783101318059662709923844),(532,959382179619577908),(533,5050877122664404126937432707620965),(534,886463604732787948947310821454),(535,123625283051928447866822660),(536,6937188265686821825131012254384150),(537,7969961814927749570612),(538,1753174),(545,1459212463857246212),(546,108210888628097960200814670),(548,1112492474402897972),(558,86321931657268),(559,13577312604388260847633),(562,1013428124195520564),(568,1148531717184864401),(579,15053020595190753755202),(580,562996687028002836),(598,77380661434360918514974908),(602,17614360242809067532637432951517421589),(607,3800421137435417001991),(608,140204377366732),(614,1153057859149947037),(618,74959894709606876055347281),(627,1112492474402766900),(637,4612194981816908029997),(640,21103786620222760761853058180589027350),(652,583943319131946469891125712304227435560966),(655,74357940935342691024519315),(663,1139527816062410804),(666,990910679573102740),(672,13208364209366274596947),(674,38386973832963681350492182),(675,1012719580079057849254460727304),(677,3579091736498079531030),(678,1139511871331786804),(681,999917878962077846),(684,140202229817479),(701,140202162692303),(706,14905446628856175190060),(713,4612122919273859915805),(715,999917878962077843),(718,1585329197751148561),(724,121510330744989),(735,139103053717710),(739,959370087072161844),(740,37783433354953239218593817),(749,1116971878934913049),(777,3210116290738384977937),(782,1022594089789506730268404990039),(789,1918659562391637983241),(790,1148539963320803478),(795,881497936505247464562423439365),(797,1603340847749865477),(799,1589817399853654021),(801,59243416400315122732539956),(808,117108525670452),(811,38385793119740276307787796),(815,2031845),(821,86321663098932),(822,111234309995293603084910637),(823,140202431127709),(824,7932928714642998607924),(826,38386973832963681350451225),(831,1130504672546816052),(836,84122438541444),(837,1148557009375371469),(841,950360687451996212),(842,628950013370527898150555066420),(854,7261734054629727131314445433454662),(879,123709823844559),(889,869295895434543239),(912,1974465),(925,34156213174254881670037540),(937,229),(940,5132063721736688662495436910100668),(942,1139547610023649464),(951,9408979020254428274903),(954,1153061708313116862),(981,1751936540138848260),(983,1769950938648330244),(984,1787965337157812228),(985,3763487110841554223108),(986,1751958533056086060),(987,1823994134176776196),(992,262474421489161483201370275844),(994,3547445),(996,2435051291319650533380),(1005,3318031),(1006,3547409),(1008,1540282755446136851),(1012,1153060608666992819),(1015,3449113),(1016,3514649),(1017,3547417),(1031,3350821),(1036,14499618272979467206722),(1037,1783483730447679532),(1039,1819512527466643500),(1041,14942340130748496445506),(1048,18135842874288826065534996),(1053,3383607),(1058,3547447),(1071,3547457),(1072,3252549),(1074,3252551),(1075,4685968444562810036279),(1081,1896082519909613618),(1083,14610298737421724516418),(1087,277330608654923736974124138512),(1089,10330469431197724491796),(1091,2793793),(1096,1531270608053510173),(1103,508966138030858257),(1116,3449189),(1119,37783101291044111051563044),(1120,309521886228302928163606331430),(1127,67132261031769992436841700808414363654),(1132,3481969),(1139,136354073264332),(1148,29319919505397767626555414),(1149,633901773896676373164203933900),(1155,3383655),(1177,136349710737540),(1190,2150175607069896720337864199553028),(1192,65289632094028340084744325),(1201,1103486374659940518),(1206,999912929481638033),(1211,631425893449098665299034153170),(1212,828762948495523990),(1220,7637807827212045525128),(1241,9297978754048064987190),(1246,14905446628856040898589),(1251,9445881522749001294017),(1269,3579091735399373602836),(1281,141295700901952),(1287,1540282755446382614),(1288,231),(1290,3416421),(1294,3383639),(1296,18740379584583234373206036),(1298,3416445),(1299,4612172460518827065376),(1302,37783433323428041827393568),(1308,1148555358832615535),(1309,13245334262553636167702),(1317,186922815889428),(1320,3383679),(1328,12416393280),(1329,15237506057473787895815),(1331,20771337609743961784390301034488209425),(1332,262470492037476332793191841836),(1334,1612349146651205702),(1335,14563876948),(1336,14563311640),(1337,14563876960),(1340,1245208),(1341,11363649242107862032389),(1344,423386199433068564),(1351,4686022494356415168544),(1352,314473646385412920766806753312),(1354,9150269676428479438901),(1358,1736788),(1364,1148519072331514006),(1365,1490998),(1367,3416405),(1368,2892117),(1370,3579091736498885148704),(1372,3514721),(1373,3579091724402780667936),(1380,1391681011582509109),(1382,3449173),(1384,76169411036720840517574803),(1388,12416393268),(1391,15237582613718174720022),(1394,1835104),(1399,255044968012293734397450125334),(1400,14093884491596093440062),(1404,123709353992340),(1405,34155954870289456265691158),(1406,13208377720165357772847),(1411,1116976830227316788),(1413,16980549716),(1421,1153061705292906672),(1422,1117016417478811854),(1424,1000352269977598010409483690016),(1431,3416373),(1437,435580207154399965940830382033066233430045),(1438,14563876950),(1440,14647106643980540108804),(1442,117110270566547),(1447,4686036006804967432272),(1449,3514709),(1453,3568273057008844520987282489614878585668354080),(1455,3925366735148544090211014647609288722236047389),(1460,38388006967746293205024816),(1461,15089733919008555704326),(1462,15237402456538739040278),(1468,3121509),(1470,1711436585461653564),(1476,4686036004055584063548),(1477,3121463),(1479,1855518784765788192),(1481,3121473),(1483,2150098845719558013830939430526982),(1489,3456759802611396243640586916833859183545827332),(1494,4612235516962065334352),(1495,188574633771068),(1496,4612235510914549776416),(1497,4612235510913610252320),(1498,1387141674270367780),(1499,1878069771338817572),(1502,1540282755445891091),(1503,139102919516317),(1504,11806488200064608370720),(1508,33853833920188962826453008),(1511,3514711),(1512,8523224525002509697087),(1515,3579091724402914983968),(1518,1540282755446382662),(1519,4612235510912603635741),(1524,3136315805293932101652),(1525,37783433354935644885319712),(1527,959367885968556165),(1529,14020088513050473668653),(1532,1103503968993730758),(1535,562996687028002841),(1539,139104865665236),(1540,9076766459352336187455),(1551,1878069769795043388),(1553,4169450602749797728288),(1554,1103486374928408733),(1555,1112493574183149725),(1560,19647332181191590783664148),(1562,38388006967746293205286972),(1572,19647258394216945212899336),(1580,37783433354946641343520793),(1583,4686035980413802307616),(1585,1148555359906676919),(1591,75566940623001156706558099),(1598,1711436586065731685),(1602,999903583431532686),(1607,19647332212727234408218646),(1610,4686035998006323953693),(1612,3579091735399373209620),(1616,1531271707766267929),(1620,936845491261546632),(1624,1711437685778686053),(1630,999917878962077875),(1631,465527215438950560121555613528082893783062),(1635,13577312605488041173069),(1639,38388006967746293205008422),(1642,1013431976446238877),(1644,106115556941876),(1647,972878685119127685),(1649,972878684850667653),(1652,1585320400316006417),(1657,14647012062339038109700),(1660,1153045214363582677),(1661,1148541614333493405),(1663,11806425149670160539665),(1665,123709823836305),(1666,37781330218940160975044630),(1667,9798992004),(1669,1135012671898640540),(1671,14942245541958624911366),(1674,1612349146651205670),(1682,1010265461698437987236072407072),(1685,1711436585461653587),(1688,123314603042287727034376258),(1692,58488181990140950046975194948603789316),(1695,9298194926832661831741),(1699,1013423726082072711),(1705,4686035998008270110752),(1706,572010485097414688),(1707,1396163717401862163),(1708,1396149973036507155),(1713,307041168527758110209454997532),(1714,140204712845505),(1717,1139531666433941652),(1727,14942159953224739758086),(1729,14094708658021262041135),(1731,936845490053587077),(1739,37782916742518788984291357),(1740,1585329197751574560),(1741,122060287959175),(1743,14020097521898996146236),(1744,108210667235642776568061984),(1747,11806479192864682352657),(1751,208915598368797),(1752,9150521906049991196817),(1757,11806353092076257116189),(1760,959372835784204340),(1762,11363757335096324431892),(1764,1878069770868924493),(1766,1711436585461194781),(1767,13134644792563942072388),(1770,11806479219254303629329),(1777,15385147566807593812028),(1778,968378385771675814),(1782,4686035980413466574877),(1784,5111771402567281864138860839272596),(1794,1139547059999326365),(1795,37176867309135595300978710),(1797,1950076232515371016),(1799,309517653216830649460676886550),(1801,4612235513113841639501),(1803,38388006967746293205090369),(1806,122408425186410819356295234),(1807,119688342092277903713206338),(1808,38386973864499874327928857),(1813,999919526551462030),(1815,7969952807728763314312),(1819,563012080190726176),(1829,9076798002693817385110),(1831,1612345298024800335),(1833,927853683961716870),(1836,1531279404347629573),(1839,14020088513050138124341),(1842,968375087236694163),(1848,8301994186211859808392),(1849,38388006967746293205024828),(1850,972878684850651281),(1861,38387564223370526038982704),(1863,3579091736498884837398),(1867,4686035996356855111709),(1869,37782510954692559136620573),(1873,4612235510914549817373),(1874,1459212463857246217),(1878,208915598630972),(1882,118759605084295),(1885,202866405539872),(1891,37782510954693659118010390),(1892,1148550409084141744),(1895,140752589545625),(1913,29319919505398866802827289),(1919,1884262),(1921,16913473660),(1924,436899197472735254),(1927,138552828133500),(1930,96718751551107551914565649),(1931,3579051193653321211926),(1932,1585320400517308441),(1934,67),(1935,1531270607113789465),(1938,38388006895679900658098201),(1942,14352044306644888641580),(1944,1013431976714764433),(1945,63145470000283397004500115044417675293),(1951,1153061708313141438),(1953,9335178530960543547549),(1957,1867876),(1961,77078282130749906077515828),(1967,19647332235249081641074710),(1980,115457101809195093984813111),(1981,139102651064525),(1985,118761685901447),(1996,14631420108),(1997,1153061706366836926),(1999,11437553318590417354774),(2001,1108007568621101203),(2004,16644120592),(2008,4612172460519565484064),(2023,11806479192865823432736),(2028,8523251547150365376678),(2030,4686036004055785652256),(2031,186922815889476),(2043,828746454143238289),(2074,75566940623003356736667826),(2088,1657386790648406055),(2091,1711436586065338413),(2103,15237573608719084118071),(2111,262470492037476332790507159556),(2120,119687567288493311217205314),(2122,120960574496901),(2128,14093884498193834369086),(2139,972878686863958152),(2143,1315079681447600149),(2144,1603336999258267693),(2152,11806353092076257017881),(2159,38387453493357689371549721),(2169,15089828501747556081668),(2202,14093884496544365289527),(2209,15237452002731642806327),(2216,1148522920622260288),(2240,9445881505702410117273),(2242,981897979001675909),(2249,1711436585125814325),(2252,14905446628856040955950),(2259,8855513642150263242902),(2260,13134644792563807584292),(2267,1013431976714248337),(2276,11363649248705133297709),(2299,136351724003460),(2301,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c2d491f71311 0x257c7d4815305aa 0x1b4041892503be 0x197c4f7867b07de) (w 0x1b64fe800313ca 0xc4f281351385 0x1cb42718bac8107 0x16a42388293124a)) (q (w 0x50408a895f0106 0x1c744e183ef00da 0x27bc32380cf0cf6 0x1fc4fe80030cbe) (w 0x9c12680251362 0x9c4e180671286 0x27bc1bf8b7c80cf 0x249417a8753079a))) (q (q (w 0x26c41f789fd0b3a 0x37c4e18027004a 0x2d4c4808aaf114e 0x142c4a1810b0a4e) (w 0xc4f2806713b6 0x3cfc15580dc80cf 0x270c3c583ef0bde 0x19c4f482dd0c8e)) (q (w 0x93401289b10e3a 0x542012c0271386 0x17441178a6904ba 0x19e38c86010b96) (w 0x20c419c83d504cd 0x1b617081eb1442 0x227c45887c91c15 0x121c698867d0c1e)))) (q (q (q (w 0x1b408380f716d6 0x197c4f78f0903d6 0x2bec4fa89cf054a 0x26c40a58a1113e2) (w 0x250c4fe802503d6 0x233a036c00313ca 0x241c531885d1b42 0x1fb43f587f1165e)) (q (w 0x2f3c218407f8302 0x29b468388c9089a 0x257c3e080450b7a 0x41c08180f716d6) (w 0x121c411807f01e6 0xc4f289f5139e 0x148c585865f13de 0x137475d8cc680ff))) (q (q (w 0x1734631869700fe 0x1cf463789ef0b96 0x7f429189ff1616 0x2bec38e86470cbe) (w 0xc4f289fd03d6 0x1fcc3e2831e80ff 0x144428988b10f82 0x152c74786090dc2)) (q (w 0x117c3e4408383d6 0x23640c2801f177a 0x22ac22d87f3143a 0x182447c88b1114a) (w 0x1fc041867d09ba 0x27940f589f5139e 0x197c4f789fd0006 0x18dc663894c80ff))))) (q (q (q (q (w 0x241c3f98a1511a6 0x1ab434b88cb1186 0x188c2e5854318c6 0x10040a281490282) (w 0x88c3608d148107 0x46642218abb0c66 0x43cc3db8869102a 0x28544838da10c6e)) (q (w 0x229c452885f0fe6 0x27d44e786091162 0x188c4fe852303d6 0x5140a4865f13de) (w 0xf4a04dc00313ca 0x19f426e84c11472 0x1fc041809b0932 0x27d44e789ff0e7a))) (q (q (w 0xc640f5800313ca 0x1fe32f89ef13fa 0x1f1453180050a31 0x240c47b8901051e) (w 0x1a5c72f88c117d6 0x10043b987750e5a 0x7ac4fa89cf0b96 0x19ec00189e50e3a)) (q (w 0xe4445f820309f6 0xc4f283911d8e 0x34c4513400583d6 0x3ec4101800521e6) (w 0xe4433d88bf0f52 0x197c4f7807f0e8e 0x10144fe89f5139e 0x7ac00189e50c02)))) (q (q (q (w 0x276c5ff80de800b 0x2794036824d000a 0x9401389430006 0x19bc02e8cfa800b) (w 0x15c414c405d8656 0x1cf43bf85af04c6 0x27fc0a5805c80db 0x944d8894300da)) (q (w 0x27a4013800313ca 0x14137405d800a 0x2c7202ec02700ba 0x140c036c6190376) (w 0x19ec1a989251f52 0xe42b889ef01e6 0x27f44a185ef0cbe 0x144f48025004e))) (q (q (w 0x1b2002c05d13fe 0x2a5401240278bde 0x279400289db01be 0x36c2002c27d0006) (w 0x1092012c50505b2 0x2c6c1fa804b0246 0x4bc499405d8f02 0x2984036c193032a)) (q (w 0x1fe0028579011a 0x20e00189ff180e 0x27c003804b022d 0xb2c1b982108137) (w 0x2c6c04d84250556 0x11a04fc3f50eea 0x15e403640cb8596 0x240405c40cf800a)))))) (q (q (q (q (q (w 0x2794285889116a6 0x23406789db0006 0x80453440b9800a 0x188c8378afd0752) (w 0x22e412680d9920e 0x19ec3a788f711fa 0x17342e8875313de 0x279428589f5139e)) (q (w 0x26c3d0813f1362 0x2e44af87470c02 0x27f404680cf13b6 0x270c041800514c2) (w 0x89420f40b98006 0x307c4528ead0e9e 0x44c4498a1d144a 0x279405c8a81141e))) (q (q (w 0x23406789db0006 0x20c0028a6113fa 0x276c537806c8173 0x1b45d78a0e80db) (w 0x3b2450085d30e5e 0x3b62bc8e2e81bb 0x2e416b808d01b9 0x1400189e514c2)) (q (w 0x1b205cc0831386 0x23400189e501be 0x2643a740dd800a 0x3cc5258b531202) (w 0x279406789db0316 0x1404681410006 0x9f44fe40cf81ba 0x1453080cf01bb)))) (q (q (q (w 0x1f405b40b98172 0x1de40588c84816f 0x11c4af8c270c5a 0x12c165839d01b6) (w 0x17421089ff05aa 0xfd4002837f14c2 0x174c500805d9386 0x2e400189e50b96)) (q (w 0x1e84530809a8163 0x1d1c00289c30c02 0x2e4041839d12be 0x68407981c28137) (w 0x142c02384e313d6 0x130402582cb124a 0x17402983cd00da 0x27f41bf8a61011a))) (q (q (w 0x14058800313ca 0x2e4041839d12be 0x9f44e1809b07ea 0xf5c170804c80a7) (w 0xd5405388fa809b 0x1344af85bd0256 0x1e9c2bc865f13de 0x144fa89cf13fa)) (q (w 0x174c02984050c02 0x27fc5858c071402 0x9f400189e501be 0xc040a780d4809b) (w 0x7dc3e285451b8a 0xe447bc8e971222 0x5e417083d7009a 0x28042e98053000a))))) (q (q (q (q (w 0x3a2026c00313ca 0x16f4120405d823e 0x276c537816280db 0x27d44e781ed052a) (w 0xc4f28a0100a6 0x26c4002808d061a 0x46c0124083809a 0xa2417689fd12be)) (q (w 0x64c0798a6f01be 0x57c04189250316 0xc34500800313ca 0x14046804d1362) (w 0xf148e48584809b 0x208c42b8b41165e 0xb840f28b3b2122 0xc9a041c5d10b9a))) (q (q (w 0x69c02388e70146 0x75c0e980b3034a 0x469a043c08712da 0x1bdc8c08c630da6) (w 0x71c38e8401066a 0x26e0af830d1552 0x28e0f285931569 0x20a058cd9916b5)) (q (w 0x21741018ab91b32 0xe3c1708415082e 0x208c08682908167 0x17341c782e10106) (w 0x2e8c12640838ba2 0xc0c53d80fb0173 0x217c42287c51b76 0xae40418d991162)))) (q (q (q (w 0x27944fa89cf0166 0xe3c4d882e10006 0x1f8405c408380a6 0x28746dd91c914f6) (w 0x229442f88450f8a 0x27944fa89cf1162 0x14c1c782e10006 0x27bc4d880830c12)) (q (w 0x382041c9fd0cbe 0x11341e787751f36 0x239c0a089331a0a 0x7c44ff87a90982) (w 0x4ac12a83550cde 0x1804046808312be 0x26c4029804d080a 0x2f7a041c0050af2))) (q (q (w 0x208c53485850e66 0x20e13e80828167 0x239c499844d12a1 0x4ac1aa866f03e2) (w 0x7b40f2892512be 0x14c00285790106 0x2e4c16f4083809a 0x2c205cc391082a)) (q (w 0xecc12b8857114e 0x17342e880b90566 0x122408989f5139e 0x276c06f89b11c6e) (w 0x14c00189e50106 0xacc5a0881a8163 0x2ec455d8ec70e66 0x27d44e780b11c6e))))))) (q (q (q (q (q (q (w 0x26c424481130722 0xc4f280df00a6 0x3f7a058c08313b6 0x93c47e849b159a) (w 0x105430783d10432 0xe4442b88a71f9e 0x2e62e885cd01be 0x289460f82570391)) (q (w 0x33e24481130722 0x33c45380b90c11 0xb844fa89cf0162 0x276c06f80531362) (w 0x2c600189e50106 0x27c4837905100cd 0x149406c843f0c5e 0x13c56688b9176a))) (q (q (w 0x240c47b88fd0f8a 0x95c33d88d52326 0x142c02689f5139e 0x276c4d880df0722) (w 0x101430087a913fa 0x17340418c0700a6 0x180c00189e50ba2 0x21ca033c3b30162)) (q (w 0x1ecc69886490e62 0x23f40a7842f009e 0x2f7411286051206 0x224c4539193141e) (w 0x142c17082570cf6 0x122408980ff0722 0x27f403383b301be 0x276c4d889f5139e)))) (q (q (q (w 0x14c00189e50106 0x55c1328086809f 0x1414044802507ee 0x249402780d10bea) (w 0x301c00b80b103da 0x13400289b10106 0xbca00bc00300a6 0x140af830d17de)) (q (w 0x3a6a012c017009a 0x4fc4af404f83ca 0x13c2e5809a80cf 0x276c06f8017009a) (w 0x14c00189e5004a 0x1340028067000a 0xf44f24017802e 0xec4ff81110006))) (q (q (w 0x9600b89e91386 0x1e2c17b85ef013d 0x1fc4ed80251402 0xec0028a6112be) (w 0x9600b89e91386 0x298401a8cdf1265 0x5c0028a73000a 0x964e18721004a)) (q (w 0x33e4767813711cd 0x2bc04a40358afe 0x195c15782bb124a 0x96c84a80f300ba) (w 0xd43d18b0b0b5e 0x257c1c789fd0a46 0x5c4f48005080a 0x7406f40359402))))) (q (q (q (q (w 0x2804046803513b6 0x94001800513ca 0x215a00ec95f1362 0x7c46ea80f30476) (w 0x42548db8933124a 0x1d4c4f7867b0afe 0x27f4002801713d2 0x249412282ce806b)) (q (w 0x17442f81951baa 0x2c748c98d471206 0x1d4c4f7867b006a 0x2342bf85ef13fa) (w 0x944af81f313fe 0x5e400b801d13d2 0x2646cb4035800a 0x7cc4ff803513b6))) (q (q (w 0x140bc895f003a 0x27f44d882e1002e 0x24cc738401d804a 0x27a400289db0652) (w 0x2b246e24035802e 0x15fc4d881f101e6 0xf600b89e9000a 0x1366cf8b8b1f3d)) (q (w 0x32fa027c48901bd 0x28946e48bcf1d5a 0x37c285883d1086 0xdc1e480ba80a7) (w 0x3cc44738e531c56 0x142bf8cd50dbe 0x14201bc01713d2 0x28748e485491746)))) (q (q (q (w 0x12cc48188f70f8a 0xf3c01b82752326 0x3fc02983230642 0x142c4fa89cf009e) (w 0x24cc00d815d00b6 0x5040268a010bde 0x27bc202867b007a 0xd406f83910ea6)) (q (w 0x279400e8005011a 0xb8401289fd0006 0x9f400b89e91362 0x15fc04690b68007) (w 0x27a40028003061a 0xec4e14003802e 0x8b4001400593fe 0x403c8d068007))) (q (q (w 0x5e0b78d068003 0x5bc17981691a0d 0x1734128401b85e6 0x9601d89ba803b) (w 0xcca01ac35d13b9 0x944f340378452 0xf602580ca804b 0x379201ac03513ad)) (q (w 0xb0c654404d8426 0x19bc036832d009f 0x4dc1b040518116 0x282029c57106c6) (w 0x16e6c38d0700e6 0x98202ec32d02d6 0x3417f40678bf2 0x15c457c86df014e)))))) (q (q (q (q (q (w 0xcb402d400d8b62 0x3e0c2cb8d0680b7 0x16fc22681b50bf2 0x157c6b585390b4e) (w 0x1b67bd87070a2a 0x1ce001826d1e85 0x1fe0f5814b0671 0x20e0de81250201)) (q (w 0x20a043c00304fd 0x2db45c740838006 0xc3c582d08113 0xc4c00c85a88117) (w 0x66001851502f6 0x25600185b102f5 0xafa04cc9011e65 0xc129409b905a))) (q (q (w 0xc1898bbf00ba 0x27e6cc827080bb 0x366478f88871675 0x51c3e4863f0046) (w 0x7ac44181870286 0x21744588b5e8047 0x7ac01187f10fe6 0x28672585548047)) (q (w 0x29e001823d07e1 0x402057c00301ad 0xc08740b18006 0x2ee00181188173) (w 0x532065c0030251 0xc0ac40cf8006 0x356001865081a3 0x49206bc0030239)))) (q (q (q (w 0xc09640d98006 0x386001813881b7 0x812074c0030379 0xc0dc40f78006) (w 0x3fe00181c081f7 0x8da080c0030419 0xc1db41038006 0x42e001826c820f)) (q (w 0x2c1a086c00304e5 0xc13b410f8006 0x44e001828a8223 0x3ba071c00301c5) (w 0xc17540ef8006 0x45e00182ee822b 0x4ea08cc00305e1 0xc13c411b8006))) (q (q (w 0x47e001830a823b 0xc42091c003061d 0xc18941258006 0x4ae00183148253) (w 0xd0a096c0031ea5 0xc1a8412f8006 0x4de001819e826b 0x6aa09cc0031ac5)) (q (w 0xc1d6413b8006 0x50e001841a827f 0xf020a2c003077d 0xc20541498006) (w 0x53e001840c829b 0x10ca0a9c0030851 0xc22441578006 0x57600181f482b3))))) (q (q (q (q (w 0x85a0afc0030415 0xc27341638006 0x5a600183a082cf 0x171a0b5c0030a99) (w 0xc02f416f8006 0x5de001862a80bf 0x19c20bdc0030c85 0xc33f41838006)) (q (w 0x6360018692830b 0xa6a0cac0030d29 0xc6e041978006 0x67e001852e8337) (w 0x11720d0c0030545 0xc09841a58006 0x69e0018cd88263 0x19aa00ac0030029))) (q (q (w 0xc02c41a98006 0x6ae001846480b3 0x1c2073c00301cd 0xc01740718006) (w 0x6be0018ad8805f 0xa0a0d8c003040d 0xc10441b38006 0x2e001800a836b)) (q (w 0x1ba0dcc0030389 0xc1a4406f8006 0x676001819c8377 0xb120dec0030561) (w 0xc1d341c18006 0x15e00180568387 0x42fa0e2c0030785 0xc03d41c98006)))) (q (q (q (w 0x74e001824280f7 0x420eac003065d 0x35c0c740038006 0x3ad409f833d1a0e) (w 0x257c0098dec8023 0x75e038875c81af 0xf5c41d83450681 0x340c167803e83b3)) (q (w 0x2f047d48925055e 0x270c0d180131e2a 0x27fa01dc1790076 0x2340e2403f9e06) (w 0x301a0d1c943035e 0x27920e2cf0f045a 0x1ac0be41e1864a 0x2fcc40f84b50f6e))) (q (q (w 0x1fbc1908d590db6 0x87c110883b144a 0x323c42a885710b2 0x79c17382bb0826) (w 0x5f60f38e3680d7 0x5f42c28d0f17d1 0x52c28580df054a 0xa44e1417d83ce)) (q (w 0x22940ed860e8053 0x341a0edc7eb110a 0x79e0a7855f1b36 0x660a7855f0031) (w 0x3dec06c806703cd 0x32544ff406780da 0xf5c00c806712be 0x664f289db1362)))))))) (q (q (q (q (q (q (q (w 0x3fc0b781431a0d 0x3640708d0680db 0x6e403d811301b3 0x44e0b9872301fe) (w 0x384058c1b50161 0x46c03641e781fe 0x84c1988229012e 0x1b60dc810100ae)) (q (w 0x44c4e1801913d1 0x11a00cc9e513b6 0xb3416180c90e82 0x16c064c75301f6) (w 0x44e5df810b0252 0x31c06280690159 0x4a45df805a80d3 0x2b60d7801080b7))) (q (q (w 0x16a062c9430ada 0x354c1bf89ff0192 0x27c20940c797ae 0x24041c2885f1572) (w 0xf5c6588c5f1206 0x27c08989fe813f 0xb6c49280c70baa 0x3c7406e86bd0f4e)) (q (w 0x7ac6aa89ef13ea 0x26c41eb875f13d2 0x18fc674409f8ea6 0xe0c4de8a690f6e) (w 0x8c40e840c783d6 0x3261eb8e2103d6 0x29a40a3843f1e2d 0x31e1c98383018e)))) (q (q (q (w 0x2abc3f78ab90109 0x21642b885910ba 0x31c4138023057d 0x2142098d830f6a) (w 0x356406483830726 0x17540ed883b14a2 0x27c4af91fb1c42 0x3140bc81eb1aaa)) (q (w 0x27d44f789e907ae 0x1d4c78e80191362 0x36c68340239386 0x341c05c8212813f) (w 0x4040b98129066a 0x2e603d81b90e46 0x3022030c0611285 0x26a062c7230202))) (q (q (w 0x10441a78e1d0182 0x2ecc42b8909093e 0x1cbc1cb83ab00c6 0x15c4f889ff036e) (w 0x60c10981c704ba 0x3147108173066a 0x6e405c895f23f6 0x27a4005806102f2)) (q (w 0x9644e189cf13de 0x6401181010e46 0x108200cc9e50ea6 0x12c011c1a700fa) (w 0x1e540ce4047808e 0x342025c10705ae 0x26e6838061836a 0x1bc3d082d70045))))) (q (q (q (q (w 0x38403040c1800e 0x5640e140619a0e 0x26e0d4809a818f 0x6c404381a70181) (w 0x1860b78060810f 0x30628a855f0249 0x18e1cf809300c5 0x1bc34687e9015d)) (q (w 0x6c43ca804b00fa 0x4f2025c10701f6 0x40c07881b30286 0x24e08380fb005e) (w 0x24944808ab90b39 0x1af43d081a118fa 0x250c4f7875f01ba 0x27a44ff872f005e))) (q (q (w 0x32600c87530362 0x344081806f008d 0x276c64c80f30366 0x1b640d881070182) (w 0x7a402e8924808f 0x31a02ec02f1286 0x172c0b880b700de 0x3ec02e8047016f)) (q (w 0x41c0b5809b0012 0x3244f289e90362 0x2a444f840478032 0x27f402e81751422) (w 0x11c05b804b13d2 0x3ec4f2809b0012 0x640d8816b020e 0x1fcc06640478192)))) (q (q (q (w 0x8cc45888a70d3e 0x250c0ef89f50c12 0x1763a989ef005e 0xf8470f88650859) (w 0x22145578907114e 0x250c4f789f5139e 0x26e3a985d5005e 0x27bc45289070859)) (q (w 0x56405040b78ea6 0x34c03e81cd04f6 0x24947d481ef09aa 0x2dc307859d09ae) (w 0x10fc2848e1f10ca 0x273c04d8f1f0a4e 0xbc4a181df13ea 0x17542e5803d13de))) (q (q (w 0x41c0d889e500ba 0x276c04991fb0ea6 0x27a402589fd00ce 0x6c4064802f13ca) (w 0x8b4023895f0032 0x5c40d480ce8033 0x250a023c553197a 0x8a44bc404b835e)) (q (w 0x6e4019405d8372 0x25c08d80608067 0x3f62033c1b90452 0x7ea03ec9f10426) (w 0x2a3c2a58367073e 0x3c247638a2d1aa6 0x24e39785d303be 0x23641bd8e751249)))))) (q (q (q (q (q (w 0x174c34c8af1121a 0x37c538824d07ae 0x9244a181311386 0x437a04dc0190096) (w 0x7ac0a586750a02 0xf5c12480190ba6 0x37c4ed89c30136 0x2294304409b8032)) (q (w 0x6e400585d30c3a 0x27fc033805700fa 0x270c08082490372 0x276c00c809b1362) (w 0x3b203ec01901be 0x257c1bf806100ea 0x270c1eb8ea31712 0x250c1d9804b0cf6))) (q (q (w 0x270a03ac72f0ba6 0x92400c80751e4a 0x2f444f8407580fa 0x32c1bf8c351712) (w 0x257c09d80d50452 0x26c475181010372 0x1d41d9867b1386 0x1cbc12480190ba6)) (q (w 0xeca03ac0ff00fa 0x3f72015c9db0056 0x19ec4e189b10016 0x1f403a802b0766) (w 0x8b412480190ba6 0x257c34c83b480eb 0x1f612681b1033e 0x1f44d880670de5)))) (q (q (q (w 0x250c4ff810700c2 0x6c401782490032 0x250a033c22d00ea 0x21c4af407d805e) (w 0x1d7c4fa89ef0126 0x19c03e814b0e8e 0x1d4c03a8f1d0032 0x66c2e4895e810f)) (q (w 0x21c1d9867b1362 0x92400c85d300fa 0x8b4033872f00ea 0x6406f8a9c80cf) (w 0xbc53c408780ce 0xbd402085da805f 0x17244d8895f1fba 0x1e8401583b30cf6))) (q (q (w 0x1d1c35e85d30ebe 0x19c043802f0e5e 0x8b400c824900ea 0x1c4140401995ca) (w 0xbe1f1818e8057 0x4c400c8575035e 0x3606a800c8083 0x4ec5a2801700b9)) (q (w 0x1a2200bc10103ce 0x40d2033c19319c6 0x5b4732815d038e 0x15c0a18d070a3a) (w 0x40439181b900f6 0x46a03ac75301f6 0x15c03a804d0452 0x3bc030404d8202))))) (q (q (q (q (w 0x1d606c818880af 0xbe2ba8131005d 0x62020c0411285 0x47dc036407b801a) (w 0x3544af406d83ce 0x3fc1bf83970196 0x464568814c810f 0x3fc03080d91a0e)) (q (w 0x6d48fb409383ce 0x6a40b380d10176 0x258c058409b8066 0x38c02e822923ee) (w 0x404019809b0352 0x1f603e89c28137 0x2b42b2857f1271 0x28611689430032))) (q (q (w 0x55c033813f02b5 0xfc01d80a080cf 0x76201dc2490032 0xec42a8a510152) (w 0x642b283d70492 0x35a01dc9b1049a 0x1d1c3d18019099a 0x1d7c20282490d7a)) (q (w 0x28401d89b102f2 0x13601f804d0077 0x2fac1cb80b912bd 0x1cbc00581b9018a) (w 0x1d4c12489ef0cf6 0x3c0a005c03b009a 0x8b4005403b83ae 0x202407b400b886a)))) (q (q (q (w 0x1400c404d8f6a 0x2c012803b0016 0x1d4c7a540258032 0x28611689c28077) (w 0x393c33683db017d 0x241c52888b911b2 0x2d3c47b88fd11fe 0x1a6411689f51962)) (q (w 0x2a6124803b0c46 0x26c40548a111dfd 0x48a054c025045a 0x2c18c80a1045a) (w 0x10ac01240a18152 0x1dc0f0824913c2 0x6400589bb13ca 0x132005c7530142))) (q (q (w 0x1c40254025805a 0xa0401789428097 0x249203bc0190096 0x1fac15d8adf024e) (w 0x2bf45cb81811862 0x3c7434c86231476 0x52c1eb89f50076 0x10140ca801312be)) (q (w 0x5e43af82490d7a 0x2c4d88075008a 0x1a641e587530032 0x4c50889f100eb) (w 0x26c40a5819512be 0x2c35e875f00e2 0x1dc0bc8249080a 0x1d412440a18ea6))))))) (q (q (q (q (q (q (w 0x27c400589b10296 0x67c4af80131422 0x1dc0bc80a10502 0xb43d740758032) (w 0x355c6e786351102 0x384c4228a1509ca 0x8fc48889090576 0x18041eb913516d2)) (q (w 0x20433d872f0032 0x385c22d86230d32 0x2aac03bc00b0492 0x1d401f803b1e3a) (w 0x1964017893c8143 0x104050804b0032 0x4c1cb8bea805f 0x26c41eb807b12be))) (q (q (w 0x19ec39780710083 0xec1248075007e 0x102038c02f02f2 0x1d401f867b0e5e) (w 0xbc0bc803b0492 0x46a45bc8d9e8083 0x10f406581ff06fe 0x25429a86fb031a)) (q (w 0x3fc12485b101aa 0x383a03dc0190ae6 0x1dc4ad8d3f03ba 0x19ec00583d70296) (w 0x39ca04ac249007e 0x333c1f58e1705a6 0x2544d989af135a 0x1c4020865900f6)))) (q (q (q (w 0x92403a803f005e 0xbe01d8f1d0016 0x27bc01f80770499 0x2c29f8c071362) (w 0x8b43a9802f1e3a 0x140158034805f 0x6430080df007e 0x9439d40058016)) (q (w 0x9612486991d16 0xf3c85080591211 0xe7c01282af0842 0x6c44fa837f0716) (w 0x27bc0e7867b1386 0xbc002872f0492 0x21ca012c7531362 0x23f418d89070a82))) (q (q (w 0x39cc61a8ccf11ee 0x1a6431180251b3e 0x26c4397800b0492 0x1d4c017800513de) (w 0x64006895f049a 0xf3c0b48e72801b 0x924011842104ba 0x7fc0534023834e)) (q (w 0xf420e873b184a 0x73c4338023055e 0x19ec39786990c46 0x6c400380050492) (w 0x31644af824d034e 0x19ec00689db0a16 0x270c4fa89b113de 0x14397800b00fa))))) (q (q (q (q (w 0x8b43a98249005e 0x4040dc806c800b 0x37c4ed803f000a 0xf3c73940078016) (w 0x284404989f10066 0x1014043801723ee 0x1c3a389ef0492 0x140dc810103ce)) (q (w 0x74c030400d8ea6 0xcc02e8056802f 0x344e183ed23ee 0x140dc810103ce) (w 0x242415980bc801b 0x39cc5b489c304ba 0xf3c1f682132142 0x68c62c895f0136))) (q (q (w 0x273c4fa80190102 0x924003867b0e5e 0x142c00281b913de 0x1d4c005800d13b6) (w 0x54a002c22d049a 0x64449981b5031a 0x43c0d7808d0af2 0x27a003c9430a46)) (q (w 0x30c04681911f46 0x1c6c2fd8161167a 0x71406f81af1402 0x1400389db1286) (w 0x3e642fa815e8017 0x1df409a82ad0b7e 0x4bc4ff400d8d16 0x660028a0113ca)))) (q (q (q (w 0x8e1fb82c302c5 0x183c49284d700b6 0x280409b89fd0b3a 0x144f281290002) (w 0x33cc360863a8003 0x4e42c2836921a2 0x151c43590c1088a 0x121c40c88771642)) (q (w 0xea457e81eb1046 0x450c09c40258c46 0x229c50a88a52182 0x2494157805a8057) (w 0x4dc4fe8cff082a 0x92017c0051402 0x28543f9802b0a1a 0x445888a7108a))) (q (q (w 0xbc4ed89f51e3a 0x1dbc4f481eb12be 0x27f44d88afd0c8e 0x27fc0058019026e) (w 0xecc31189e51402 0x12ec11c4025800a 0x1364702864d0eb2 0x101401284b30d36)) (q (w 0x27a40f5810d0c46 0x4dc4fe86470ede 0x279450083b30016 0x144ff895f0216) (w 0x232455c8000804b 0x27a40f5895f004a 0x2c09b86470ede 0x144f28a0113fe)))))) (q (q (q (q (q (w 0x396401080aa804b 0x61c0a382c70882 0x41407580311106 0x26c44fa8f1d004a) (w 0x1dbc4f481eb13b6 0x6409b89fd0c8e 0x28044ff83b30016 0x257a010c00513ca)) (q (w 0x21740428ab90002 0x1dbc4f481eb0042 0x2c1d98647026e 0x27944ff8a0113ea) (w 0x6002801913b6 0x14fc603800d1401 0x19e444f400d800a 0x3540288073124a))) (q (q (w 0x301c500873d12be 0x27fc00689fd0a7e 0x1fa00cc0050002 0x3ac59d8d7f09ba) (w 0x3d469c402183d6 0x2ae4441801f1b32 0x8442c885d0fde 0x2bec15280191e12)) (q (w 0x52c4fa8f1d03d6 0x26c44ff800d13fa 0x25da005c0010016 0x27a42d7857104c6) (w 0x301c500800d0016 0x1d4c4ff80010a7e 0x2cf40334001800a 0x2e4f289430096)))) (q (q (q (w 0x147a006c5a90291 0x341c29b8df101d2 0x662ac80ff01b2 0x53c28a857b001a) (w 0x1c6c3a3800f0abe 0x360028a0113ca 0x4a4007c0231b61 0x3ea419680051402)) (q (w 0x1ea444f8133124a 0x180406e86bd0cf6 0x27945008747080a 0x1432383b30002) (w 0x6fc0718046803f 0xa147cc81b517f2 0x179c05281ab19aa 0x280400f89e90aca))) (q (q (w 0x27f200fc00513ca 0x276c00f827d0086 0x432381fd001a 0x1d4c002800b02f2) (w 0x72c8c2817a8017 0x39c13e8479048e 0x100c49981b5030a 0x6940e080110316)) (q (w 0x250c046804b1402 0x229c04c400d800a 0xeac5a9885f0ba2 0x3cc08e80491932) (w 0xe5c0f2801d0a16 0x174422c80a2803f 0x3d7c03185848043 0x8e1cb82e901fa))))) (q (q (q (q (w 0x161436d8a2520ad 0x152404484bf1126 0x2d0401187c10f62 0x244032882310ee) (w 0xe5c0f2801d0a16 0x2740a8401d8042 0x172c68580e70f52 0x6ec0da827d08fa)) (q (w 0x440a089331d1e 0x7c00e89251fee 0x27a4006895f03ca 0x43a38f1d080a) (w 0x28044fa86470766 0x142c4a1804b1362 0x14005800713b6 0x188c07240078346))) (q (q (w 0x9f401c400d8a16 0x140c013401181aa 0x36403c808f124a 0x7613e89fd0072) (w 0x229c19c81c9176d 0x20243428ce909be 0x7ac1ca8f2d14d2 0x136c577401f87aa)) (q (w 0x3a946f140238ba2 0xadc43088571892 0x29a443b86871b4e 0xf540f5801f00ca) (w 0x1a42518638803f 0xce43ee8a150392 0x33a426f88b1114e 0x29a43ed88090d0a)))) (q (q (q (w 0xe5420385851e5a 0x7a012c3d503d6 0x7ac0a58a670046 0xfdc0278162803f) (w 0x7c4928fa9065a 0x7ac78482e70cde 0xecc78e801113d2 0x5e450089f50002)) (q (w 0x2c4d880070296 0x2f7a008c0050a46 0x289a011c3971c0e 0xe5c059887f0d0e) (w 0x18e412f8bc8804f 0x23f442f88b9082a 0x289c3a7849b1206 0x9e1cb80270d0a))) (q (q (w 0x9c1078e370165 0xb9c00f802307aa 0x52c31180211e12 0x15c400e401f872e) (w 0x257c009801f13d2 0xecc78e85230022 0x5e450089f50002 0x1400589b1000e)) (q (w 0x34032907e8023 0x3c243118a67004a 0x2fa407c810905ce 0x3bcc2e881eb0296) (w 0xcb4007400d8a16 0x24947d48003002a 0x3bcc07985cb001a 0x27d478e81eb17d2))))))))) (q (q (q (q (q (w 0x257c285814b1402 0x2c00889db0332 0x1c1d980011362 0x5f40354003800a) (w 0x140c00a800e801b 0x28042f789251f52 0x9f44fe800d000a 0x6644af800313d2)) (q (w 0x478e801113b6 0x26c4003814b13ea 0x4b463740018016 0xffc01b40039a0e) (w 0x1e38e81b90202 0x1c7407f80d90005 0x1bc0b281108007 0xcdc19980550242))) (q (q (w 0x79c09d8003012e 0x1c740dc810101fe 0x38c0684003800e 0x5144f2400b8352) (w 0x140008a010372 0x1408b8a00801b 0x6a007c0011286 0x140008a010372)) (q (w 0x1d3c33d80dc8023 0x37c1cb875313de 0x257c6508b531202 0x4400481b50016) (w 0xc4ed81b9000e 0x191c0fe80011402 0x14007800d080a 0x592000c24d0ea6)))) (q (q (q (w 0x20c0578d0700aa 0x1e0dc810101fe 0x2802000c22d0001 0x7f400c4009800a) (w 0x157c38d814f1422 0x2428a812f016a 0x271a005c7530c02 0x27fc08384ad0256)) (q (w 0x270c0d880091406 0x1600287530002 0x44e181bd0011 0xad40bb817e801b) (w 0x22c461187ab0fe6 0x3494698804501e6 0x2024407806101a2 0x7fc07b804d06fe))) (q (q (w 0x36bc6e6874f005a 0x3ec4512835b176e 0x1082007c67b03be 0x6841fa8011832e) (w 0x135c4928fa905aa 0x6c40048f1903c6 0x4e000807d1386 0x257c009800f114d)) (q (w 0x27940a58005001a 0x270c4d881b10016 0x1af44fa89ef00fa 0x3c744ed80010492) (w 0x14c4ed40058ea6 0x270c00289e90f16 0x1a002c0090002 0x3f6419b915100de))))) (q (q (q (w 0x79c38e8001038e 0x5a003c1b90202 0x1c0fe800300be 0x276c00281b90e3a) (w 0x27fa001c7530012 0x2400089c31aca 0x28946958526800b 0x440aa4007955e)) (q (w 0x24947d482d507ea 0x229c78c81e309ae 0x348fd895f000e 0x27bc002827d13fa) (w 0x27a44e181b102f2 0xc000800900fa 0x2ac400940058ea6 0x6f48fd895f1496))) (q (q (w 0x144f2827d13fa 0x1f40bc89c313d2 0x1600480030002 0x1e00080090052) (w 0x1c4f2814b0c25 0x1f404589251362 0x270c0d881ad12be 0x40048003000a)) (q (w 0x1e3c483588007 0x1e2c1f985eb0ee5 0x47c3738007000a 0x17c1f781d503a6) (w 0x6c4001871d022a 0x8b400080091386 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h46 h58 h59 h64 h79 h80 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,(R Z4166 u60 60),Z901,Z901⟩,(R u79 Z1598 79),Z2435⟩,⟨⟨Z181,Z3690,Z181,Z181⟩,(R u85 Z1111 85),(R u37 Z1873 37),Z2767⟩,⟨⟨Z470,Z3878,Z470,Z470⟩,(R (R Z1310 u28 28) u58 58),(R u100 Z2054 100),(R u121 Z2975 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4017 u20 20),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1501,Z2268,Z3294⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R Z1653 u80 80),(R Z2487 u80 80)⟩,⟨⟨Z288,Z3756,Z288,Z288⟩,(R u85 Z1166 85),(R u37 Z1911 37),Z2815⟩,⟨⟨Z491,Z3911,Z491,Z491⟩,(R (R Z1364 u28 28) u59 59),Z2112,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z647 79),Z4034,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1521,Z2356,Z3311⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 Z1030 116),Z1732,(R u116 Z2580 116)⟩,⟨⟨Z369,Z3784,Z369,Z369⟩,Z1213,(R u37 Z1972 37),Z2863⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,Z1423,Z2181,(R u121 Z3138 121)⟩,⟨⟨(R Z719 u80 80),Z4074,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1544,Z2376,Z3333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u100 Z1796 100),(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R u65 Z437 65),Z3833,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),Z2027,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z545 79),Z3959,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1439,Z2252,Z3227⟩,⟨⟨Z791,Z4125,Z791,Z791⟩,(R Z1577 u15 15),Z2411,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1609,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u100 Z185 100),Z3710,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1130 21),(R u101 Z1889 101),Z2776⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),Z2064,(R u121 Z2979 121)⟩,⟨⟨Z594,(R Z4021 u20 20),Z594,Z594⟩,Z1507,(R u37 Z2287 37),Z3299⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,Z967,(R Z1657 u80 80),Z2541⟩,⟨⟨(R Z296 u69 69),Z3760,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1936 101),Z2830⟩,⟨⟨Z497,Z3918,Z497,Z497⟩,Z1373,(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R Z669 u69 69),Z4049,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1529,Z2362,Z3316⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u100 Z1751 100),Z2610⟩,⟨⟨(R Z400 u80 80),Z3791,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1217,(R u101 Z1995 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z521,Z3942,Z521,Z521⟩,Z1427,(R (R Z2194 u44 44) u59 59),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z761 79),Z4082,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1548,Z2381,Z3351⟩⟩,⟨⟨⟨Z146,Z3641,Z146,Z146⟩,(R u21 Z1082 21),(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z446 65),Z3841,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z550 79),Z3984,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1452 21),Z2256,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z795,(R Z4138 u60 60),Z795,Z795⟩,Z1583,(R u79 Z2415 79),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R Z1630 u64 64),Z2464⟩,⟨⟨Z258,Z3716,Z258,Z258⟩,(R u21 Z1142 21),(R u101 Z1895 101),Z2797⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,Z1337,(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨⟨Z615,(R Z4026 u20 20),Z615,Z615⟩,Z1513,(R Z2299 u46 46),Z3303⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R u37 (R u1 Z1677 1) 37),Z2560⟩,⟨⟨Z333,Z3764,Z333,Z333⟩,Z1190,(R u101 Z1941 101),Z2841⟩,⟨⟨Z501,Z3924,Z501,Z501⟩,Z1388,Z2161,(R u57 Z3111 57)⟩,⟨⟨(R Z694 u46 46),(R Z4062 u60 60),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1536,Z2368,Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3612,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1756,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z404 u80 80),Z3825,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1222,(R u101 Z1999 101),(R u116 Z2886 116)⟩,⟨⟨(R Z533 u15 15),Z3946,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1431,Z2217,Z3199⟩,⟨⟨(R (R u79 Z772 79) u80 80),(R Z4098 u60 60),(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1554,Z2387,Z3359⟩⟩,⟨⟨⟨Z173,Z3651,Z173,Z173⟩,(R u85 Z1103 85),(R u116 (R u100 Z1850 100) 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,(R u121 Z1274 121),Z2046,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z556 79),Z3992,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1475 85),(R u100 Z2260 100),Z3259⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4151 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1587 79),Z2420,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1636,(R Z2483 u80 80)⟩,⟨⟨(R Z270 u5 5),Z3722,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1156 85),Z1905,Z2811⟩,⟨⟨Z484,(R Z3900 u20 20),Z484,Z484⟩,Z1341,(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4030 u20 20),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1517,(R u101 Z2316 101),Z3307⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R u65 Z67 65),(R u65 Z67 65)⟩,Z983,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58)⟩,⟨⟨(R u79 Z344 79),Z3778,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1197,(R u37 Z1961 37),Z2854⟩,⟨⟨Z505,Z3930,Z505,Z505⟩,Z1392,Z2167,(R u57 Z3124 57)⟩,⟨⟨Z707,Z4068,Z707,Z707⟩,Z1540,Z2372,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),Z1782,(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨(R u1 Z417 1),Z3829,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2019,(R u57 Z2924 57)⟩,⟨⟨Z541,Z3952,Z541,Z541⟩,Z1435,Z2221,Z3208⟩,⟨⟨(R u79 Z776 79),Z4119,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1562,Z2399,Z3380⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3666,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1107 85),(R u116 (R u100 Z1858 100) 116),Z2753⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,Z1288,(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨⟨Z565,(R Z4011 u60 60),Z565,Z565⟩,(R u85 Z1490 85),(R u100 Z2264 100),Z3263⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4158,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1592,(R u79 Z2426 79),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z4167,Z903,Z903⟩,(R u79 Z1599 79),Z2444⟩,⟨⟨(R u100 Z182 100),Z3696,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1112 85),(R u37 Z1875 37),Z2768⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2055 100),(R u121 Z2976 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4018 u20 20),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1503,(R u100 Z2269 100),Z3295⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u20 20),Z1654,(R u57 Z2490 57)⟩,⟨⟨Z289,Z3757,Z289,Z289⟩,(R u85 Z1167 85),(R u37 Z1912 37),Z2823⟩,⟨⟨Z492,Z3914,Z492,Z492⟩,(R (R Z1365 u28 28) u59 59),Z2117,(R u121 Z3041 121)⟩,⟨⟨(R u79 Z648 79),Z4035,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1524,Z2358,Z3312⟩⟩,⟨⟨⟨Z87,Z3578,Z87,Z87⟩,(R u116 Z1031 116),(R Z1734 u36 36),(R u116 Z2583 116)⟩,⟨⟨Z372,Z3786,Z372,Z372⟩,Z1214,(R u101 Z1985 101),Z2869⟩,⟨⟨Z515,(R Z3937 u60 60),Z515,Z515⟩,Z1424,Z2188,(R u121 Z3143 121)⟩,⟨⟨(R Z720 u80 80),(R Z4076 u60 60),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1545,Z2377,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),(R u100 Z1797 100),(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨(R u65 Z440 65),Z3835,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z546,Z3960,Z546,Z546⟩,Z1440,Z2253,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,(R Z1579 u15 15),(R u79 Z2412 79),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z1614,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u100 Z186 100),Z3712,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1131 21),(R u101 Z1890 101),Z2793⟩,⟨⟨Z475,Z3883,Z475,Z475⟩,Z1331,(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨⟨(R Z612 u80 80),(R Z4023 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1510,(R u37 Z2290 37),Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R Z1658 u80 80),Z2547⟩,⟨⟨(R Z298 u69 69),Z3761,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R u101 Z1937 101),Z2832⟩,⟨⟨Z498,Z3921,Z498,Z498⟩,Z1381,(R (R Z2142 u46 46) u58 58),Z3101⟩,⟨⟨Z671,Z4050,Z671,Z671⟩,Z1530,Z2365,Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3604,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u100 Z1752 100),Z2613⟩,⟨⟨(R Z401 u80 80),Z3792,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1219,(R u101 Z1996 101),(R Z2883 u64 64)⟩,⟨⟨Z522,(R Z3943 u20 20),Z522,Z522⟩,Z1428,(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z766 79),Z4086,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1550,Z2382,Z3352⟩⟩,⟨⟨⟨Z152,Z3644,Z152,Z152⟩,(R u21 Z1083 21),Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1265 121),(R u100 Z2043 100),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z551 79),Z3986,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1456 21),(R u100 Z2257 100),(R Z3237 u59 59)⟩,⟨⟨Z796,Z4139,Z796,Z796⟩,Z1584,Z2416,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,(R (R Z1631 u28 28) u64 64),Z2467⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,(R u21 Z1143 21),(R u101 Z1898 101),Z2799⟩,⟨⟨Z479,Z3895,Z479,Z479⟩,Z1338,(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨⟨(R Z616 u80 80),(R Z4027 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1514,(R u101 Z2304 101),Z3304⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u79 Z334 79),Z3773,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1191,Z1958,Z2849⟩,⟨⟨Z502,Z3925,Z502,Z502⟩,Z1389,Z2164,(R u57 Z3112 57)⟩,⟨⟨(R Z697 u46 46),Z4063,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1537,Z2369,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z1758,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z405 u80 80),Z3826,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1223,(R u101 Z2000 101),(R u116 Z2890 116)⟩,⟨⟨(R Z534 u15 15),Z3948,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1432,Z2218,Z3205⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4100,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1557,Z2388,Z3372⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3661,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R u100 Z1851 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z459,Z3870,Z459,Z459⟩,(R u121 Z1277 121),Z2047,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z557 79),Z3996,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1481 85),Z2261,Z3260⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4152,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1588,(R u79 Z2421 79),Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3521,Z35,Z35⟩,Z936,Z1639,(R Z2484 u80 80)⟩,⟨⟨Z284,Z3724,Z284,Z284⟩,(R u85 Z1157 85),(R u37 Z1906 37),Z2812⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,Z1352,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R (R Z4031 u20 20) u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1518,(R u101 Z2317 101),Z3308⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z349 u69 69),Z3780,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,(R u37 Z1969 37),Z2855⟩,⟨⟨Z506,Z3931,Z506,Z506⟩,Z1393,Z2168,Z3129⟩,⟨⟨Z715,Z4069,Z715,Z715⟩,Z1541,Z2373,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1785,(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨(R u1 Z421 1),Z3830,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1230,Z2020,(R u57 Z2925 57)⟩,⟨⟨Z542,Z3954,Z542,Z542⟩,Z1436,Z2222,Z3209⟩,⟨⟨Z788,(R Z4121 u60 60),Z788,Z788⟩,Z1566,(R Z2406 u15 15),Z3388⟩⟩,⟨⟨⟨Z178,Z3668,Z178,Z178⟩,(R u85 Z1108 85),(R u116 (R u100 Z1860 100) 116),Z2764⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,Z1293,Z2051,(R u121 Z2944 121)⟩,⟨⟨Z566,(R Z4012 u60 60),Z566,Z566⟩,(R u85 Z1493 85),Z2265,Z3291⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4159,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u79 Z1595 79),(R u79 Z2427 79),Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z904 u20 20),Z1606,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u100 Z183 100),Z3707,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1128,(R u37 Z1879 37),Z2770⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),(R u100 Z2056 100),(R u121 Z2977 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4019 u20 20),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1504,Z2272,Z3296⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z959 u20 20),(R Z1655 u80 80),Z2511⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,(R u85 Z1168 85),(R u101 Z1933 101),Z2824⟩,⟨⟨Z495,(R Z3915 u60 60),Z495,Z495⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3088⟩,⟨⟨(R u79 Z656 79),Z4039,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1525,Z2359,Z3314⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,(R u116 Z1033 116),(R Z1735 u36 36),Z2586⟩,⟨⟨Z377,Z3787,Z377,Z377⟩,Z1215,(R u101 Z1986 101),Z2875⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,Z1425,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R Z721 u80 80),Z4077,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1546,Z2378,Z3339⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,(R u21 Z1080 21),(R u100 Z1798 100),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨(R u65 Z441 65),Z3837,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R Z2033 u36 36),(R u121 Z2930 121)⟩,⟨⟨Z547,(R Z3981 u20 20),Z547,Z547⟩,Z1441,(R u100 Z2254 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z793,(R Z4130 u60 60),Z793,Z793⟩,Z1580,Z2413,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u100 Z187 100),Z3713,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1133 21),(R u101 Z1891 101),Z2794⟩,⟨⟨Z476,Z3884,Z476,Z476⟩,Z1335,(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨⟨(R Z613 u80 80),(R Z4024 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1511,(R u37 Z2291 37),Z3301⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u37 (R u1 Z1666 1) 37),Z2548⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3762,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1180,(R u101 Z1939 101),Z2837⟩,⟨⟨Z499,(R Z3922 u20 20),Z499,Z499⟩,Z1384,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3105⟩,⟨⟨Z683,Z4058,Z683,Z683⟩,Z1532,Z2366,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3608,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u100 Z1753 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z402,Z3816,Z402,Z402⟩,Z1220,(R u101 Z1997 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z528,Z3944,Z528,Z528⟩,Z1429,Z2211,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z767 79),Z4091,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1551,Z2383,Z3353⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3645,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1085 21),Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨⟨Z554,Z3988,Z554,Z554⟩,(R u21 Z1461 21),(R u100 Z2258 100),Z3247⟩,⟨⟨Z797,Z4140,Z797,Z797⟩,(R u79 Z1585 79),(R u79 Z2417 79),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,Z929,(R (R Z1632 u28 28) u64 64),Z2469⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,(R u21 Z1144 21),(R u101 Z1901 101),Z2802⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,Z1339,(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨⟨(R Z617 u80 80),(R Z4028 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1515,(R u101 Z2310 101),Z3305⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u79 Z335 79),Z3775,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1192,(R u37 Z1959 37),Z2850⟩,⟨⟨Z503,Z3927,Z503,Z503⟩,Z1390,Z2165,(R u57 Z3117 57)⟩,⟨⟨Z702,Z4064,Z702,Z702⟩,Z1538,Z2370,Z3323⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z1763,Z2646⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,Z2009,Z2893⟩,⟨⟨(R Z538 u15 15),Z3950,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1433,Z2219,Z3206⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4102,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1558,Z2390,Z3375⟩⟩,⟨⟨⟨Z175,Z3663,Z175,Z175⟩,(R u85 Z1105 85),(R u116 (R u100 Z1852 100) 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z460,Z3871,Z460,Z460⟩,(R u121 Z1280 121),(R u100 Z2048 100),(R u121 Z2940 121)⟩,⟨⟨Z558,Z4000,Z558,Z558⟩,(R u85 Z1487 85),Z2262,Z3261⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4156 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u79 Z1589 79),(R u79 Z2424 79),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,Z953,Z1641,(R Z2485 u80 80)⟩,⟨⟨Z285,Z3735,Z285,Z285⟩,(R u85 Z1158 85),(R u37 Z1908 37),Z2813⟩,⟨⟨Z488,Z3909,Z488,Z488⟩,Z1358,(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4032 u20 20),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1519,(R u101 Z2320 101),Z3309⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 Z1019 116),Z1712,(R u116 Z2570 116)⟩,⟨⟨Z353,Z3782,Z353,Z353⟩,(R Z1203 u20 20),(R u37 Z1970 37),Z2859⟩,⟨⟨Z507,Z3933,Z507,Z507⟩,Z1421,Z2169,(R u121 Z3132 121)⟩,⟨⟨Z717,Z4070,Z717,Z717⟩,Z1542,Z2374,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R Z1787 u36 36),(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,Z1231,Z2025,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z543 79),Z3955,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1437,Z2250,Z3210⟩,⟨⟨Z789,Z4122,Z789,Z789⟩,Z1571,(R Z2408 u15 15),Z3399⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,(R u85 Z1109 85),(R u116 (R u100 Z1861 100) 116),Z2765⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,Z1305,Z2052,(R u121 Z2945 121)⟩,⟨⟨(R Z586 u28 28),Z4014,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1496,(R u100 Z2266 100),Z3292⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4162 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u79 Z1596 79),(R u79 Z2428 79),Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3473,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z906 u20 20),Z1608,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z184,Z3708,Z184,Z184⟩,Z1129,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R Z1313 u58 58),Z2057,(R u121 Z2978 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4020 u20 20),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1506,Z2276,Z3297⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z960 u20 20),(R Z1656 u80 80),Z2537⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,(R u85 Z1169 85),(R u101 Z1934 101),Z2826⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,(R Z1367 u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u116 Z3096 116)⟩,⟨⟨(R u79 Z657 79),(R Z4047 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1527,Z2361,Z3315⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1035 116),(R u100 Z1749 100),Z2594⟩,⟨⟨Z379,Z3789,Z379,Z379⟩,Z1216,(R u101 Z1987 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z520,Z3939,Z520,Z520⟩,Z1426,(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨(R Z723 u80 80),Z4078,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1547,Z2379,Z3341⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,(R u21 Z1081 21),(R u100 Z1799 100),(R u116 Z2695 116)⟩,⟨⟨(R u65 Z443 65),Z3839,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),(R Z2034 u36 36),(R u121 Z2931 121)⟩,⟨⟨Z548,(R Z3982 u20 20),Z548,Z548⟩,(R u21 Z1449 21),Z2255,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z794,Z4131,Z794,Z794⟩,(R u79 Z1582 79),Z2414,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R (R Z1629 u28 28) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,(R u21 Z1140 21),(R u101 Z1894 101),Z2796⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,Z1336,(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨⟨(R Z614 u80 80),(R Z4025 u20 20),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1512,(R u37 Z2296 37),Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R u65 Z62 65),(R u65 Z62 65)⟩,Z970,(R u37 (R u1 Z1672 1) 37),Z2551⟩,⟨⟨(R u79 Z331 79),Z3763,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1182,(R u101 Z1940 101),Z2840⟩,⟨⟨Z500,Z3923,Z500,Z500⟩,Z1385,Z2148,(R u57 Z3106 57)⟩,⟨⟨(R Z693 u46 46),Z4059,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1533,Z2367,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3610,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),Z1755,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z403 u80 80),Z3823,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1221,(R u101 Z1998 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,Z1430,Z2214,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R u79 Z771 79) u80 80),(R Z4097 u60 60),(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1553,Z2385,Z3357⟩⟩,⟨⟨⟨Z172,Z3649,Z172,Z172⟩,Z1102,(R u100 Z1849 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),Z2045,(R u121 Z2937 121)⟩,⟨⟨(R u79 Z555 79),Z3989,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1467 21),Z2259,Z3258⟩,⟨⟨(R Z801 u15 15),(R Z4145 u60 60),(R Z801 u15 15),(R Z801 u15 15)⟩,Z1586,(R u79 Z2418 79),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,Z1634,Z2482⟩,⟨⟨(R Z269 u5 5),Z3721,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1154,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z481,Z3899,Z481,Z481⟩,Z1340,(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨⟨Z618,(R Z4029 u20 20),Z618,Z618⟩,Z1516,(R u101 Z2311 101),Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R u65 Z66 65),(R u65 Z66 65)⟩,Z982,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u79 Z343 79),Z3776,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1196,(R u37 Z1960 37),Z2852⟩,⟨⟨Z504,Z3929,Z504,Z504⟩,Z1391,Z2166,(R u57 Z3118 57)⟩,⟨⟨Z706,Z4066,Z706,Z706⟩,Z1539,Z2371,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),Z1765,(R u116 Z2680 116)⟩,⟨⟨(R u1 Z411 1),Z3828,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2011,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z539 79),Z3951,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1434,Z2220,Z3207⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4115,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1560,Z2394,Z3378⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3665,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1106 85),(R u116 (R u100 Z1856 100) 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z462,Z3873,Z462,Z462⟩,Z1282,(R u100 Z2049 100),(R u121 Z2941 121)⟩,⟨⟨Z562,Z4008,Z562,Z562⟩,(R u85 Z1488 85),(R u100 Z2263 100),Z3262⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4157 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u79 Z1591 79),Z2425,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,Z1647,(R Z2486 u80 80)⟩,⟨⟨Z287,Z3752,Z287,Z287⟩,(R u85 Z1159 85),(R u37 Z1909 37),Z2814⟩,⟨⟨Z489,Z3910,Z489,Z489⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z645 79),(R Z4033 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1520,Z2325,Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 Z1022 116),Z1729,(R u116 Z2579 116)⟩,⟨⟨Z366,Z3783,Z366,Z366⟩,(R Z1205 u20 20),(R u37 Z1971 37),Z2862⟩,⟨⟨Z510,Z3934,Z510,Z510⟩,Z1422,Z2170,(R u121 Z3137 121)⟩,⟨⟨(R Z718 u80 80),Z4072,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1543,Z2375,Z3331⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R Z1788 u36 36),(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z544 79),(R Z3958 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1438,(R u100 Z2251 100),Z3211⟩,⟨⟨Z790,Z4124,Z790,Z790⟩,(R Z1574 u15 15),Z2409,Z3410⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3689,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1110 85),(R u100 Z1866 100),Z2766⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,(R Z1309 u28 28),Z2053,(R u121 Z2973 121)⟩,⟨⟨(R Z587 u44 44),Z4016,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1500,(R u100 Z2267 100),Z3293⟩,⟨⟨Z883,(R Z4165 u60 60),Z883,Z883⟩,Z1597,Z2429,Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
