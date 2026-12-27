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
private def s2720664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 57349) (lf 57349)) (lf 7449600047) (lf 14698586323) (lf 9335178535360133824700)) (node (lf 11745222791) (lf 106115288719541) (lf 139103053766813) (lf 3408153)) (node (lf 47832446984199) (lf 7084401006900703232156) (lf 1612349146651181126) (lf 3342667)) (node (lf 15101075609) (lf 118211393151111) (lf 132507192107185) (lf 3441023))) (node (node (node (lf 1409359877) (lf 16644833376) (lf 1409359877) (lf 1409359877)) (lf 97318524493969) (lf 9003002018649834406036) (lf 141304359002353)) (node (lf 10403111059) (lf 136902151184553) (lf 69825498701915) (lf 3227943)) (node (lf 14429642887) (lf 106115691372719) (lf 876643) (lf 3318163)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 2023603) (lf 10940022812))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 9076798001593970114710) (lf 9482770504547611443392)) (node (lf 29139004465157) (lf 35738222026805) (lf 14967070935) (lf 3506485)) (node (lf 12550643867) (lf 1441187619047702576) (lf 139104396091565) (lf 3457383)) (node (lf 11342766245) (lf 6376005711) (lf 16712130775) (lf 1597603))) (node (node (lf 13745036271623) (lf 1499191) (lf 15101272217) (lf 3383707)) (node (lf 117110136316053) (lf 95509714830349899919622172) (lf 8634112179769926238370) (lf 3473729)) (node (lf 999903581216882830) (lf 11953868503918561476612) (lf 140203907735759) (lf 3252619)) (node (lf 3020201997) (lf 62128917192781) (lf 8255135803) (lf 1376363)))) (node (node (node (node (lf 1106053) (lf 16644571200) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 14698569875) (lf 1720444884832075838)) (node (lf 44531361882121) (lf 106115288719529) (lf 139103322218701) (lf 3244315)) (node (lf 10268893331) (lf 69823350956091) (lf 9076870067985174806694) (lf 3391829)) (node (lf 1368227) (lf 1777861) (lf 1007699) (lf 11275468816))) (node (node (node (lf 4630618117) (lf 2031723) (lf 4630618117) (lf 4630618117)) (lf 1466419) (lf 1761367) (lf 141304358969569)) (node (lf 1220629) (lf 9150449853405433594008) (lf 69825364451415) (lf 3244331)) (node (lf 1261021641035644936) (lf 140200686117039) (lf 1925347) (lf 3473761)) (node (lf 56628540203047) (lf 5436448781) (lf 1728691) (lf 105563585773596))) (node (node (lf 4764803079) (lf 1387141674136125476) (lf 119311441764505) (lf 3195139)) (node (lf 83417800140907063963435012) (lf 68723570860085) (lf 17114587351) (lf 3424567)) (node (lf 981886983818403986) (lf 175926223011888) (lf 1957999) (lf 3285391)) (node (lf 483373) (lf 7449862223) (lf 17114783927) (lf 2031779))) (node (node (lf 92919001325703) (lf 1396146124410372118) (lf 1794139) (lf 3326217)) (node (lf 117110136283269) (lf 103916399665309) (lf 1603340847750594628) (lf 3178821)) (node (lf 1843357) (lf 15369674949) (lf 8855513644349823500462) (lf 3277179)) (node (lf 12685025453) (lf 12396644407632502292496) (lf 16980598971) (lf 16912810108)))) (node (node (node (node (lf 1204359) (lf 2031683) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 186922681647124) (lf 141304358756543)) (node (lf 1543675923) (lf 136901614297241) (lf 139103053652125) (lf 3440925)) (node (lf 14429659287) (lf 69823216705591) (lf 2040037) (lf 3539285)) (node (lf 55528894341157) (lf 745549) (lf 679987) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 16913465468) (lf 9463472261) (lf 9463472261)) (lf 3959873587) (lf 1540278906820018198) (lf 141304224751841)) (node (lf 29139004465171) (lf 4228341787) (lf 140202833862875) (lf 3522863)) (node (lf 153933305790472) (lf 17114325179) (lf 62129722662989) (lf 3375461)) (node (lf 100617059377319) (lf 15906513101) (lf 16712114357) (lf 16644276252))) (node (node (lf 10134560903) (lf 1387141674136010772) (lf 14564384921) (lf 3293443)) (node (lf 117108257235091) (lf 68723839311925) (lf 193520556818512) (lf 3277117)) (node (lf 1279055281468375052) (lf 680003) (lf 69826572574799) (lf 3441009)) (node (lf 1532079) (lf 16040714439) (lf 141303956054201) (lf 12886278208))) (node (node (lf 10268778629) (lf 100617327796375) (lf 14967087323) (lf 3326221)) (node (lf 7822230220957885309060) (lf 106115557138589) (lf 1603340847750348836) (lf 3227975)) (node (lf 1581201) (lf 56630687883271) (lf 62129856716849) (lf 3416479)) (node (lf 15906349229) (lf 16175079633) (lf 208915598884972) (lf 16644472884)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 35737416605713) (lf 121510330785989) (lf 9445881521099197104318)) (node (lf 10134659219) (lf 101716973658265) (lf 9298154428528259072156) (lf 3195173)) (node (lf 12282159251) (lf 11732696719070832541742) (lf 2039977) (lf 3473751)) (node (lf 99517413531813) (lf 1679555) (lf 2007251) (lf 126454038577176))) (node (node (lf 11074117765) (lf 12148170899) (lf 8191327264458147414166) (lf 141304224555201)) (node (lf 46731190542357) (lf 12819325083) (lf 140202833862863) (lf 3375413)) (node (lf 1269787) (lf 17114325167) (lf 68726792429645) (lf 3539301)) (node (lf 100617059360903) (lf 15906480269) (lf 16443547861) (lf 1376419))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 16711885013) (lf 3416479)) (node (lf 99516339658901) (lf 33538661785629) (lf 23623114832) (lf 3350935)) (node (lf 1564827) (lf 1859779) (lf 69826438094895) (lf 3539313)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 8389615707) (lf 14362673238))) (node (node (lf 42333143965709) (lf 9076653869361651925142) (lf 123709890978005) (lf 3211543)) (node (lf 30238247673863) (lf 103915996946589) (lf 130307497435301) (lf 3195211)) (node (lf 15100780697) (lf 13893165191) (lf 13577312605488510795824) (lf 3539325)) (node (lf 4228259887) (lf 5704933395) (lf 9445872513900345131228) (lf 12214689846))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 91277957943850287122137102) (lf 14295916691) (lf 9445872510601273245884)) (node (lf 13892706439) (lf 101717107974313) (lf 123709890928845) (lf 3424537)) (node (lf 10256632912558071889926) (lf 9298023808194401632412) (lf 1612349146651181094) (lf 3178833)) (node (lf 303139) (lf 8486466157489704943750) (lf 17248952559) (lf 3473791))) (node (node (node (lf 2483101701) (lf 16644866148) (lf 2483101701) (lf 2483101701)) (lf 132503030849705) (lf 9002984002601856041108) (lf 141304359002337)) (node (lf 12013723795) (lf 136902151184537) (lf 53332690001999) (lf 3309863)) (node (lf 14429905047) (lf 12953575607) (lf 1007723) (lf 3375457)) (node (lf 8412490009117514285188) (lf 1679437) (lf 2056403) (lf 11275567132))) (node (node (lf 1105927) (lf 33538661834789) (lf 123709622509781) (lf 9482761497348356702400)) (node (lf 46731190509573) (lf 35738222026781) (lf 17114587355) (lf 3522869)) (node (lf 14698127515) (lf 175926223028284) (lf 139104127590573) (lf 3506535)) (node (lf 12416524453) (lf 7449747535) (lf 16712130743) (lf 15436374118))) (node (node (lf 13745036271621) (lf 34638307581975) (lf 136904298930329) (lf 3178761)) (node (lf 99516339626117) (lf 95509714816837451367415836) (lf 1876069) (lf 3506497)) (node (lf 1286297) (lf 11953940561512599404548) (lf 140203907735727) (lf 3449251)) (node (lf 7315234853) (lf 53331750395921) (lf 114248139091603012690067514) (lf 1925288)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 8043744303020015894674) (lf 1720444884831944766)) (node (lf 44533509398541) (lf 136902151184567) (lf 139103053717709) (lf 3277083)) (node (lf 100615582834835) (lf 35738356211759) (lf 16175128745) (lf 3424597)) (node (lf 1466531) (lf 1613961) (lf 1007667) (lf 16644177936))) (node (node (node (lf 2483200005) (lf 2031851) (lf 2483200005) (lf 2483200005)) (lf 3691421747) (lf 52232641372183) (lf 141304358969537)) (node (lf 15944596496403) (lf 4228358203) (lf 69825364418639) (lf 3260715)) (node (lf 1261021641035644936) (lf 17114341567) (lf 2056427) (lf 3490145)) (node (lf 56628540137479) (lf 5167947789) (lf 9224480056518695862450) (lf 116558702215196))) (node (node (lf 2617434119) (lf 1387141674136125460) (lf 15101272279) (lf 3227907)) (node (lf 83418980732527781374738436) (lf 68723570860061) (lf 17114587343) (lf 3473719)) (node (lf 1286173) (lf 9445602264933595545776) (lf 69826572574823) (lf 3342703)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 16577781975) (lf 17046986878))) (node (node (lf 10268778631) (lf 1396149973036613654) (lf 6376087635) (lf 3178765)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 1603340847750594596) (lf 3227973)) (node (lf 1253521) (lf 14295801989) (lf 1974385) (lf 3309947)) (node (lf 15906250925) (lf 12396716465226540220432) (lf 17114816731) (lf 17047027838)))) (node (node (node (node (lf 1335431) (lf 2031811) (lf 1335431) (lf 1335431)) (lf 35737416622097) (lf 1531270608053633044) (lf 9445881521099734106334)) (node (lf 1812127763) (lf 106115288703145) (lf 8265136760400524181660) (lf 3490077)) (node (lf 100615582834823) (lf 69823216672815) (lf 1876137) (lf 3359063)) (node (lf 55528894275589) (lf 745551) (lf 1666398938913718322) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 17047683198) (lf 10000343173) (lf 10000343173)) (lf 3691405331) (lf 1540282755446259734) (lf 141304224751809)) (node (lf 46732801122323) (lf 8254873627) (lf 123710025162959) (lf 3178801)) (node (lf 153933305774088) (lf 12819292335) (lf 62129722662957) (lf 3391845)) (node (lf 96218610196615) (lf 14832738501) (lf 16980549861) (lf 138548935098396))) (node (node (lf 13355786375) (lf 103916265447573) (lf 136903762043033) (lf 3318163)) (node (lf 99516339626131) (lf 35738221912093) (lf 23623114846) (lf 3326269)) (node (lf 10537361557) (lf 1614019) (lf 69826572574767) (lf 3457393)) (node (lf 1053944579064430754) (lf 16040845519) (lf 9445854497302812229816) (lf 1376323))) (node (node (lf 11342520453) (lf 105015642742935) (lf 16846135515) (lf 3522835)) (node (lf 1237015) (lf 139101174472885) (lf 15906676933) (lf 3293511)) (node (lf 1843345) (lf 12027664488512300269574) (lf 62129722499121) (lf 3441021)) (node (lf 15906218125) (lf 1728595) (lf 1711436586065690684) (lf 139650057355316)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 121510330671253) (lf 9445881518900173848766)) (node (lf 10403094675) (lf 136901614280873) (lf 9298167940976408625308) (lf 3227941)) (node (lf 14429642899) (lf 106115691405495) (lf 1117024664420122792) (lf 3490135)) (node (lf 99517145063557) (lf 1794253) (lf 2007219) (lf 16644243480))) (node (node (lf 11074183301) (lf 12550856883) (lf 9076798002144061571222) (lf 141303956250849)) (node (lf 29138736029701) (lf 16845856923) (lf 15101321423) (lf 3391797)) (node (lf 1270064576834273307) (lf 1581121) (lf 68726792429613) (lf 3359079)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 16443547829) (lf 12080930868))) (node (node (lf 13356032135) (lf 9002839869819446395028) (lf 14564368537) (lf 3449251)) (node (lf 117108525703317) (lf 68723570810925) (lf 141302345490653) (lf 3375425)) (node (lf 1564823) (lf 1613893) (lf 110621361578709332567638062) (lf 3359091)) (node (lf 3288702989) (lf 1712209) (lf 8389615675) (lf 15033761888))) (node (node (lf 9887797121270329483268) (lf 9076626847213796245654) (lf 139103322218715) (lf 3277079)) (node (lf 47830433718279) (lf 139100905971885) (lf 9003074083391570215076) (lf 3244363)) (node (lf 12953297041) (lf 15503909063) (lf 1657386792661942320) (lf 3359103)) (node (lf 7449485359) (lf 6107619411) (lf 9445872513900345131196) (lf 16644489270))))) (node (node (node (node (node (lf 155655) (lf 126456722931776) (lf 155655) (lf 155655)) (lf 12819243183) (lf 14698602707) (lf 2089087)) (node (lf 927837190414786694) (lf 101717107974297) (lf 139103322218709) (lf 3490073)) (node (lf 10256777027746147745798) (lf 1564735) (lf 1612345298024710182) (lf 3211601)) (node (lf 319523) (lf 1712327) (lf 17248952557) (lf 3506559))) (node (node (node (lf 4630585349) (lf 16644882534) (lf 4630585349) (lf 4630585349)) (lf 132503030833321) (lf 9003002017000365523092) (lf 141304359002305)) (node (lf 14161207443) (lf 136901614182553) (lf 69825498701911) (lf 3162411)) (node (lf 118209782145159) (lf 140200686117047) (lf 1941739) (lf 3408225)) (node (lf 1368103) (lf 5436448837) (lf 2056371) (lf 98966515908636))) (node (node (lf 1543577607) (lf 33538661720085) (lf 14564384981) (lf 3162371)) (node (lf 46732801187861) (lf 68723839311931) (lf 140202699579599) (lf 3359031)) (node (lf 12550627475) (lf 1441187619047702576) (lf 9298240007368016167084) (lf 3539303)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 17114783975) (lf 1925283))) (node (node (lf 1188959098322862084) (lf 1396149973036711974) (lf 16711884953) (lf 3211529)) (node (lf 117108525670533) (lf 106115557187765) (lf 55531981545509) (lf 3522881)) (node (lf 1286289) (lf 14295867589) (lf 140203773452495) (lf 3187075)) (node (lf 7315365933) (lf 62127843418129) (lf 17114833147) (lf 16107503728)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 1744981) (lf 1720444884026638398)) (node (lf 44533509398537) (lf 101717107875993) (lf 121510330736797) (lf 3375389)) (node (lf 10268893319) (lf 69823350956087) (lf 2040039) (lf 3473749)) (node (lf 1859747) (lf 972891882010476680) (lf 811091) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 16912449643) (lf 4630683653) (lf 4630683653)) (lf 3959857203) (lf 1540282755446358086) (lf 141304358904001)) (node (lf 29138736029715) (lf 4094124083) (lf 12913288357382577635406) (lf 3309867)) (node (lf 153933305790484) (lf 12819325111) (lf 1941613) (lf 3514795)) (node (lf 10846928735012479320070) (lf 7315496973) (lf 16980582645) (lf 123155772080156))) (node (node (lf 4764917767) (lf 1387137825643986964) (lf 136904298930391) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 35738221977645) (lf 1843297) (lf 3506487)) (node (lf 1279038238836817932) (lf 565315) (lf 62129856897103) (lf 3375473)) (node (lf 1433773) (lf 16040730831) (lf 16577781943) (lf 12080971828))) (node (node (lf 11342520455) (lf 11437260579116744491030) (lf 6376087579) (lf 3244301)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 1603336999258325028) (lf 3342661)) (node (lf 1581209) (lf 1630279) (lf 62129856946257) (lf 3375485)) (node (lf 12684992677) (lf 15101206735) (lf 17114816699) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 17047249022) (lf 1597575) (lf 1597575)) (lf 62126769446959) (lf 1531270608053633044) (lf 9445881521099734106302)) (node (lf 5570224147) (lf 106115288703129) (lf 9298167940976811344028) (lf 3522845)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 2040049) (lf 3408215)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 2023669) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 12282405043) (lf 118211661586583) (lf 141304224686305)) (node (lf 15944596496389) (lf 12819341499) (lf 140202833862871) (lf 3211569)) (node (lf 12416393365) (lf 140200551833775) (lf 68727060930637) (lf 3424613)) (node (lf 100616656707719) (lf 15906480325) (lf 16980549845) (lf 139648446742556))) (node (node (lf 11208351879) (lf 6936804533563976614036) (lf 15101272277) (lf 3326211)) (node (lf 117108525670547) (lf 68723839311917) (lf 193520556818512) (lf 3277119)) (node (lf 14832345237) (lf 1630403) (lf 69826438291535) (lf 3482023)) (node (lf 1417261) (lf 14966972559) (lf 2056315) (lf 1597608))) (node (node (lf 11342651529) (lf 7010591510958326464662) (lf 16846151899) (lf 3178773)) (node (lf 30238247673875) (lf 139101174472877) (lf 15906676901) (lf 3342663)) (node (lf 1843393) (lf 12027736546106338197510) (lf 1657386792662171728) (lf 3473789)) (node (lf 1433647) (lf 5839167571) (lf 208915598884924) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 16644751446) (lf 1089541) (lf 1089541)) (lf 62126769446929) (lf 9003002018649834406084) (lf 9408965512754617893054)) (node (lf 12013707411) (lf 136901614280857) (lf 1826911) (lf 3326245)) (node (lf 118209782145171) (lf 12953575611) (lf 893035) (lf 3539287)) (node (lf 125906229469349) (lf 1695939) (lf 2056439) (lf 138548666662936))) (node (node (lf 13221666949) (lf 12282388627) (lf 9076770979996205891734) (lf 9482770506747171700928)) (node (lf 46730922074117) (lf 9224227824150620029082) (lf 17114603743) (lf 3424565)) (node (lf 1270064576834265106) (lf 35738356260913) (lf 110016382146554406048989228) (lf 3408231)) (node (lf 8486285992611741450374) (lf 1695823) (lf 16443416757) (lf 12215148598))) (node (node (lf 7305658333200028598407) (lf 9002857884217955877012) (lf 136903762026649) (lf 3514795)) (node (lf 99516071190661) (lf 68723570810909) (lf 9445746397716005191888) (lf 3408193)) (node (lf 1826967) (lf 55531042086981) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 7315267629) (lf 62128917192783) (lf 8523833435) (lf 15302197348))) (node (node (lf 95118293049477) (lf 9076653869361651826838) (lf 139103053766869) (lf 3293463)) (node (lf 47832447000599) (lf 139100905971869) (lf 1892455) (lf 3260747)) (node (lf 15100780689) (lf 14430036103) (lf 1657386792527724592) (lf 3383707)) (node (lf 4228243495) (lf 5839151123) (lf 9445872513900345000124) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772155968) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 14430134419) (lf 1720444884832075870)) (node (lf 26939175837705) (lf 136901614297269) (lf 123709890928797) (lf 3522841)) (node (lf 10256777044238822162438) (lf 35738356244535) (lf 1612349146650951718) (lf 3375445)) (node (lf 1351843) (lf 1777863) (lf 1007715) (lf 3539327))) (node (node (node (lf 2483134469) (lf 138553901154406) (lf 2483134469) (lf 2483134469)) (lf 132504104607913) (lf 9003002018649834291348) (lf 141304358969585)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 69825498701903) (lf 3195179)) (node (lf 1253401) (lf 12953575599) (lf 1958123) (lf 3440993)) (node (lf 30239724199943) (lf 7315529805) (lf 1859795) (lf 100066027552796))) (node (node (lf 2617319431) (lf 11363464594523139899412) (lf 136903762043093) (lf 3187075)) (node (lf 46732801122309) (lf 33539064504349) (lf 14967038159) (lf 3408183)) (node (lf 14698111123) (lf 175926223028272) (lf 8855504637150434525356) (lf 3309933)) (node (lf 385069) (lf 5302181903) (lf 17114783959) (lf 2031651))) (node (node (lf 9731907719) (lf 1396149973036711958) (lf 9150593986187843240088) (lf 3293449)) (node (lf 117110136348821) (lf 139101174472891) (lf 59930162274341) (lf 3547567)) (node (lf 1581213) (lf 13758931077) (lf 140203773452463) (lf 3219847)) (node (lf 7315234829) (lf 62128917192721) (lf 16980599003) (lf 2031784)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 186922681647172) (lf 14093884496544365527102)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 139103053717661) (lf 3391773)) (node (lf 12282175639) (lf 69823350956079) (lf 1892521) (lf 3490133)) (node (lf 1351717) (lf 647245) (lf 811059) (lf 11275534360))) (node (node (node (lf 4630814725) (lf 16644964464) (lf 4630814725) (lf 4630814725)) (lf 3557187603) (lf 1540282755446358038) (lf 141304224751857)) (node (lf 46730922074131) (lf 8254890043) (lf 123710025195735) (lf 3326251)) (node (lf 1261021641035644936) (lf 140200551866551) (lf 68727060930661) (lf 3539297)) (node (lf 10847144912192639614982) (lf 14832771277) (lf 16712114389) (lf 126454307012636))) (node (node (lf 4765048839) (lf 11363464594523139899412) (lf 16711885015) (lf 3260675)) (node (lf 99516071190675) (lf 35738221977629) (lf 193520556818512) (lf 3522871)) (node (lf 1279055281468424212) (lf 581699) (lf 62129856897071) (lf 3408241)) (node (lf 1532077) (lf 14966972615) (lf 16577650871) (lf 12215189558))) (node (node (lf 9731907717) (lf 105015777091735) (lf 8255135771) (lf 3293453)) (node (lf 7822230220957885309074) (lf 106115557138605) (lf 13134568224772871192612) (lf 3211591)) (node (lf 1843353) (lf 56630687948871) (lf 62129856946225) (lf 3391869)) (node (lf 15906218149) (lf 15101206733) (lf 2072701) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 16644735060) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 186922681532436) (lf 9445881521099733975230)) (node (lf 82814444134824463330082835) (lf 136902151184565) (lf 9298167940976811278492) (lf 3178789)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 1974441) (lf 3424599)) (node (lf 10773348923200854310916) (lf 1695949) (lf 2056437) (lf 123155503644696))) (node (node (lf 10000375941) (lf 12550840499) (lf 9076798002144061571270) (lf 141304224686273)) (node (lf 29139004497941) (lf 12685107379) (lf 15101321431) (lf 3309873)) (node (lf 7969822186296669536392) (lf 17114325175) (lf 68727060930605) (lf 3457381)) (node (lf 127005875314855) (lf 15906611405) (lf 16980549813) (lf 1376291))) (node (node (lf 11208417415) (lf 9002857885867424759972) (lf 136904298930389) (lf 3350935)) (node (lf 117110136283283) (lf 68723839311901) (lf 193520556818512) (lf 3326271)) (node (lf 1269911) (lf 1728707) (lf 69826438291503) (lf 3506545)) (node (lf 3288703013) (lf 16040714383) (lf 8523849851) (lf 14228455508))) (node (node (lf 15944059559941) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 3277077)) (node (lf 47830433718291) (lf 139101174472861) (lf 15369543845) (lf 3162443)) (node (lf 10537345169) (lf 14430101703) (lf 1657386792662171696) (lf 3506557)) (node (lf 3288719399) (lf 6107603027) (lf 208915598770236) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 11216124826914795126800) (lf 8117540287063797563540) (lf 141304359002361)) (node (lf 14161191059) (lf 106115288604825) (lf 53332690034775) (lf 3211559)) (node (lf 12282159239) (lf 140200686117051) (lf 909419) (lf 3211615)) (node (lf 99517413499013) (lf 1794255) (lf 2023635) (lf 139648178307096))) (node (node (lf 13221798021) (lf 6863008549520194945170) (lf 9076798002144061472918) (lf 9482770506746634698944)) (node (lf 46732801155093) (lf 1548349) (lf 140202699612375) (lf 3473717)) (node (lf 10537361555) (lf 1441187619047702576) (lf 139104396091597) (lf 3424615)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 17114800375) (lf 12886237248))) (node (node (lf 1122313) (lf 9002857885867424645268) (lf 16711950553) (lf 3547567)) (node (lf 117108257235077) (lf 68723570745373) (lf 6913040483) (lf 3440961)) (node (lf 1827007) (lf 55531042021381) (lf 140203907735783) (lf 3539315)) (node (lf 4094009381) (lf 53331750412305) (lf 8523833403) (lf 15436415078))) (node (node (lf 9731956871) (lf 9076653868811560468630) (lf 121510733455517) (lf 3375385)) (node (lf 47832446984211) (lf 139100905906333) (lf 61029808136231) (lf 3293515)) (node (lf 15100747921) (lf 127008023109831) (lf 16175194349) (lf 3408255)) (node (lf 7449468967) (lf 14430150867) (lf 9445872513899808129212) (lf 139650191573046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10b22f1c5230bc5 0x1ec241bc36f0946 0xafc1678601091e 0x9d42d0827c9073) (w 0x1a0c3b1872684eb 0x9542cd825e84fb 0x38c0cf82f904ab 0x97e11a8278833f)) (q (w 0x1c9e071819b04a9 0x10ba41dc5d70c15 0xca40e9483d87ea 0x16243054329863e) (w 0x21063b88732907f 0x165c2ff48438e9e 0x2fc12545ff8c06 0x10da422c22b0c07))) (q (q (w 0x1c4a423c5c7098a 0x1df436248498efa 0x99c425c67f0d8b 0x2fc426c22b025a) (w 0x21463b8876e909f 0x21562f888538e4a 0x216629c885789a6 0x19143238697032d)) (q (w 0x83c042485b800e 0x217607e812c810b 0x19fa42fc54b0c11 0x99a430c42f1092) (w 0x219630588638b16 0x196c32e87810d9a 0x10ba433c7170e36 0x166420f48698b22)))) (q (q (q (w 0x168c210441f884e 0x21ae2da85f9084f 0x17e2436c22b04cd 0x21c62da886f8bca) (w 0x10ea439c3f50821 0x1dea43ac1110b8e 0x21e63b688778efa 0x10e621c859f087d)) (q (w 0x108a43dc4b306ee 0x21fe074887d86d6 0x17c4440c8510e9d 0x2dc12548838aea) (w 0xa943e84885859e 0x163428048879012 0x16b430f886e9113 0x16c42db883090df))) (q (q (w 0xc7419381d29117 0xc9e26f8500863b 0x2236232845b102d 0x17f2347c7710d1d) (w 0x1082447c5e50c4a 0x1df4383489181c2 0x5d440448938e26 0x1a4244bc821112b)) (q (w 0x54444cc6bd0ec6 0x1d6c2c94247848e 0x226e383875b8cc2 0x221a44ec7710db9) (w 0x187c405489f8546 0x18cc40648a18c56 0x1be241ac8a1106a 0xa7c3f348a18ece))))) (q (q (q (q (w 0x17f214fc887113e 0x16dc44748878bca 0x1df4391489f85e6 0x135c452c77b1147) (w 0x22a628c87f0914f 0xa743f348ab8f9a 0x146440b42998532 0x1d8c35e48ad8fae)) (q (w 0x197439584d6915f 0xcfc459c6e31163 0x22de1958616916b 0x20c441986251011) (w 0x1d5438c4835906a 0xcdc13a48b98e82 0x1f3c28c87fa9177 0x172419b8278917b))) (q (q (w 0x23063b88708917f 0x228c38948c38e4a 0x231639284d89147 0x1832463c7090cb2) (w 0x232639186610ef6 0x1b8c465c72d0e55 0x233e44e86ba919b 0x11be23782b30279)) (q (w 0x1fd2468c5cf04f1 0x10f23fac80d117e 0xa843cd48d386f6 0xa7e14f878f0f2a) (w 0x17d246ac5d70c0d 0x16b42e948d78eee 0x236e3b1870a91b3 0x23760a884150d22)))) (q (q (q (w 0x1c3c32e86c10499 0x23862c4860691bf 0x1822471c3650839 0xa943f848e58bae) (w 0x17ea14cc2990f9a 0xdf421f48e78bca 0x224221fc5c70992 0xdf421c48918b7a)) (q (w 0x23ae186860a91d3 0x146441048ed8bae 0x1df436d48ef8fb6 0x23ce36d834691e3) (w 0x182447ac77b0cc2 0x23e63be876c91ef 0x1b6a081c6790205 0x3843d546798d8a))) (q (q (w 0x168412c48fb8f4a 0x23fe1b2841e91fb 0xc62480c22b0499 0x240e2c5822d0c0e) (w 0x24163eb80e10f99 0x205a483c77d0e99 0x19f2484c7f101c2 0x16942fd46538ca6)) (q (w 0x19e41a3467d8b36 0x1a4e32e86929217 0x24362d685b5102d 0xe5435687210dfd) (w 0x6d413d490f8396 0x244e2e185d29223 0x245606b823904b1 0x6a48bc2270695)))))) (q (q (q (q (q (w 0x66412a491986fa 0x72c32b86ae9237 0x24762e482788d5f 0x17f248fc1b504e9) (w 0x21d2490c2fd0b6e 0x36c3f648758992 0x18323f6c8fb01b2 0x16d421048fb8a96)) (q (w 0x8d412c4923891e 0x249e3b886ba924b 0x204e3e488130035 0xa9614682a50ff5) (w 0x24a6248853f0bfd 0x1c3c495c72d0d81 0x8ac46f8412925b 0x1144232881c91bf))) (q (q (w 0x1cdc3aa870c925f 0x24ce27684131263 0x29a49ac37d0879 0xbf412c4937827e) (w 0x24ee0d882749273 0x1dea197c32f03a5 0x23d430648f191e2 0x24f6467834891eb)) (q (w 0x175c297854b1105 0x2506396870e927f 0x24624a1c32304f1 0x16a421e491986aa) (w 0x1df63be873a928b 0x9ea4a3c5dd0c15 0x11da4a4c59f0b52 0x1644209494b8bce)))) (q (q (q (w 0x1ab635681ca929b 0x1dea4a7c5bf0ba5 0x241e304877b920e 0x9ea4a8c83f085d) (w 0x62c3de89538b9e 0x16dc49c47bd8312 0x42c00d4939846a 0x1ffe40a87ff0226)) (q (w 0x1dca40ac6790685 0x17d41258955915e 0x1dca4abc0b705ba 0x25542fa49598ec6) (w 0x257629785f692b7 0x23fa239c4730b55 0x233c125495f891a 0xc3440a826492c3))) (q (q (w 0x259644e876e92c7 0x164412549678686 0x1c5e3b1871692d3 0x1b224b5c5e50c25) (w 0x25b63c086c98ec6 0x192a4b7c60b04ca 0x1c35489718ec2 0xbac17d81d292e7)) (q (w 0x1c4b886fa92eb 0x1dbc2fa4971872a 0x214c2fa49778cb2 0x9224bdc4d912f3) (w 0x1d8437d497d8456 0x26062c384ea92ff 0x10b24c1c23504b5 0xc341a34985894a))))) (q (q (q (q (w 0x26261158264930f 0xbb617682ff03a5 0x195217fc8a50c15 0x8e405346558cae) (w 0x103c2c684e88caf 0x1cce32c87090e66 0x96419681ed03a5 0x262e11a825f04b6)) (q (w 0x1c6a4c6c8490ed9 0x2646366898f8e5a 0x134a4c9c23b03a5 0x1c4c33089958e46) (w 0xfd4389c42d0cc3 0x26660628410932f 0x13624cdc5d70be9 0x230c269485390a6))) (q (q (w 0x267e4b385f4933b 0x92c467c8cf0685 0x268e05f88729343 0x74a4bcc97909a5) (w 0x25942f949a58bda 0x26a61688349134f 0x1f5a4d5c99104d1 0x197c34349ad88b2)) (q (w 0x26be1f384d68d0f 0x1dca3d2c0b90f49 0x162420849b191b6 0x1dcc38789b38bea) (w 0x1af4360865b0cba 0x193432580068cbb 0x196c38584108c97 0x92c3b985910c9b)))) (q (q (q (w 0xb4432dc65d0bea 0x8d412b46bd817e 0x1b3e32f86ce8e17 0x1b0a387c0bf1201) (w 0x25cc0e5465f8cbe 0x240614389828d87 0x162c4b9c65d0495 0x1af416880bf1307)) (q (w 0x26d63e887cd0d7b 0x1042354c6a90395 0x26e62f889b79362 0x1db420885890be1) (w 0x161c27449bb8e0e 0x1bee37d8394937b 0x74a172c2e503a5 0x1ea4174c2f905d2))) (q (q (w 0x25942fb4807900e 0x26fe2c485f492cb 0x1964384876f081e 0x1d4e3aa87529383) (w 0x13642be89c38e52 0x130c0a18476938b 0x1dc434041438bd6 0xec12c49c78d76)) (q (w 0x272e0f682589393 0x1e924e6c0bf0499 0x162c47547a5817e 0x273e143870a91d7) (w 0xaf24e8c6df068d 0xa1c12f41418282 0x27562c5860a93a7 0x1a4ebc8c10d01))))))) (q (q (q (q (q (q (w 0x1042322c6470c8a 0x16aa323c6590e12 0x26ac21849d9814a 0x265e25289969357) (w 0x276e11a8287117d 0x4b2295c52b1349 0x10424d2c41113ae 0x1d8c34149dd93ae)) (q (w 0x4b44efc6df0d07 0x278e054812c93c3 0x261625286611309 0x18524f2c3f51349) (w 0x227438449e78bca 0x22762b884d68e13 0x27a632c86bb0495 0x277e1a489df0261))) (q (q (w 0x27ae2eb830d133d 0x4ca4f6c3370c39 0x162c2fa49ef8176 0x1aec3b789f18496) (w 0x24ac12546598cb2 0x135a35dc12d0d0a 0x1faa3b7c4331146 0x16aa495c7d9094a)) (q (w 0x24da4f9c403047a 0xcc430e493781aa 0x1ddc36089f093eb 0x27e646684d893ef) (w 0x231e1fa88c71331 0x25ce16e80c512e5 0x17c2467c8cf0491 0xffc21d49fb8a5e)))) (q (q (q (w 0xe54450871e93fb 0x17b44fa44ad895a 0x1cb437183488e3f 0x10c2395c4d90e56) (w 0x9b613688a19322 0xb924c8c77713f5 0x7b418142e585de 0x181c3bd857683db)) (q (w 0xd1c33c826a93eb 0x28061ad841e93ff 0xd224d8c9b1081d 0xb5c1a449e193c2) (w 0xa4408782789407 0x241e4838576940b 0x281e28085870c1d 0x21ca444c8890861))) (q (q (w 0x13d412b4a098172 0x174c2ce85a10bf6 0x152c30344f58b62 0x28363b187809417) (w 0x283e2d784570ba5 0x10da4acc9590e69 0x27244e74a118966 0x12bc21b49c9846a)) (q (w 0x101c21e4a13880a 0x285e08e8812942b 0x224e41e88930821 0x4aa50cc4bd0c2d) (w 0x27740954a1b8d0e 0x17cc47c873a93bb 0x1cee26f852f0a06 0x175c47cc9b70be9))))) (q (q (q (q (w 0x1fd607987f4936f 0x137250ec18f04a9 0x16342824a1f8932 0x15dc3b187509443) (w 0x8240de47518e7e 0x288e2d4894904f2 0x1cea3a8c7510a05 0x15da512c5d70a96)) (q (w 0x1d0c28248439086 0x1c6e38d858f0e5a 0x9b2513c5870a01 0x1cd2136c4310e36) (w 0x24c4274471b8ec6 0x24c6506873e8e6b 0x17ca3a0c7550e81 0x1d5439b4a0d8a5e))) (q (q (w 0x96415a81ec8e6f 0x6ec13b41ed84b6 0x1d561f984308377 0x9da510ca210861) (w 0x27f2514c5c9064a 0x38421144438886 0x195632a800693fb 0x10e2515c4af0871)) (q (w 0xcd41974a2d896a 0x28be0e88302865f 0x6862dd81a104b5 0x1854518c20b04ed) (w 0x28ce2e485e5066a 0x8d412f820904f5 0x16742f481d30413 0x28d626f85028bd3)))) (q (q (q (w 0x9d24e5c9cb04b5 0x287251bc1a5060a 0x1b9c3724a1d857e 0x28e6197825e8dcb) (w 0x28e24c5c2091315 0x172412f4a398b92 0x28cc4ba4a3b864a 0x15c13b4a3d846a)) (q (w 0x2906498860c947f 0x74a39fc7630e7d 0x224a173c2f505ce 0xb5c3d3476387ea) (w 0x158c29547a78ffa 0x1eba3fec61b0c2e 0x185a3d7c82705ae 0x162c2ea8267060a))) (q (q (w 0xe544bf86ea9127 0x25fe297853506c6 0x290e11a810f117d 0x14ac0e983310c2d) (w 0x18642ce861a948b 0x2161eb80848c33 0xe0a11fc18b047d 0x149c2b4438386aa)) (q (w 0xd661ac84e08a4f 0x21ea205c3570815 0x6240df44e18896 0x6f60c481bc837f) (w 0x15122a3c5250a8d 0x61c0d145258a4a 0x15162d889ce8347 0x24022b4c5c313a5)))))) (q (q (q (q (q (w 0xa0451d461b8b62 0x24061428a4290f7 0x6ba29ec51d0a79 0x6140d641af830a) (w 0x6b61a68362830b 0xdd21b1c34f06e5 0x60c0ca4373869e 0xdd628f855a832b)) (q (w 0x15721b0c34d06c1 0x60c0cb451f8a3e 0x10fe090843e832f 0x201a2adc7cb0ffd) (w 0xa1c4e4455d8f7e 0x1ffe2e18a048f97 0x1fd2403c5bd13f9 0x167c51147f581fa))) (q (q (w 0x20e62da88389393 0x240a4bfc51d12fd 0x60c42d49038456 0x194632880068307) (w 0x1a324c649000d 0x19cc04b40078c9e 0x193e35281ca812f 0x72a339c6a70395)) (q (w 0x1ac410141cb8d56 0x1a9637b83948407 0xe52353c6f90729 0x1bfc1ca46ab8dfa) (w 0xe5638083948d63 0x164a37bc75d0b25 0x1da42f145938ebe 0x178e3b585e28df3)))) (q (q (q (w 0x1a1237bc7710ded 0x1b9c34a46858e5a 0x25e37380968d2b 0x193a101c6e70405) (w 0x1d94352464f8eca 0x1a663b386988d4b 0x19ca324c7670c91 0x1d9c35346738ece)) (q (w 0x1a6e3b0869a8d4f 0x1baa350c7610d41 0x1d8437846e78ec2 0x1e3a480068dd7) (w 0x1aaa0e5c7490395 0x1c8433346ab8e92 0x19be390866e8ccf 0x1942378c7210de5))) (q (q (w 0x1c8435846518e42 0x1b5e36c86d68d63 0x19a234ec6d90d39 0x1b6436946698db2) (w 0x19c636c86708da7 0x6a1cec39d0035 0xd4c00d435786ae 0xd561aa801a86a7)) (q (w 0x6a1ccc3990035 0x200400d46d98faa 0x6e407801a8de7 0xe8200cc0190741) (w 0x3c1d046fd8f82 0x5600a83a0801f 0xd621d0c7c50df9 0x16c43e5418d831a))))) (q (q (q (q (w 0x1b663dc86d886b3 0x6a379c7bf0de5 0xd344bf401b8f86 0x44c08586f28dfb) (w 0x100c1b583568dff 0x16d42428421083e 0x8bc11686c28e03 0x272c01a81a28e43)) (q (w 0x64409403584b6 0x1cb6415800f002a 0xd243a4c6590db9 0x204a3aec0c5059e) (w 0x99a3afc1130216 0x9da3b0c7870d9e 0x7c42fe476583da 0x168c3b4c5470ecf))) (q (q (w 0x16d4210841f076a 0x9623b5c48510d6 0x16942f689cb0606 0x1dc6197891c8bdb) (w 0x1f0606880df0db1 0x16dc11a819b04b5 0x17b62cb85ec8f8b 0xed43b4c7690bf1)) (q (w 0x16d443885e5083a 0x1dc46e47cb890a 0x42c36c407786be 0x1cdc275410b8226) (w 0x24f412447d58d7e 0x203e01d82569003 0x17c242dc6e906c1 0x210442884eb0b0e)))) (q (q (q (w 0xfe41fb897092ff 0x274e4eb8416939f 0x163412a818f09d9 0x27f620b840f0152) (w 0x27f2502c1ef0a8d 0x28124fec8c11082 0x17ec2fe8257076e 0x92a511c59d0b42)) (q (w 0x253649388c1129a 0x185a32dc9830cb5 0x15242bb49838bca 0xec0f781a29477) (w 0x17f42d2825704b2 0x3d43254a438bfe 0x251e2508946948f 0x29261ee83e10729))) (q (q (w 0x10f2525c5310ae9 0x8dc0a04a4d8b46 0x101c08d80a68283 0x34c09f8239149f) (w 0x41c003867a94a3 0x295645284d294a7 0x99a4a3c4a1128e 0x295e07a82338466)) (q (w 0x8d414081231285 0x134a4a1c7fb0b9e 0x171c4c14a598942 0x21dc41f841094b7) (w 0x134c39287231182 0xb8c0e586d0907f 0x13241958a5a94bb 0x1c33b4a5f8c4a)))))))) (q (q (q (q (q (q (q (w 0x298622284208cef 0x39c2104a6381ce 0x299e2db848f14cb 0x211a534c3b70bf9) (w 0x11f43964a6b86ee 0x179447385fd076e 0x29b624588e2876f 0x10dc04d80e91231)) (q (w 0x11f425f84770842 0x11145358a6d0e5a 0x17941ff87c90b6e 0x3a42104a6f8b8e) (w 0x131c260872c94e3 0x173c091843b14e7 0x29d61ff844514da 0x140253bc0ab0ca1))) (q (q (w 0x99253cc4df0a96 0x18944c14a7b8b16 0x29fe140827894fb 0x291a540c3e109b1) (w 0x4844744a4781f2 0x1b3c43b88649507 0x20b2432c72f0e46 0x2a1628e85230be6)) (q (w 0x25fa543c5d71419 0x72c36a4a898a5e 0x17c218bc2ab062e 0x15cc26c4a8b8a46) (w 0x24d60908934951b 0xb2c547c5db0be9 0x2a462e3861c8597 0x204a43fc5bd10fd)))) (q (q (q (w 0x285a549c11b0242 0x7ec3044a17824a 0xd342074a9583f2 0x18944734a9786a2) (w 0x7dc53d8a949533 0x1a943814a7b83f2 0x1954376470387d6 0x2a6e1a6802d06c2)) (q (w 0x2a7611a828104b1 0x2a7e1ff84450875 0x2a2a550c3371305 0x7642fb4a8b8a3a) (w 0x14e41ae87329547 0x2a3e1628a8e954b 0x1412066c6770199 0x7dc51a4677809a))) (q (q (w 0xd744e741fb83f6 0x2a5e54b8411082e 0xf261e283c90a01 0x1ece17982f10f65) (w 0x2a762db82f31539 0x185a33bc04b0ced 0x179419b85c70992 0x2aa62c78266954f)) (q (w 0x2982555c4df09d1 0x16942fe4a6187fe 0x181a556c5b704ba 0x2abe25384d70786) (w 0x298e2de83ff14c5 0x29fa558c9bd0be5 0x15040d14a7f846a 0x2bc04a84109567))))) (q (q (q (q (w 0x2a8e0ee8aa2812b 0x234e1ff844511a5 0x10e255ac12304fd 0x182255bc36d093a) (w 0xecc24b4ab98bbe 0x15044734abb8846 0x221a55ec5b705f6 0xd5255fc5b70c42)) (q (w 0x1d1c29e4ac18032 0xb54361453d8d62 0x1d1e3108abc8d87 0x10f2561c6d50631) (w 0x2b162e7837d024a 0x2b1e34186df0685 0x124624884810e59 0x2a4e5498a730871))) (q (q (w 0x1b1443b88eb04cd 0x2b26343813091d7 0x13a2565c32b0c31 0xe942f88acd92b2) (w 0xdb421c4acf8a72 0x259e4b3899a95a3 0x2912569c3c109a5 0x2af452d896b041a)) (q (w 0x1c2c1ac81a295ab 0x25e256bc2870b62 0x1b3c3a24ad98bae 0x267e16b899e95b7) (w 0x1ac24d3c9a70685 0x9aa56ec4a70942 0x1bea425c1311096 0x20fa56fc4a70942)))) (q (q (q (w 0x111c2104ae18172 0x23342694ae387fe 0x18bc17e8928919b 0x2b9609188be9253) (w 0x1362573c61f11cd 0x61c12b4ae987c6 0x2af41944aeb8316 0x2bb60aa80ec957b)) (q (w 0x1e863d082f115d5 0x2b061bb837d1581 0x2bbe36d86c504cd 0xd22578c3ff10fd) (w 0x2bce16a853712ca 0x2bd61bb84c7086d 0x2742475c30d11d5 0x14a40c649d18d06))) (q (q (w 0xc3447588f2831b 0x10d43de89c88a53 0x230c208443584c2 0x962479c4d30f7b) (w 0x834293480f901e 0x296e52d896b1393 0xe32534ca6915cd 0x152451a4af780a2)) (q (w 0x2bee15f897895f3 0x229626988a50c0d 0x21c2572c23515c9 0x185229fc53f0916) (w 0x2b5a57ec5630672 0x6ea57fc287147a 0xba412c41bb8666 0x7bc2a24b0181ce)))))) (q (q (q (q (q (w 0x179451e8aff0bf6 0x2bfe14385b10c3e 0x17ec4078ab304ad 0x1042559c59d0b42) (w 0x7ec1a34b038172 0x2c1634d819483f7 0xd8a1e4c3c909ad 0x145c3214363809e)) (q (w 0x2b4e56984d8960f 0x2c2618581a904c9 0x291c585c1ab04d1 0x2c3635686a90ca2) (w 0xf0e1e183bf0a01 0x8641a443c98792 0x2c460d88276961f 0x105a589c4bf086d))) (q (q (w 0x140a58ac35f017a 0x17542c3861d0a92 0xb442f94b178bea 0x170422985d29633) (w 0x126c1cd84949637 0x126e0798274892b 0x27d62a585d713e9 0x236258ec5270c29)) (q (w 0x214450648d98c62 0x18a44a74b1f8efe 0x2c8e1e783829643 0x241a592c5af0845) (w 0x1b62483c52f0bae 0x2362593c109021a 0x107a231c4630b86 0x13cc3b44b29890a)))) (q (q (q (w 0x253e315894e9657 0x2cb63918849085d 0x17da597c589085d 0x2cc6168852f159a) (w 0x10ea596cb2d09a5 0x160454c4b33822e 0x279c2b182e70696 0x175c4bb877e85cf)) (q (w 0x25e22c0c2dd1076 0x23044cc82dd0b12 0x279a4bbc4d30e4a 0x18cc2e94a998c4a) (w 0x212441e4b358b5a 0x19c63388a48966f 0x15f259cc1770f11 0x1ac1ab457d87ce))) (q (q (w 0x8741f389c49677 0x2cfe2df87ea967b 0x288a5a0c9c309b1 0x13dc0d14ab39566) (w 0x25642fb4b43807e 0x2d1e2c48b2c968b 0x1ba40d64b4992f2 0x214c2fb41ad8c8a)) (q (w 0x96c4e581a28dd3 0x2d2e2de825890a7 0x1b62518c20d1461 0x10f25a6c119023e) (w 0x34c36c4b4f87fe 0x3a406b86d896a3 0x170c51f856896a7 0x28f42fe4a3f846a))))) (q (q (q (q (w 0x28f62d885e50c3e 0x223a5aac0570379 0x134a5abc2f7091e 0x154430342ff85fe) (w 0x22e645c850496b3 0x15d25adc3970925 0xffc20e477b8ef6 0x2d7e2df898296bb)) (q (w 0x186430b8a310a55 0x272c5a14b61865e 0x227e44f87e896c7 0x10725b2c62b0c2d) (w 0x22225b3c45506d2 0x19fa444c8490efa 0x38c0d04b37966e 0x2da626f84ea8343))) (q (q (w 0x2cb25a8c0e316a1 0xd225b5c49f07f6 0x2db616a8aa39546 0x10c2235c46b0821) (w 0x8ac1254b6f81fa 0x107401e842096e3 0x4b25bac5af16e7 0x2dde05c89d393a6)) (q (w 0x105a5bcc5190fa5 0xc344334b7b8172 0x12942694b7d894a 0x2e06496824a96ff) (w 0x107a5c1c5630c31 0x184a5c2c0e506d6 0x21d22afc5c50abe 0x108a224c3ff0892)))) (q (q (q (w 0x3141254b8786d2 0x13e627c84249713 0x2e2e2b084cb0c31 0x2e362da848f0c01) (w 0x16cc2f282f50bf5 0x1a6c0cb42f58a86 0x17ee2f28afc8b67 0x10f25c7c65f0e71)) (q (w 0x10ea21ec43b079e 0x92a5c8c5c1088e 0x9625c9c75b0d72 0xa8c58d4b95852e) (w 0x2d7e30f8b5e8547 0x2e5e36e88c116f5 0x2e6621083b30845 0x204255dcabb0841))) (q (q (w 0x2bbc1a14b7996f2 0x14025cdc2d115df 0xae430b4b9d8a92 0x16421d42b98576) (w 0x170449a4059886e 0xed42a342bb87fe 0x2e861c08438973f 0x17041ff844700b1)) (q (w 0x12ee25d84dc9747 0x2ca643584f31651 0x2e9630989c90c2d 0x16c45ca4ba78b7e) (w 0x2ea625288ec972b 0x29b25c3c5b9170d 0xffc2228a6d8b6a 0x2eb62638a829757))))))) (q (q (q (q (q (q (w 0x2ebe12c81c304b9 0x2ec62ce85a300b1 0x2ece25b844b1505 0x10825dac369083d) (w 0x4545d04bb78806 0x252e257894a9743 0x2d5a5c0cb810825 0xc341334b578b6a)) (q (w 0x3f45ddc22b1773 0x170422785d2977b 0x2f06453860c977f 0x17ea01ac0750069) (w 0x188456a45fb8c42 0x2d761b48b5c95ab 0x2f0e20284c10875 0x27b25e2c4050875))) (q (q (w 0x187c2e949ed8b92 0x16d420e4bc78b5a 0x6dc13d4bc9890a 0x3842de825a9797) (w 0x8d42dd825a979b 0xd601a8136979f 0x2f462e4833704fd 0x2f3a5e9c28304b1)) (q (w 0xd0a5e7c283033a 0x1bc1c64bd585a2 0x2f6605f885c97af 0x9da0a0c3310281) (w 0x172c4694bdb8b9a 0xc44189890e91a7 0x2f7e2eb885697bb 0x19525f0c5d71149)))) (q (q (q (w 0x195a5f1c0b3018e 0x252a5f2c40301ae 0x28624a5c47b080a 0x2f9e2d1859f0c46) (w 0x2fa61f683ef0029 0x1b1407e886904cd 0xad40e94beb9092 0x2fb62fe85f903e2)) (q (w 0x9d25f7c15504a9 0xc40e24bf1821e 0xcc0e240318072 0x1c841254bf38076) (w 0x2d762dc8b5c8e43 0x2c4e2e384051625 0x1aa2471c48311c5 0x78c2fb4bf58b66))) (q (q (w 0x83c1eb852683c7 0xb6c0f18248841f 0xdca0f1c851124e 0x14643db43d7877e) (w 0x2fde16b89788f6f 0x4b25fcc1b704ed 0x7a40e24ac7958e 0x2ff61908b1097f7)) (q (w 0x24425ffc5d90eb5 0x11145784911824a 0x1ede3db87c695e3 0x29a0ddc5cd0375) (w 0xccc13a40a78b32 0x21fe22d887e8f8f 0x96a470c8e1085d 0x11145c34c018b52))))) (q (q (q (q (w 0x29042814c0387fe 0x16c414e8b1a9483 0x30164b686089637 0x301e2eb84a50c0d) (w 0x7ce1dc81f30a8d 0x2a62231c29108c5 0x282a54cc5c9064a 0x16b457349319262)) (q (w 0x2b8e2d78ae295cf 0x2e4251fc287147d 0x189417a4b9187fe 0x2f1e2df8bc685eb) (w 0x1f125aec44516b9 0x16e45b347c58506 0x2d962df8b648b73 0x2442538c5bd14e1))) (q (q (w 0x115438049118b9e 0x17b62f285ec8e03 0x29d2534c5e514d1 0x188c3e54a758b6a) (w 0x288e2ca8a228f97 0x2c021dbc5b5076d 0x171c52d4b018b7a 0x2ace2ca8ab294b7)) (q (w 0x290a51ec2871479 0x18b455e4a438b6e 0x2d9e1788bee957b 0x2bca03bc0c300ed) (w 0x17245b04af38436 0xb9e31282e696c3 0x2e077800b01e1 0x2b52077c61f14d1)))) (q (q (q (w 0x1b440940f18b8e 0x26450a406d8fce 0x240088aec942b 0x1edc05a8a7694d3) (w 0x2ab42d184f894ef 0xbf424785fd0bfe 0x70c0d144f981ce 0x7bc2128259007e)) (q (w 0x2ab42ff85a30b4a 0x123c07382fd1242 0x64c12641a38b6a 0x6b63db81ac8387) (w 0x2482556c62312d5 0x16aa240c5e70902 0xed42ff4921831a 0x244e143891295ab))) (q (q (w 0x16844038b631799 0xa7407085d30b3e 0x2e3c276480788ba 0x17245504aed849a) (w 0x2cde59b812c9543 0x2d8e2c5859111f1 0x10ba5c7c0470309 0xdbc4b84bef81ee)) (q (w 0x1edc41e842d01ee 0x302629884e892e3 0x302e0b081630291 0x1b0a606c1ad081d) (w 0x104420785f5005a 0x1b0e3db88511182 0x322607c1ff0a3d 0x3263db86450cea)))))) (q (q (q (q (q (w 0x28322b3c5670c39 0x2d145b449819302 0x304630f896a968b 0x228e26788a31079) (w 0x3f407f81010191 0x7dc0ff857a8193 0x2d662c48b589827 0x282a50cc32b1431)) (q (w 0x8d45e948a7914e 0x994025810497a7 0x14c21c410584ce 0xdec509405380a2) (w 0xdac5eb4c158b96 0x1774254860697af 0x306637a8372982f 0x1edc25484ab121d))) (q (q (w 0x180e11686029837 0x191260ec6231541 0x1edc00346458f6e 0x19263db8648800f) (w 0x19524e7c7b7139d 0x1edc32546558f6e 0x19463db86508c97 0x1aba356c7b70d59)) (q (w 0x1edc35446af8f6e 0x193e3db864e8d53 0x72a339c7b70ce5 0x1edc54b41cb8f6e) (w 0x294e3db8a52952f 0x2972487c7b7121d 0x1edc0664a5d8f6e 0x2a6e3db8a9a819b)))) (q (q (q (w 0x291a18bc7b7062d 0x1edc5864a478f6e 0x2f763db8bdc961b 0x2f8a390c7b70e41) (w 0x1edc5fa4be38f6e 0x2fd632886ac8f6f 0xd0a60fc0bf1341 0x2902610c7870dca)) (q (w 0x198a520c4df0a96 0x612331c0650c8a 0x3042611c6a90d42 0x12ac3064c118b7e) (w 0x309e22688d8984b 0x23ca41fc4a5107d 0x3f459b4c29893e 0x30b632a83949857))) (q (q (w 0x1df4134858f0a05 0x30144c44c2f8d9e 0x30160d485570626 0x101c2e7811d0875) (w 0x2b561d98ad49863 0xcc619c3af0719 0x30d61b28b9916e6 0x1eae05f80b70f55)) (q (w 0x924125802b0305 0x40e3248102986f 0x30e60e681d10601 0x1bea61dc2830e15) (w 0x264a61ec4a3093e 0x1dc613a87710362 0x214449380c513e1 0x27c6197861c9327))))) (q (q (q (q (w 0x2f2a5c4c2cf1711 0x116c20f45cd8b9a 0xe325e5c36b01be 0x30fe1b5841f0066) (w 0x310611580fd04cd 0xdce37d86eb06e5 0x241a621c5d710bd 0x2b4428349078a96)) (q (w 0x311629b890e95a3 0x9e23abc8b10ead 0x20aa458c27716aa 0x30623f1c7e30a32) (w 0x16445b7482b8caa 0x3fc2174b5584d2 0x103c01680c89833 0xf404d83548193))) (q (q (w 0x129407e8528807b 0x12945be84328a53 0x31264a4843a988f 0x6525f8c28d17e1) (w 0x7942754c4b8056 0xb3435741e583be 0x70c5864c4d8582 0x10445b1889a989f)) (q (w 0x166c13b489b85ae 0x314e16a890e98a3 0x28861b881011441 0x95a62ac5d90be1) (w 0x310262bc5950b42 0x1d843064815902a 0x3f41868b7d10d2 0x13fc4b74c59894a)))) (q (q (q (w 0x12945be8c4710d2 0x311e07e830d18b2 0x152c2eb8b1f0c11 0x15dc19e885e963f) (w 0x21443a68783141a 0x14bc39e877d0e82 0xd2262dc5d70a96 0x14c448748cd919a)) (q (w 0x21a43b04c5d8a66 0xc3407e88ed10ce 0x219e0568b0c8ec3 0x21a625385550c0d) (w 0x100c11e8119126d 0x29862da8a60926f 0x10b2586c3091571 0x294a1dfc3bf16b2))) (q (q (w 0x3ec32a4b59812a 0xb242f94c5f81ee 0xa0c12f4c618bb6 0x31962eb8a0a98c7) (w 0x7762bd81dd0ae9 0x3f4024804716a9 0x173c091844296ab 0x292429a857498cf)) (q (w 0xc3c18486ac98d3 0x31b6513885e98d7 0x31be13381fd04d1 0x152c50585870a05) (w 0x31ce080864a98e3 0x140a510c1ab1441 0x4da63ac1fd0402 0x1c33d4c7781be))))))))) (q (q (q (q (q (q (q (q (w 0x145c3204105820a 0xd6c1ed838c8cf7 0x31ee024866298f3 0x260a60ec4bd1839) (w 0xdc42184c7d8c46 0x103a63fcc5f0caa 0xf5c2164c8186ba 0x19a6334806487af)) (q (w 0x17ca53fc32314fd 0xc343044c838bb6 0xb840e586d0990b 0xb340c8825085c3) (w 0x320e1628c828da3 0x23ea157c2af0eb5 0x17a251bcc71146e 0x6240e945e98fc6))) (q (q (w 0x9e413d831b0642 0x14843ad41898fc6 0x154c30645218a46 0x1e4454e87928a47) (w 0xc943df832e990f 0x17843ad4c898fc6 0x13fc2ba45e18d52 0x17241928a7c9917)) (q (w 0x323e121875a991b 0xca2119c0ff0465 0x1f8c0e943298fc6 0xc763f1831c83a7) (w 0xbb24c5c7e31315 0x1f8c17442ed8fc6 0xb963f182e485d3 0x25d2197c7e3065d)))) (q (q (q (w 0x1f8c52249758fc6 0x28e63f18a38948b 0x52007c7e3001d 0x1f8c00c40158fc6) (w 0x3c63f180f08033 0xb9a580c7e31601 0x1f8c57f42e78fc6 0x28f63f18a3c95ff)) (q (w 0x2b0255ec7e31579 0x1f8c5b04ac18fc6 0x2fb63f18bec96c3 0x27c25f4c7e317d1) (w 0x1f8c3b849f18fc6 0x1f8e118875a8ee3 0x40a157c231055d 0x1e4a081cb790122))) (q (q (w 0xb9412a8281052a 0x1e4e2ed87e2852b 0x1ab23f1c11f04e9 0x28742fb4c918616) (w 0x324e51889f0943b 0x65264ac19b0529 0x14bc54485f703be 0x158c1724c9790a2)) (q (w 0x326e1b684309933 0x277264ccc990695 0x6c41724c9d80be 0x30de0f18c36993f) (w 0x43c3b8c3370ee1 0x22fc2d286169943 0x328e2e4810f066e 0x1b6248bcabd122d))))) (q (q (q (q (w 0x245a55ec00f0032 0x16dc1798aeb0c4a 0x2bae57e8a44922f 0x25d457ec3391705) (w 0x329619c81d29707 0x9da47ec59511f9 0xcec58341c18382 0x329e16885f6960f)) (q (w 0x922654c0490861 0xb343564cab8b16 0xb5c3d14cad8582 0x32ae65585f4995f) (w 0x62e0c5818704b5 0x324a658c4df09d9 0x1e42649c5e50b92 0x1e363d2878d018a))) (q (q (w 0x159e2e283390acd 0x1e4630e871f1949 0x2afa3d2c1630f45 0x25d255fc6211706) (w 0x2f4c0c589cb1926 0x1f425c1c5b7046a 0x14bc278489f913e 0x15741978b109927)) (q (w 0x1efc2e4823505f2 0xcbc174891a85f3 0x118409b455d866a 0x184098446180ea) (w 0x247e089891e9237 0x88e111822503a5 0x896293839f1815 0x30743e74c0b841e)))) (q (q (q (w 0x32343e84cb38fd2 0x30ea65ac7e90f9e 0x6220cec5bb033a 0x32de12a88fd0332) (w 0xcb6199832d03a5 0x40a3fac87b0fe9 0x66461d4cb9818e 0x6cc040805c9977)) (q (w 0x6dc2658b1c8103 0x22fc45d8ca30b4a 0x1fd20d9c5c9066e 0x21ec3ca80f3046a) (w 0x13408147f581e6 0x32f64c7842c963b 0x32fe16681910491 0x2622660c2150681))) (q (q (w 0x147e28f8c0f0616 0x74a55ec0151579 0xd7c616431b8636 0x330e2a7857a981f) (w 0x1e722e6c2350b99 0x1f8a3cec795190e 0xaf40e94c87836a 0x25d4196893a998b)) (q (w 0xc6a664c2fb198f 0x1654588431b8642 0x67c12d82e9065a 0xc8611a819b0e4e) (w 0x332e05780bd0ca9 0x1182666c8c11901 0x2a541a04ccf821e 0x2a562a985768683)))))) (q (q (q (q (q (w 0x1d92668c1df032d 0x186c3e44765846a 0x262a0c3c1870f76 0x170c2d887bb821e) (w 0x61c0b788210fde 0xba41968b1099a7 0x170c2d882591396 0x4644094b11846a)) (q (w 0x2e43cd4cd5823e 0x5a428c8cd78f62 0x336605484a519a6 0x1e5c58880b90f59) (w 0x334c66c88210fde 0x1fbe25280a9030e 0x204c0e980a10579 0x95439385970332))) (q (q (w 0x6c40da82e917a6 0x17242ae8c6304ee 0x14642aec2351066 0x318e19a8bec9623) (w 0x1874205839f0a4d 0x270c2bd440b8b56 0x61c58888a89387 0x7140f4832e99a7)) (q (w 0x335a66cc5c904ee 0x1e7a66dc8331202 0x262c2ad87b50172 0x102a2adc0a904c2) (w 0x28c40db818d13b2 0x2d844f887650c4e 0x17b45c18a39065e 0x186c4e5819b0ab6)))) (q (q (q (w 0x2f3c66d85c30b62 0x2a4214840d046a 0x892205c49d0676 0x169411e861d010a) (w 0x73c0b58627036e 0x328c5f8891d1276 0xcdc6508c87021e 0x1fc43f9878d0b86)) (q (w 0x12743f78cd30816 0x1b0a042c0a9030e 0x155c3928091058a 0x2f842698b2d12f2) (w 0x265c1b885d707ea 0xc8466a85cd104a 0x24e441881691042 0x204404280a9030e))) (q (q (w 0x2cb458e8712839f 0x2e40618ccf1042 0xfd40e787b119ae 0x216054808504c2) (w 0x30e3d680b90f2d 0x21645485190109 0x6342d580a506ad 0xcbc51f8277036e)) (q (w 0x66c2ad85ed1472 0x170c2d8861b1396 0x8d45e78b1119b6 0x214454833b0152) (w 0x1bca042c0a9030e 0xcb408c8277193e 0x66c4c58235023e 0x16c430d82591396))))) (q (q (q (q (w 0x2a425288970b86 0x33540c440a5846a 0x95447e87270332 0xa520e7c23505e2) (w 0x9840c482090332 0x2bec47e4209846a 0x604410810f0412 0x73c3d88cd70172)) (q (w 0x202454e88310bae 0x182a0c0c0a50152 0x20f4182898f0f0a 0x6c42eb80f304ee) (w 0xbc4174880b1316 0x73e11a82591272 0x1ea2104c2bf1335 0x8243ce80b90f66))) (q (q (w 0x20f438a8851021e 0x9640e7898b01e6 0x2940c085c30b62 0x2a40c38261046a) (w 0x6c464a40a59152 0x21ec51480b90ebe 0x157440487b119ae 0x8d405482611066)) (q (w 0xbc417c880c8303 0x1bfc3ca41cf8296 0x20343d48a390172 0x8965fe82e48413) (w 0x272c0cd81cf0412 0x170c2d8861b04b2 0x22a405482350302 0x2a40c38085014a)))) (q (q (q (w 0xc3c1848c52810b 0x30a441f897910b2 0x12944cb882506de 0xc8466a88210b9a) (w 0x208c41885d702d2 0x2141fa8bcf1272 0x32ea052c7c91022 0x606199832d05d2)) (q (w 0x335413d82750b2a 0x34c0718813036a 0x2963e48235014a 0x61e1fa87bd16fd) (w 0x95441882bf136d 0x226a0e7c19b0f8a 0x272c66342098bae 0x824445883104b2))) (q (q (w 0x33542e6882509be 0x2f3c41187c9046a 0x73e3d883f5039e 0xcb40cc8bfb18ad) (w 0x1a448f81b504f6 0x43c06e80cf1026 0x23e2034c7c9046a 0x4aa104c5d705ae)) (q (w 0x1df43418503171e 0x286a14ac6db0dbe 0x15dc3a88759171e 0xa541a28c6b0a66) (w 0x1ac4350854b09be 0x1e446e42958df6 0x12ac14a407986ba 0x208c03c87630952))))))) (q (q (q (q (q (q (w 0x884417878b0a26 0x2fcc41282110446 0xbac0fa81b10376 0x335440782bf12ea) (w 0x204411a826101e6 0x222c034879b0f92 0x6ee1fa82091062 0xcb42f4893b1989)) (q (w 0x30ec07681990136 0x10340dd8cc9101e 0x222c03487c9046a 0xfd43d882091062) (w 0x1a604280a5039e 0x204c0da8cd504f5 0x8d42ae80d301c6 0x1a441985c90f92))) (q (q (w 0x1df457c861c814b 0x10443b18707093a 0xcdc13b81a50377 0x208c2e4823507ea) (w 0x73e41280f3179e 0xcbc0cc8c9d19b1 0x3cc0e781b717b6 0x22fc3e4823507ea)) (q (w 0x2fe40e74221846a 0x9540cc8a39065e 0xcec11a85ed0442 0x2c5a0e7c5c90f92) (w 0x250424e877d0eee 0x20c420887630e0e 0x1f241fa82bf12ea 0x208c2cb81ba8443)))) (q (q (q (w 0x2094110819d101e 0x9dc0d281b1036e 0x3cc04c80ed066e 0x172411a83f5081a) (w 0x1e6c0e788bf033b 0x1a441980a51202 0x9da034c235010a 0x8d417481b10302)) (q (w 0x702052c5b10b86 0x66411a85c3065a 0x1a628c80688303 0x3b20ddc9cb0659) (w 0x44e04c80090226 0x706178872719a9 0xc6a0e7c235196d 0x9ec13a8c570332))) (q (q (w 0x73c0698813036a 0x202417887270382 0x15120e0c2350f92 0x1efa052c0a50302) (w 0x7042d880a50f42 0x20ca052c0690296 0x17d40d885d71452 0x1f2411a82bf05ca)) (q (w 0xaf405081ce8303 0x6c40da81d31026 0x6640cd831b04ee 0x2f4c12a88fd0b2e) (w 0x10444a087770302 0x1f2411a8a9d1062 0x1d8c25288968303 0x204c06e819d1066))))) (q (q (q (q (w 0x103407980990226 0x44e1fa88090302 0xbbc172831b1275 0x7062ca8a7e833b) (w 0x6d415e809b1025 0x167449d827503a6 0x30ec0cc81890636 0x44c0ce81c1101e)) (q (w 0xfd43e488090302 0x89204dc519046a 0x29404d4113846a 0x1a6454808500d2) (w 0x31c2042c61f110d 0x1c644c787410f0a 0x29628988228137 0x60614782830fe1))) (q (q (w 0x2204506406980d2 0x1bdc1188c1a8313 0x28d40fb821b154a 0x310c2a589070efe) (w 0x20bc41284df18b6 0x175c1fa85170a1e 0x5e43cd8761061a 0x335a0cec7fb16f2)) (q (w 0x6743d8820902de 0x43440941c187ea 0x129459641098212 0x225a0e7c3f5021b) (w 0x3cc0e788210382 0x58c3cd41c180d2 0x67441081cf01fa 0x20820cec0690ff6)))) (q (q (q (w 0x1ddc23088cb16fe 0x8242fa80a919ae 0xfd40ce87b105ae 0x20220cec1c10bae) (w 0x5b43cd41c182ce 0x73c104c0fd03ef 0x67440481751042 0x5020cec0690ff6)) (q (w 0x21720a0c1d30a56 0x81c01841cf93ae 0xd6c30c80410416 0x236c41e840f093a) (w 0x17dc3b687731092 0x145c41786430a5e 0x1c9c15f82e90672 0x36403a81090336))) (q (q (w 0x3cc2f787c907ea 0x81e45c8b6e8063 0x1db452487930d5d 0x14bc57985f70dd2) (w 0x209426f8517105e 0xafc17481f50a1e 0x8861fa8b6b0f92 0x26e44dd86c51125)) (q (w 0x88e62b82550152 0x2bc05e8c7f1491 0x143c09684d9104a 0x2a2434087150e4a) (w 0x190c2978223031e 0x12741108517105e 0xc43cd8b2d16d6 0x3cc41085ef07ea)))))) (q (q (q (q (q (w 0x1fec5bc81c10676 0x4fc05382588063 0x202053c23901a6 0x2a240a087151936) (w 0x14bc111818f0332 0x1b428b882f0c86 0x1c9c24e80a71026 0x1e6c07e8221165a)) (q (w 0x1fec5bc83f502c6 0xc441085ef0f92 0x1a40b481c10676 0x1e6a018c19d1066) (w 0x73c208406d82de 0xfd466b879b014f 0x1a43fd816f039f 0x84c1a242218062))) (q (q (w 0x89628b882e8447 0xf9c141c16b0f15 0x145c417852f0dd2 0x1ec416b82211042) (w 0x1a43fd8031039e 0x89c64c8618839f 0xdb463c428f8c5a 0x1c9421884e909b2)) (q (w 0x161c424805f0e6e 0x26ec4ee870d1182 0x1e6c23384111372 0x20bc297816d19ae) (w 0x1034596849d051e 0x20843e483f50852 0x73c40482090656 0x67441980310442)))) (q (q (q (w 0x2082018c0690ff6 0x335c4d2419d82de 0x8860b481cf8f36 0x20840ce879b01fa) (w 0xd12147c7fb07ea 0x14c4372890f060e 0x13644e2872f0a66 0x5ac3c583e7043a)) (q (w 0x1f2415f897503ea 0x6643c84295905e 0x2a42a4825511fa 0x23043a984110af6) (w 0x87426c87250e52 0xa540b5878b07ce 0x20cc2f28517105e 0x1274252849f0946))) (q (q (w 0xa563e483f5165a 0x22d215ec4c30e59 0x192c3568c3d060e 0x1dc29985310ca2) (w 0x1e2c1f3821d167a 0xafc4ba81f502d6 0xfd40b187b10f92 0x204c1b6808083eb)) (q (w 0x8dc11c871303a6 0x96461e81990336 0xd7c054864b04aa 0x1c9446089fd0822) (w 0xf9c59e84d90a62 0x1d40fa816b0f16 0x3fc0808517105e 0x1f241fa829501e6))))) (q (q (q (q (w 0x12945be883c8103 0x50424e8afc83eb 0x1d1c0e78b2d05fa 0x8de3e483f50c42) (w 0xe5426c8ccd0e49 0x204c0218ccb1492 0x269405482590472 0xbf424f84a30e4e)) (q (w 0x8dc41781cf165a 0x1e6c07e81f51066 0x2de41fa828f0102 0x206418888b0ff6) (w 0xfd448b810d1065 0xa561fa8b2c851f 0x20d42f28a23116d 0xa5424e84a51066))) (q (q (w 0x202417984e3051e 0x20241048831112e 0x1a43fd80310102 0x20646088728063) (w 0x289a018c0310149 0x26f44fd42098a96 0xa5643c88ec851f 0x1952175c2e90281)) (q (w 0xbbe41b83951442 0xc2178c64b1879 0x1b943ac40318a32 0x3bc2a38ae685f3) (w 0x6fe0df8bf28637 0x99a027c04f1055 0x75c2bb43218d8e 0xdc40d5826c8817)))) (q (q (q (w 0x99c2c5860884db 0x1df4177446190ee 0x2d5409844679092 0xdc40d588b889c7) (w 0xdbc3b7452b98fe 0x156e25183dd0a8b 0x15762a781a90a05 0x103a2e6c5351889)) (q (w 0x161c4c8461b8e6a 0x14bc207861b1282 0x14ae26f852a8c5b 0x1b1c340871509c5) (w 0x1bce1958b648d87 0x2a045aa82ef06e5 0x1df4392813116de 0x230436786871092))) (q (q (w 0x3f41fa87110e0e 0xc601888a886e7 0x882285c50b1049 0xa643cd80fd07ea) (w 0xa6c41080690ff6 0x143c41242218062 0x192c295850a8dff 0x208c5bc8c3d072a)) (q (w 0x269405e80af16d6 0x3f41fa8b2d0946 0xa6c14c879b0ff6 0x142e11080690062) (w 0xd743638aa90c35 0xfd42858aa50a72 0x1fec14c879b01fa 0xc414d882300d2)))))))) (q (q (q (q (q (q (q (w 0x1de43728b0e8a17 0x14ec37485f70e06 0x128c5b5890f05aa 0x1c9e07e83f5165a) (w 0x25042c387770be1 0x14e41ae840f0c36 0xc1c18587268e6b 0x20245bc856b0a16)) (q (w 0x1cd403487fb0526 0xa6c3cd88230442 0x142e1fa80310532 0x142c4178c970d85) (w 0x1cd461e869b0c96 0x269459680af017a 0x1fec07e8b7907ea 0x1e6c110882300d2))) (q (q (w 0x142e01882990536 0x204c039807d0081 0x5040cc825d0472 0x10c29588250ace) (w 0xd7461e83950c96 0x20bc1b9840f06b6 0x2a405780bd046e 0x269424e84a3093e)) (q (w 0x20c42f282fd165a 0x73c419850b1116 0xfd4411822103ea 0x1f24149880916f2) (w 0x1fec14c879b01fa 0xc603480310536 0xc2034c215068d 0x281a018c8a90a26)))) (q (q (q (w 0x1c644c787410f0a 0xdbc2558555085a 0x12c425c872c80fb 0x73e26582bc8283) (w 0xd02110c19311bd 0x1b440c98721061e 0x1dfc388865f04a2 0x8de209894d0dba)) (q (w 0x5e415ec6bd0f35 0x1ddc65343418f62 0x14bc1a089991282 0x145c41783f50062) (w 0x2a521a0c8311046 0x14641a04373842a 0x24cc64787068683 0x144c1a0450b8826))) (q (q (w 0x14ae4938c368683 0x924547830b0f6d 0x197c42881e304ce 0xb4438e87150d9e) (w 0x197c61b41e38456 0x308a2aac71d0e2a 0x139c6534567861e 0x249c42889c10492)) (q (w 0x13a361c22b05a2 0x10c441e8269078a 0xd04583404f87ea 0x266c4c6883c8683) (w 0x8ac0274727894a 0x1dcc65c864c8eb3 0xfd44cb899b009a 0x1c9c4cd829505a2))))) (q (q (q (q (w 0x14641a04295894a 0x193606281868683 0x8ac4cc892d1711 0x9a429a8c8a8e4f) (w 0x1b1c3a78a49072a 0x8ac1b8852b17c6 0x329a3afc0310166 0x1b1c42889c10dfa)) (q (w 0x196c06380b30eb2 0x20f424f84a305a2 0x20f424f875e8dfb 0x31c1fa81e30862) (w 0x1d7e01882d10cb6 0x29244a085d911ad 0x1d7c0808be3181a 0x2cc1fa83e107ba))) (q (q (w 0xc4168865b018e 0x228c251875e8ecb 0x40429588c48ebf 0x196c059822b0ebe) (w 0x1d7e3b2803105a2 0xb743b2c1670f61 0x137c37f478d9062 0x1e464fd876d0eb6)) (q (w 0x1db43678849009d 0x1e4e059822b0ef2 0x2a243638715009d 0x8ac3c985f7048a) (w 0x13aa027c0b30a5e 0x1db439885f7048a 0x14bc059804f08ce 0x243a027c3f50e6a)))) (q (q (q (w 0x1cdc275819118de 0x26ec38684a30d8a 0x176c02784110ec6 0x1cd43c885870bb2) (w 0x8ac40883f50a5e 0x7f418b404f8062 0xc5e6208269048b 0xd04233c1f71011)) (q (w 0x18b41af804e8f23 0x1e4e052804f87ea 0x20c405f878d0cb5 0xd0440480310f22) (w 0xf9c26c43418a32 0x1e464ce89988f1b 0x6ca3cac19d0f35 0x6ce1468771039a))) (q (q (w 0x1fec28b8793105d 0x1dc641880f3021e 0x1e4e4cd88791751 0xa5616882951065) (w 0x92452484e517fd 0x1db461e865f099e 0x329c5f1864b0ef2 0x14bc31687250202)) (q (w 0xfd4361804f0e6a 0x31c059822b1022 0x13e01882d10cb6 0x196c06381e30df9) (w 0xf5c26741e385a2 0x30f428f8c6887af 0x1d2c1eb84a3093e 0x1b1c392874f0dea)))))) (q (q (q (q (q (w 0x15542958be30c96 0x13c3af81e30202 0x8ac32d80b3018e 0x145c41781b30ff6) (w 0x1e543b882950c0a 0x20441a083f50f36 0x20c440482d10f92 0x1af4018404f8062)) (q (w 0x13e404804f1062 0x5d402741e383ee 0xa560b8878a83ef 0x139639283418f1a) (w 0x7dc41084111182 0x78c05f8517105e 0x146401883f5009e 0x78e19b87fe809f))) (q (q (w 0x7de1b8836f1859 0x5bc302833b0cf5 0x15560b688088a57 0x5943c5452b8a56) (w 0x19ee25287628c5b 0x1cfc0e185dd05dd 0x197c66686f70e2e 0x23ec3c3877f0f02)) (q (w 0x137c11584a507ea 0x15ea361c67b01fe 0x2f8c12546f587ce 0x1be418382c104da) (w 0x333437b83950d56 0x13c2f783f5124e 0x9b626f80310456 0xc1c27f8c5d0aed)))) (q (q (q (w 0x99c58482690862 0x9b436387150e9e 0x8ac1fa84a3093e 0x58c3d844ff8062) (w 0x1fec37ec7270df3 0xfd4018810f0e6b 0x8ac48582668ebf 0xc2c640890e8ee3)) (q (w 0x230465f8771060e 0x28ea3b8c22b124e 0xc1c185861d18ba 0x1b1c3a78267060a) (w 0x13fc41285c50ee2 0xfd424e84a3093e 0x13c41985e51022 0x178a27fc0310456))) (q (q (w 0x1d6c358814f0566 0x1c1c1f083dd0d2a 0x26644638c290e22 0x58c3d880c5059e) (w 0x6dc114882509be 0x20441fa88bb117e 0x20bc3af80311066 0x20cc31188210c42)) (q (w 0x14ac02785ef106a 0x8ac13683208567 0x8741a3426d8062 0xfd415987348643) (w 0x14ac2f788350062 0xace3cd80a5009e 0x10ac27f833d04cd 0x303a27fc0310456))))) (q (q (q (q (w 0x1bf4152452b86ba 0xc4159829f0f36 0x147c2ba42a587ea 0x1ccc26f86c70e9e) (w 0xe54298835d0c36 0x882159c74b1492 0x2f8c32a822186be 0x171645983208a3f)) (q (w 0xf5c26f81a90bc1 0x21243928265197e 0x1c1c46086cf0cbe 0x17121ebc22b0e22) (w 0x64c5fa45c587ce 0x8ac5c088df059a 0x1b4410d893c8bc3 0xd7c32586a9059a))) (q (q (w 0xc43b180ff0bc2 0x129441045e187ea 0x17bc40488350c72 0x1bf605f89a48c37) (w 0x163c2c5850b046d 0x142e117852b046f 0xe54354853106e5 0x197c0e186550c96)) (q (w 0x2e0438882cd0582 0x3dc1b9c52b0826 0x142c32386fd0e9e 0x14ae01880bf07ea) (w 0x1a0438a8ca9025d 0x14ac399c64701f6 0x186c05f881107ea 0x18d44178031054a)))) (q (q (q (w 0x188c41984a90956 0x1992295c04f1042 0x14ac052461b8d32 0x19963288c6a8a57) (w 0x1c940e18a8105e1 0x1a6638888c10cbe 0xc9c5e881b71049 0x1c1c34c877d0452)) (q (w 0xcdc30e854910e6 0x3dc21587fb0b92 0xfd437e80f301fa 0xc424e80bf1022) (w 0x188441785e5054a 0x13c29584a51066 0xc405f83f50e66 0x1d8a295c0a5054a))) (q (q (w 0x1bf60188699817e 0x142c323874f06e5 0x309419e857a86e7 0x21dc3a9824b077e) (w 0x1c1c386865f1092 0xdcc2a889a30e22 0x2fc37e80f701f6 0x80a1dfc3f50062)) (q (w 0x31ac1e381af042a 0x1b4421689710d5a 0x194432f87170d3e 0xd7c3c387810c92) (w 0x162c11682370c0e 0xdcc1c78551077e 0x3f401880bf07ea 0x6be37e80fb01ee))))))) (q (q (q (q (q (q (w 0x1b440e186650c15 0x1c44383865f10ee 0x3ec07b80bf1346 0x154c47a42038bba) (w 0x1ab46358215077f 0x64429987d4878f 0xd7c32883c70da2 0x80c2c7822d046e)) (q (w 0x1bf407b80fb035e 0x6be01880bf07ea 0x20cc404882f014a 0x208431186390c6a) (w 0x14ac1528811009e 0x2fc4ce88728407 0x80c2958031046f 0x12243964203854a))) (q (q (w 0xdc44d542a588f6 0x10b637f83c78356 0x2884183830b17e9 0x1df41338cbf0eb2) (w 0x1c1c367865f1092 0x8ac408840f0e22 0x80c0278aa10ff6 0xc406380b307ea)) (q (w 0x30f4216864a8a17 0x2cc063850b06ba 0x2a843fd822b1022 0x80c02784a51066) (w 0x10b61fa8031093a 0x212421884ff0449 0x2e0438887070d9e 0x1fec11583f50826)))) (q (q (q (w 0x20cc027849d1542 0x13fe0188203094a 0x178c09d80970b25 0x9b41e383070c96) (w 0x13c2f783f509be 0x1a2c37f80310456 0xd7c61e86b10d56 0x1c9c21684ff06ba)) (q (w 0x127c251881107ea 0x12944198aa10ff6 0xc424e8203009e 0xc9c5848374812f) (w 0x20cc417855f104a 0x1c1c367877d0566 0xe541ae840f0e22 0x147c11588110e96))) (q (q (w 0x25c215810101fe 0x179455087fb08ce 0x1294251849f1066 0xc41fa849d0f2a) (w 0x25e1018811009e 0x1be209dcc1d1041 0x9b601888330c9a 0xace01880c50df1)) (q (w 0x1d8a1bac21d0af9 0x103e04b879b0566 0x3242216c30d0d85 0x145c0d944ff860e) (w 0x6ce10187c90ff6 0x29242f0830707ad 0x1c9420884cf1612 0x192c11580810d8e))))) (q (q (q (q (w 0x88432486ef0caa 0x89437f83f50062 0x20440d9810101fe 0x1554159826d01e6) (w 0x1e6c04b8795081e 0x150c4734081814a 0x6ce0b48820812f 0x6be28b81af105d)) (q (w 0x180c63582230d5d 0x1a1449386e30da2 0x88616780bf0d02 0x4b4099806318bd) (w 0x1e41ca86b10442 0x12ac16780bf07ea 0x5cc3c540798952 0x1ec440880790443))) (q (q (w 0x21c635833e80f3 0x1a5409986d102a2 0x194437286870cbe 0x2fc20880770e22) (w 0x1e40d74077859e 0x20440278c1d1066 0x2040d980311042 0x21e252823680f3)) (q (w 0x2043fd80790062 0x2a8424e8236835f 0x13c0d788330447 0x1e401880810406) (w 0x20ca03cc0a50ff6 0x6be24e84a51542 0x8ac5c489c717b1 0xfd40538078846f)))) (q (q (q (w 0x1e60188081017e 0xb82136c1751041 0x225a0efc2ab03be 0xf9c11242b380f2) (w 0x2664460872509a2 0x5c40b3878b0f62 0x1fea0d7c1af07ea 0x202415981af014e)) (q (w 0x80c04080bf00f2 0xc6027803107ea 0x162c42f404f8a32 0x8744e189ae8103) (w 0x191c36341af87ce 0x222433f812c8407 0x308a112c0fb06e2 0xace184830f0436))) (q (q (w 0x15d2170c2ed0bf9 0x80c62043098eae 0x1a6424e8617060a 0x2fc1fa85e50b7e) (w 0xcfe0b6878e8407 0xf1a1ebc16f0fb5 0x146419f43c78202 0x133e28687de881f)) (q (w 0x103e28c840f0fa1 0x21dc21780f3146d 0xca2285c8490efa 0x15fc5d342f585ea) (w 0x124c1cf84710c26 0x16b447380ef111e 0xf4c4c143298bca 0x1e8a249c5e50c2a)))))) (q (q (q (q (q (w 0x12943c8851f82ce 0x1e22295c51907ea 0x5c43918543935e 0x1f9407e883d1092) (w 0x154e25285150f9e 0x3b40de809904f5 0x290c0aa8a69039a 0x8d454e8ad706b2)) (q (w 0x1f34145863305e6 0x143429585530a22 0x103c0938519081a 0xd660ba87da81db) (w 0x2cda076c51901da 0xbcc5ca80fd0152 0x129429587cd0f9e 0x170c2d0840f0a32))) (q (q (w 0x14641ac40ed81da 0xbcc55940ed81da 0x9d21acc633052e 0x3f4101452b8416) (w 0x82c24d8b368407 0x1854249850d0a4e 0xa2c192849d05ce 0x179410187cf196a)) (q (w 0x17bc05f87eb0f72 0x18cc20785190b5a 0x2d9c19442e781da 0x14442a381ef0a1a) (w 0xbcc28a80ef11ce 0x1f343f5889f052e 0x16b42f7840d05ce 0x133407686330a32)))) (q (q (q (w 0xb9e0768519167e 0x1f6c2f285bf1431 0x3b417387eb0c66 0x25c52240ed8a32) (w 0x25e4c1833912ea 0x3b628c80ed0fa1 0x1faa173c5190fc1 0x1e3a101c7cf0406)) (q (w 0xc43f3432988ca 0xc6076882901da 0x3b63be887718e1 0x103e3878cd11089) (w 0x275224dc33103a5 0x14543f3455391e2 0xcc61988ca48abf 0x15ee2e182910ba5))) (q (q (w 0x2da22bec52713cd 0x88c101457f9086 0x1e943c742038fd6 0x80e0a582030447) (w 0xca42bd842d0f9d 0x1f7c10180870f1e 0x1f4c3f085ad0a1a 0x80e3f280310fba)) (q (w 0x1fac3e7849d1541 0x1e8c0c3872711e6 0x80e01883f50406 0xc42f782371965) (w 0x10b40b7878e885b 0x21dc60b8372885b 0x2af438380f7077a 0x122423d8411134a))))) (q (q (q (q (w 0x1f6c3e987e107ea 0x6943a845938062 0xadc3c4827f043a 0xc0426e817302ba) (w 0x14b40f883b117da 0x17f42fc87691872 0x1f7426f87b90676 0xfb425d415d8fca)) (q (w 0x5cc03b8788856f 0x5742ea8b93045e 0x1f3c11285c30b26 0x1f4c3f083f5046e) (w 0xc416784df08be 0x1e8c21687eb0a96 0x1f7c3f287dd02d2 0x1de2d687db0a1a))) (q (q (w 0x1774362823306e5 0x2e245c9807d0d72 0x1f3c115830d078e 0x1fac03b878f08c6) (w 0x5a43d182cf085a 0x1f6c28687df09be 0x1f8401883f50406 0x1de3ee87e50fa6)) (q (w 0x1dc05f80c50445 0x21c3ed40778abe 0x6bc59c407d8fd6 0x1e3c28687df0a96) (w 0x10a449587e500fa 0xc43ed864d0f46 0x5ac3c4407d8fd6 0x1f20aec5c5010f)))) (q (q (q (w 0x157c03b86310c3e 0x1f62618abc80ef 0x23ea03bc51100ed 0x1dc3e6420392da) (w 0x88e1d8876880ef 0xc02112c4930af9 0x88c2fc422f856a 0x8de1158b888447)) (q (w 0x26821b9c2151959 0x1dc3f343b18aa6 0x3be2d680ee885b 0x309a25dc44b1829) (w 0x16ec27c45538b82 0xd461a889ce89f3 0x6b2078c4c901e1 0x16bc40341ad869a))) (q (q (w 0x164e2e489f08afb 0x44a2ddc5cf1891 0x16b418d41138526 0x62e0c5898a8637) (w 0x17322e2c6050fe9 0xd3c0fb451d8a3a 0xd3e1fd8c2883ef 0x16a421283890841)) (q (w 0x39c2db848f04b2 0x14542a3438985fa 0xed427985fd03e2 0x17e422b859f083a) (w 0x16b4507859d090a 0x13e40d141f18c62 0x13ce16e89928347 0x22c227cc45f11b1)))))))))) (q (q (q (q (q (w 0xa1c30f8a33066e 0x1fac2a3c2350b86 0x1e3a2e6c50d00ee 0x17341fa87cf014e) (w 0xa741948bc6814f 0x1dc3f580a7024e 0x173624e8096814f 0x170c27c81870fb5)) (q (w 0x1b1423044f9850e 0x1f7c2a5885d0cfe 0x1f3c18680fd0a1a 0xc428a87e509f2) (w 0x1e3c0c383d688c3 0x1464053807708c2 0x16742d2827e814f 0x20a403c87e688c3))) (q (q (w 0x29e05380798062 0x1f9a052c0a50fcd 0x2b6c28244f98a26 0xec61d883428a27) (w 0x24e42f0c0b90f45 0x4343cf45e38152 0x3cc06183f50bc6 0x4360fa87ea8187)) (q (w 0x3f4103858f1355 0x1f3c07e810c840f 0x62a086c78f0062 0x170c14389390186) (w 0x1f6c08685ad0152 0x62a061c0a700ee 0x29c0548077021e 0x16b406185c30522)))) (q (q (q (w 0xc340ae87e480ef 0x14543f584a50f9e 0x1dc06187db0062 0xe8452240318fce) (w 0x16fc4b585610ac6 0x132c1d040778c3e 0x16fc2fd807705d6 0x24a430f84810e8e)) (q (w 0x30e286854680ef 0x187c2df85b7012d 0x263c64082ee812f 0x1b343ef88c10e82) (w 0x99c28686c70d96 0x2cb412e849f0452 0x1f7403b831b03de 0x1f3c3f087d307ea))) (q (q (w 0x124c18285b711ce 0xbf40778481157a 0x2cb203bc61f0b7e 0x3f43d180770b9a) (w 0x1f3c05e80b9015e 0x2a41fa80c30f1e 0x16fc21685b7014e 0x1de3dc80310c3e)) (q (w 0x1dc14e8465178d 0xc82018c031085a 0x1f9a03bc3e713f2 0x1e3a018c7db0062) (w 0x5a40b780c38bc2 0x138a018c031014e 0x1b7c36288490d06 0x146401840a78db6))))) (q (q (q (q (w 0x86c10a86ae8063 0xc60188078821b 0x2eea03cc30d0f9d 0xc43eb415d81e6) (w 0xbae430812c8453 0xbbe63583bf0d59 0xbae1fe80f705d5 0xbbe16082cd05dd)) (q (w 0x1b4412881930e41 0xbbe1b982ee8743 0x1da21dfc50d0fcd 0x122c55e442d8bce) (w 0xa2c59a448188fa 0xc96192849289c7 0x1ab213ec27d0259 0xec20f45478cde))) (q (q (w 0x17943b388708077 0xdcc1a345638b6a 0x2b0a1b9cc6b0686 0x173610a858f8396) (w 0x178623e848b0e59 0x1cb20e9c20503a5 0x8162d185e714da 0xe822f1c21b18d5)) (q (w 0xb4c35645f9995a 0x178c1a445fb8586 0xb6435645e38686 0x942764607858e) (w 0x178c0e38cac89db 0xcac24941c786e6 0x185606a881286e7 0xb3412881d70691)))) (w 0x1b3c3c3860a859b 0x143e28783be8c6b 0xb862da848f05c1 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,954862087519273109),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1035908187637710950),(24,16979255381),(26,4949472509237705193106983221379220),(29,8117540287062857785477),(30,7342691439533838475398),(39,92915846799445),(41,999917878961578119),(44,9076798002144061571207),(52,1441214007528112175),(54,16644841496),(59,508960088569397265),(60,819747499681521727),(62,1148540514352070824),(64,14093884491596093177907),(66,9408979025203170083004),(67,11275542544),(74,1531270604228059155),(75,77078356174456123116920994),(77,12655038453846748413990),(82,2031716),(83,11843201538727361036295),(97,756690509506453525),(100,56493954600969034386773374402056871957),(102,207993875794555023565875363844),(118,15237582624166085640230),(119,1148557009912176828),(120,9408979020803177095330),(129,1992356458997481521156),(130,51509329287318229683920247373133037572),(132,136349710737540),(133,824251101054427268),(134,15089945617330784911409),(137,74356059200793093166407842),(157,1148557009844887648),(160,1148554259522642124),(161,1148538865957093533),(174,11437661439067005837365),(192,101717107875892),(193,30225580658762184805892100),(194,1324087980348203014),(195,572010484829167636),(196,13614260143428863828028),(197,74357940746170613403664532),(198,15436906723),(202,1315079681447600132),(203,1315106069726666756),(206,16644251744),(207,828761848849604741),(208,8449437547608159789189),(209,1153060607123431581),(214,3689691126247949647876),(215,4169459609949992132625),(217,16644284512),(221,604172472168378250068537655444),(222,1035923583082487942),(223,4665409825786960047547857780129925),(224,16644284480),(225,11363649242107861958661),(227,122113314269304002955452469),(229,1806001728584532012),(231,140204377366732),(233,860289795288826018),(238,1657386792661942317),(239,307041168638461097597651427356),(241,1148554806459515033),(242,1603336999258267693),(246,5111771392894879038909064716451988),(248,1139547610023633080),(249,131957302001805),(250,38386973832974677137874966),(251,262474421489161483201370275844),(253,108210667235642776568184879),(257,11474446833129337110590),(258,9335183041157442216142),(259,31133049957879182753316889),(260,13208440781556264263750),(263,131957436235919),(272,16644841488),(273,633901773896676373164203933905),(274,633902378470275652120437309614),(276,139102449369175),(279,7084410015749225414812),(281,1396163717401862163),(283,11363577191111229612061),(287,837769598330101906),(290,38085074315869460290175015),(291,18135842874291025357209612),(298,846777897163456660),(303,9076653869361651949718),(310,16644579424),(314,855785096552431766),(318,194065480204308),(321,16644251664),(327,114861087508182335874703428),(330,16644579344),(332,12416393268),(335,12415664152),(337,9445854496201354256537),(338,1139547060267884750),(343,15237452002731642806327),(345,2576145826151573220057150113767430),(347,1153045214430691535),(348,9445881518899099820187),(349,1121515068901204103),(350,9150269676428479438901),(357,208915598368797),(358,11807303351597028188180),(368,77380587633854580723564701),(370,869298644079460514),(371,2039915),(372,851279847053607069),(373,423386195406520339),(374,1139514621251829917),(375,1000293939306801620495058313269),(376,2150175607069896720337864199553028),(378,9408979014204631015586),(380,3023169),(383,572024229395677246),(388,4169459615997507649616),(395,3456787025699210412184038061023333265229160470),(397,77078356174462170833584300),(398,106115691282594),(400,1441214007528112145),(402,77380661434359818600587447),(403,1612349146651205702),(404,136903761657880),(406,105015642783906),(407,1148522920622260386),(408,140200551743650),(415,12953387032),(416,1585403421229195361),(423,436899197473169428),(424,32039670540121858879045636),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,76473745681688467896443048),(432,1459212463857246212),(433,1468220762757849127),(441,9445881522749001294017),(442,13577312604388260847633),(449,1035945575865442438),(452,1139527816062607517),(458,15053020595190753755202),(460,923326993851793540),(462,932334193106534532),(464,51177428023221085793878941840464576518),(472,38386863053418398359134228),(475,77380661434360918514974908),(479,1892520),(481,1612345298024800335),(483,3800421137435417001991),(484,13209454080476299665487),(491,11275542624),(517,13577312605488510509093),(519,762659319474357768217977626628),(527,990910679573102740),(531,9261364524272049627284),(534,633901773675297423283573186764),(538,569517405619501529370367164550),(540,999917878962077846),(542,9076770979996205965462),(543,140202229817479),(545,9076811516241478590614),(548,140202162692249),(560,1130507972356915350),(561,1139547610023387289),(563,16643522584),(565,1531276106215890964),(567,155039394127890),(569,74357940935342691024781490),(576,1139532216055480488),(584,1139547059999326365),(585,9445881522749001294014),(586,1135030266232471708),(589,1148522920018280610),(598,311992929939422362203222278210),(605,127008694296791),(615,16711483494),(624,123709488226454),(625,9335174032858675683511),(626,1873633797380907105),(630,13134536697922050924549),(633,1878069769794920477),(634,633901773859715317825550090421),(636,2031845),(639,14905446628856175190060),(645,8377090783555639134358773678399570),(647,231),(649,1400676115538296870),(654,309519165997544756919495245870),(655,12953387036),(656,227056332455986),(657,14093884491595489198127),(658,1135039063399366828),(659,1080995317645164718),(660,38386973832963681350451225),(661,8818399452329718177942),(670,2271899778577775274351287710793772),(671,9445881522748665798861),(673,12987264511801343877214),(674,31133418946813199999688726),(675,1211526577771626540),(681,1139547610023649464),(682,16644251712),(685,4169428084752130891798),(686,13208377720165357772847),(687,1974440),(689,9445881522747256512685),(691,2576128482599459764189059174686726),(692,1121500773102297238),(701,9445854496201421283481),(702,9445854479156642119833),(703,34156213174254881670037540),(704,4686035996356855111709),(711,38085074311363111413989420),(713,77078245444448234050519202),(729,1787984030600568836),(732,1031448024491663570),(733,67103352950426848959185046),(738,631405037375569779219562496023),(742,2555863416547921549635402221363244),(752,1139547059999383758),(753,122113314269304002955452476),(756,626473526762809314453939830934),(758,77078282130749907755303060),(764,67132261031769992436841700808414363654),(765,14905446628856040898589),(767,1153060608667254972),(769,11363577188362718978073),(771,14905446626656480772125),(778,9150544413602230616196),(780,1153061708313116862),(781,2400521),(790,16644284432),(794,1400689311288639550),(802,1751936540138848260),(804,1769950938648330244),(805,1787965337157812228),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(810,1842008532686258180),(811,7748447747163028619411),(812,1878069768117198868),(813,562996686692458516),(814,1391681010038964244),(815,3547445),(816,23019135070),(817,2435051291319650533380),(819,3318025),(820,1841981044291584004),(823,3318029),(824,81304430810679363213336642),(825,1769972931565568044),(827,1612345298024325127),(828,2629943),(829,4685909891720541290516),(830,1153060608666992819),(833,3449113),(834,3514649),(835,3547417),(839,3416349),(841,3514653),(842,3547421),(845,3252517),(846,3350821),(848,3252519),(850,14352044320389790793794),(851,14499618272979467206722),(852,1783483730447679532),(853,14794766178158820032578),(854,1819512527466643500),(855,1842030525603495980),(856,14942340130748496445506),(861,2213848007114865426452),(862,562996687028002841),(866,3383607),(868,3449143),(871,3547447),(872,11363649248705133256724),(873,3350845),(875,3350847),(876,92368775725188),(882,3547457),(883,3252549),(884,563009333559427132),(885,3252551),(888,3318087),(889,1148555360644874433),(890,13577312605487772336145),(891,1878068121400131634),(892,16644251676),(893,14610298737421724516418),(896,9335065928322052685958),(897,277330608654923736974124138512),(900,2793793),(901,9002857885867559002276),(905,436900846740586566),(907,3449175),(909,3449189),(911,1148553160883421371),(912,51177427936563469212387987540404125700),(917,436893148682616880),(918,136354073264332),(923,3481957),(925,309521886228302928163606331430),(927,3449191),(928,3481959),(931,1148557009375109293),(932,1445724203889631252),(936,34156213174254881468710950),(937,3481969),(938,1540347076876484630),(939,202866405654608),(942,4612068860133399461917),(944,38388006882169101775986713),(946,16644579356),(948,633901773896676373164203933900),(949,633901773527669425848832401556),(951,3579091736498750930966),(957,1724940787072729168),(958,3383655),(966,193521630584849),(969,38388006895679900658139191),(978,11275542556),(979,9297978754048064987190),(981,954848886466486293),(983,9298194926832661831741),(989,609140250592629665003625193620),(992,959359089875525766),(995,828762948495523990),(997,631425893449098665299034153170),(1009,855785096552431751),(1014,689132662241525788),(1022,633902378211998707192077582498),(1024,2398346974700297912356),(1031,9002857885867424759941),(1033,136349240836228),(1034,26296534932603932728795161),(1050,141295700901952),(1051,12618036870511105556559),(1052,626473226892776360596723966005),(1053,1720444885033271358),(1054,1540282755446382614),(1056,3416421),(1058,11363577188362450542617),(1059,9408812373322977894598),(1060,3383639),(1061,2287643984011888607240),(1062,2287643992258225815572),(1063,3136225745947647483926),(1064,3416445),(1065,604183654732200676539210301572),(1066,194072191909996),(1067,563017030879158366),(1069,1747442840008957956),(1070,1261055728110739476),(1073,1396183508611162134),(1074,13023973324872827199510),(1075,28317776302989068642130713966038496449290116964356),(1076,14093884496543895789647),(1077,77380587570808037050065044),(1078,1396149973036736534),(1079,1148557009912430812),(1080,9445881522748330311893),(1081,186922815889428),(1082,1148536666665402521),(1083,3383679),(1084,3137917),(1085,1148524020133961878),(1086,9002984002601855647877),(1087,959382181498790021),(1089,4612235519711716933712),(1090,11363487112521276694553),(1092,15237506057473788264470),(1093,16443154556),(1094,14563876948),(1096,8117540287063797440665),(1098,16644841536),(1099,16643784768),(1100,2531613),(1102,12987016795678822875185),(1104,1400667318371532822),(1106,572024230268117086),(1107,38387896287281850679541840),(1109,1474612),(1110,1736788),(1111,3449141),(1112,609136019573626447386241253544),(1117,1148519072331514006),(1118,1490998),(1119,1148519072331612310),(1120,3416405),(1121,2892117),(1124,1589840494832894014),(1125,3514721),(1126,436900845264011312),(1127,2398355985748044693540),(1128,7932955736791659724950),(1129,127008023158934),(1130,1720444885033402462),(1133,3449173),(1134,25692699239116720285319180),(1136,115465033918161135642271766),(1137,9003024536647971258573),(1138,1720444885033402430),(1140,999917878961684615),(1141,15237582613718174720022),(1143,1835104),(1145,436900846606368788),(1146,4685968442362645954608),(1147,4686022494354267422768),(1149,14093884491596093440062),(1150,1112492474403037332),(1151,990910679573176468),(1152,140200014946457),(1153,945882303675396962261567692846),(1154,756688860037677108),(1155,38388006967746293205024816),(1156,1116976830227316788),(1158,16980549716),(1159,262470492037476332793191841836),(1160,7932928714643804070023),(1161,9445854496201421283509),(1162,9002970478057333629075),(1164,968383332164452484),(1165,1261021641035620359),(1166,9408695262688423854230),(1168,75566940623003356736667826),(1169,9335025395928627650708),(1170,9002857885867559002260),(1171,3416373),(1173,1144031964371361887),(1174,2793781),(1175,14563876950),(1176,13245334269153927553118),(1178,1108004270019068039),(1179,117110270566547),(1183,4686036006804967432272),(1184,3514709),(1185,1117010918041362486),(1186,9076770979995400429718),(1187,69825498669118),(1188,950360688727212182),(1189,1139534415481462938),(1191,9408961008054002262200),(1192,115465033918152339079282710),(1193,7932928714643804045462),(1194,3121461),(1195,4612235486722340921369),(1196,3121509),(1197,169882936098876),(1198,1711436585461653564),(1199,972894631258988692),(1200,1445688469291941908),(1201,4685765761687045423142),(1202,176480005750844),(1203,572025876515373116),(1204,1387154318989631508),(1205,9445881522749001547998),(1206,3137847),(1207,38387896201690914952200230),(1209,562996686222671901),(1210,1139514621721690274),(1211,4612122919273994035229),(1212,563017030140936252),(1213,563017030140821564),(1214,1387141674270367780),(1215,1878069771338817572),(1216,940942028867029695485570416676),(1218,572010484829143110),(1219,1441221704109449264),(1220,1396149973036736550),(1223,3514711),(1226,27649646686),(1227,572010484829167686),(1228,1531270608053510173),(1229,208915733127228),(1231,563017027993190429),(1232,2398355985748044693524),(1233,1531271707766464537),(1234,382851049981132820),(1235,4612235516959917588540),(1236,4612235516959917514800),(1237,26297162157928486757777430),(1238,136903761657940),(1239,1585329197751713809),(1240,209462670016580),(1241,14021056788617746677780),(1242,7084360464604760547353),(1244,4612235516961259929620),(1245,1855551773201834004),(1247,208915598565436),(1250,508966138030981168),(1251,2531609),(1252,1080995317645164735),(1253,9002839869819446468756),(1254,11363577184513824161817),(1256,154485746286640),(1257,382843353399738388),(1261,1148554806459539606),(1263,2398346971949840908296),(1264,2398346971949840908308),(1265,153941627314198),(1266,391859898503315476),(1268,1878034033519509524),(1269,572025876515356727),(1270,1148555359906676919),(1271,1261037034399662085),(1273,75566940623001156706558099),(1274,38388006967749042118574128),(1275,1927609364018274324),(1277,1711436586065731685),(1279,2398355982998929981462),(1280,990910679572709445),(1281,1441220604597764125),(1282,1080994217999302821),(1284,1531271707766267929),(1285,14093884496544566927454),(1286,14020088513050473963580),(1288,74357239914028594649227462),(1289,9076811514592278274246),(1290,9076770979995400183955),(1291,1117010917370028164),(1294,114854742080441801516089381),(1295,42540407589477549259031706479166587036),(1297,633901773785977887723682726069),(1298,38388006967746293205008422),(1299,1612356293946564678),(1300,9408708773487305965734),(1301,8302021240249378193558),(1302,9408852906269715513494),(1303,9298023808193663434908),(1304,9076874545743393079471),(1306,1612349146651205670),(1307,7748766889280406320438368174661726),(1310,77078356174451172697350306),(1311,1121500773102297223),(1312,38387564200851427920691238),(1315,14647012062339038109700),(1316,123314603042287727034376258),(1317,13577312605488041033805),(1318,9261373529272213880982),(1319,968371786755506323),(1320,118209647976595),(1321,25994340335139282386731012),(1322,25703489630),(1323,1396149973036507155),(1324,193522570109019),(1325,633902378470248625024578281678),(1326,307041168527758110209454997532),(1327,140204712845505),(1328,1139531666433941652),(1329,990910129817165981),(1330,73752592536779443454517405),(1331,9335025395928627847325),(1333,1148536666665402575),(1334,1139529467276443853),(1335,9408979024651468054709),(1336,8117540287063797440645),(1337,136354408882380),(1338,1139547059596730551),(1339,14942159953224739758086),(1340,13208440776058035019846),(1341,14094708658021262041135),(1342,9408979023552426025150),(1344,193521630584909),(1345,122060287959175),(1346,208924121587772),(1347,14020097521898996146236),(1348,1878069771674361892),(1349,25502392427),(1350,1585329198557044785),(1351,208915598417979),(1352,9408965508355497582782),(1353,9150557956290641444996),(1355,841831266974903526344485814276),(1356,1148557009173881015),(1357,3099395315889445421062),(1359,1108007568553975958),(1361,14020966716623857090605),(1363,1153061709319692471),(1365,1603340847884836932),(1366,9408979023553500029150),(1367,14094897809210108289103),(1368,114861087508179586625601596),(1370,9076766462650871070886),(1371,972895727079120967),(1372,1720444884026376251),(1373,5111771402567281864138860839272596),(1374,119860593524904),(1375,77078356138423477673042082),(1376,8043748802220791185540),(1378,972895731106373767),(1379,2398355985746165415956),(1380,238045945315336),(1381,1153061708313116865),(1382,1715930838434857028),(1383,4612235513113841639501),(1384,886432171481282684980134993958),(1385,23623114831),(1386,1153060606586691772),(1388,572025878663118908),(1390,122408425186410819356295234),(1391,119688342092277903713206338),(1392,38386973864499874327928857),(1393,1121517267924459668),(1394,1148536114828992693),(1395,1148557009912430780),(1396,193520556679185),(1397,633902378359595188227398795426),(1398,30528992813381748808515604),(1399,2398355985748178911254),(1400,118211795656837),(1401,68727060570157),(1402,1108004270019068111),(1403,7969930297429825085575),(1406,1153061708514443439),(1407,631425893781140035533712720034),(1408,64382089111547529435299997),(1409,1531270608053313561),(1410,1787957642321502212),(1412,11437445232199360462895),(1413,11437445226701466550279),(1414,1720444884026400827),(1415,1441187618913361937),(1417,1148538315999994054),(1418,1531279404347629573),(1420,14020088513050138124341),(1421,1153058408234393753),(1423,38388006967746293205024828),(1424,9408961008054606430392),(1425,1035950524204638342),(1426,9187451443338951557268),(1427,92369245626500),(1428,633901773121827542679561085076),(1429,5192923331761572848966106428833989),(1430,436900846740586518),(1431,1540298698834763798),(1432,37783101282035263066349621),(1433,74357129233564152391721113),(1437,7785255666367503343748),(1438,508966138030858257),(1440,24763965520),(1441,108313439436965),(1442,4612172463818771234852),(1443,553996086789464086),(1444,4612122919274128310294),(1445,7859159753297432559764),(1446,100616589467780),(1447,9076770979996407218326),(1448,815243902068105350),(1449,959366237707739270),(1450,103374594950219900188172295),(1451,1148557007496159389),(1452,6896232216620433909786073026838532),(1453,8265136760400524206236),(1454,125908847091925),(1455,1148557009912316094),(1457,562996686692442132),(1460,1603340847884836900),(1461,53332421566486),(1462,1711543788650373165),(1464,1387141674270367764),(1465,9003002018649834406021),(1466,9187469459386929922181),(1467,382843353668198422),(1468,67),(1469,1531270607113789465),(1470,103670074941846170930438166),(1474,990910679572783237),(1475,1031443076219551892),(1476,11363577191111095369757),(1477,1153061708514320574),(1478,9335178530960543547549),(1479,1324087980348203017),(1480,1121518367436087446),(1483,1445702214193750041),(1484,9002984002601856114836),(1485,37781330218940160975192086),(1486,1612420065151172678),(1487,1080994217999245484),(1488,8191327264457945718919),(1489,1121518367436087431),(1490,633902378359595187678180262094),(1492,115457101809195093984813111),(1493,139102651064525),(1494,118761685901447),(1495,9002857884217955917972),(1496,1130525566757953671),(1497,15101255815),(1498,1031445275444158612),(1499,9003002018649833898131),(1500,11437553318590417354774),(1501,11437553318590417379350),(1502,93696436884977388666396697),(1503,1153058410180829368),(1504,4685968444013859700798),(1505,1108005919353659542),(1506,9076798003793396162710),(1507,1148557009912266936),(1508,9335065929974743187652),(1509,120960574496901),(1510,7859141737249454194841),(1512,1148518522240155798),(1514,1441220604597878837),(1515,7969952820925654245509),(1517,8523251547150365376678),(1518,2576128490155799620174094440783916),(1519,572025879401341022),(1520,572025879535558750),(1522,959366236768223379),(1523,1148557008301613246),(1524,123709689569415),(1525,15237433991081979469849),(1526,633901773896676362166604251298),(1527,12617996332616565071891),(1530,262463237744553761983627837444),(1531,4612235510914549817373),(1536,9002961468658854166676),(1537,125908511531156),(1538,4686022490505305563183),(1539,14093884498193632993367),(1540,13134590742771008118852),(1541,39881687938962269401209586782362058898),(1544,1148557009912447198),(1545,1657386790648406055),(1547,1720444884026613847),(1548,12617996332616565317651),(1550,140204712927415),(1551,25692072022796618007199769),(1552,210560839303228),(1553,32038674285319895036256262),(1557,3468379745757912309780),(1558,262470492037476332790507159556),(1559,130881457479341079802462230),(1560,999917878961954963),(1561,8154433770812364849288),(1562,73752444949314405293146245),(1564,864795044384989340),(1566,119687567288493311217205314),(1567,8117540287063663362181),(1568,11437373172956055117849),(1569,14093884498193834369086),(1571,314473646016451012195346997273),(1573,1315079681447600149),(1574,15089914069593136472110),(1575,1900524953319499691610939065681275752275786290126536212498),(1576,9076901570639759335590),(1578,208915598770267),(1580,38387453493357689371549721),(1581,108505778346419773397311553),(1583,15089828501747556081668),(1584,1711436585125765173),(1585,5192928284428645734132113135296674),(1586,14093884498193834369118),(1587,1013431976379195575),(1589,14905541226988472623148),(1590,945894393560868001294238400574),(1592,115465624213973144219402278),(1593,119989097627488584571437060),(1594,1612345298024652847),(1595,65289853400911829846261893),(1597,2619734905938841247748),(1598,9408979023552627589310),(1599,8296352310013454361379438493581316),(1601,1711436585125814331),(1602,14093884496544365289527),(1603,855785096552456327),(1604,1148522920622260288),(1606,1148557008100139191),(1609,13134644792563807584292),(1617,9445881505702410117273),(1619,1711436585125814325),(1621,14020912673427993042980),(1622,14905446628856040955950),(1623,756690507694350397),(1624,1603338098971279396),(1630,1932095923027591238),(1631,11363649248705133297709),(1632,11806425149670295044143),(1633,13577312601638340788271),(1637,15089819494548301324294),(1642,136351724003460),(1643,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720664,get4 s2720664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed231cc4550ed5 0x18e6242863908aa 0x2542212c7550849 0xc345dd8b7d12da) (w 0x15244f64647894a 0x191433a80ca8c9b 0xff460c40cb96f2 0x40c1fe842e8ccb)) (q (w 0x8743c441038196 0xc962e48324885f 0x10720e1c0c10385 0x19d62da847d0802) (w 0x2dc234cc4770e59 0x1aea34fc12d138e 0x1b0e11580fd016e 0xce62f2833917d9))) (q (q (w 0x26ac134858d0a25 0xd62103c2070b22 0xbcc14b85d309ea 0x13d62d1841c86b3) (w 0x29b2289c4cb15f9 0x3f410346cb88b6 0x11541f684dc840f 0x1bfe04c80ea8dfb)) (q (w 0x1c3e22a83ef09b9 0x2f222bdc45d0af5 0x121459447278b46 0x144c24d473388ae) (w 0x132c03e449b9716 0x144e33280ca80fb 0x142e50585890a15 0x13d62da84f50bf9)))) (q (q (q (w 0xa1607082850f75 0xd241a1821b09fd 0x15341b783268bfb 0x1d2e2a58c168e6b) (w 0x17f42fd830b00d1 0x31ca3aac6b100d3 0x11c32540ff81fe 0x1d6e2fd85fc8eb3)) (q (w 0x19523afca810ea9 0x142a3b1c0bb015a 0x64c276450b90ee 0x9427844ed93de) (w 0x3c1ab44f18046 0x1dc60ba87d08ecf 0x2f9a3c8ca770bf5 0x50a19cc6230672))) (q (q (w 0x3fc58541438802 0xc1c27f86a90ca2 0x3ec1b884328f2b 0x1e761fe8bee8f2f) (w 0x1d6e0968a770eb5 0x22223cfc1f71111 0x9723d0c0fb06e2 0x32a3d4c601140a)) (q (w 0xb3c46740918122 0x87c32786b28197 0x311c5be8b2e8f5b 0x1faa3d9c4a501fa) (w 0xed43d4407980f2 0x107c2d185a9171a 0xbf42e887a994ce 0x16d424780e70712))))) (q (q (q (q (w 0x177c188860a8ba3 0x1ed61e885268c17 0x31da3dbc28b129d 0xb9c41447bb80e2) (w 0xc1424e860c85cf 0x10e23dec2750b76 0x166421b47bf8246 0x1f362d889128f8b)) (q (w 0x1f56182812304f1 0x4b23f7c9690821 0xb744bc47f1817e 0xeb61d6807a8fe7) (w 0x88a3fac62314b5 0x11ec2f383f10b72 0x55c1c284388fff 0xe1623d84dd1296))) (q (q (w 0x205c48684010ffd 0xc41c2881c8fff 0xe1623d84dd0ffe 0x88a17cc2f90af1) (w 0x11ec2d683f10a22 0x11ec26e83850bce 0xe162a3807a8447 0x10da1f8c59518a1)) (q (w 0xc43ec454786ee 0x12cc22585468af3 0x15e62bc87d68a8f 0xa8a3ffc5c71559) (w 0x12bc11142a38b5a 0x1f162ca87c4900f 0x1832405c59d1499 0x105a406c4a70aa2)))) (q (q (q (w 0x1a1c05e8133004a 0x20ae39288c10e5e 0xa7a0a1c47f0285 0x4741a9483f8d86) (w 0x840964125824a 0xdc410340218262 0x8432a42078356 0x1b7c362868314ae)) (q (w 0x23426b48438db6 0x2fac33f87230262 0x1d64098485981fa 0x1a1c52b826b0042) (w 0xe54574872f0d9e 0x1aa435788590946 0xd1c16a82c50426 0x84e07e8b6b0686))) (q (q (w 0x4c457480471859 0x295c13584a30042 0x1b145f586831196 0x84c36d86df0dc6) (w 0x1aa2109c0fd16d6 0x31f23accb6d151e 0x2a5a42cc5c7096a 0x2c540968133008a)) (q (w 0x18042f2864090bf 0xc8c46846018bfe 0x166c2d48b9890c3 0x40e28981028b37) (w 0xd420a2c1450605 0x105c2088045004a 0x1412289c12d0266 0x16a421b48818092)))))) (q (q (q (q (q (w 0xf8452548878b42 0xb5c3f682589113 0x1f223f6c241057e 0x3400986d90a32) (w 0x187c112400d802e 0x12d43ff40138b7e 0x139e27385f6844b 0x8ac05980c70209)) (q (w 0x1f2628c86d8820b 0x1472188c3111571 0xd8c28047ff8626 0x6242bb43638a06) (w 0x626297854b0bae 0x2e6a447c21d0691 0x1f2440948938456 0x2bc05e86508f93))) (q (q (w 0x227e2238b249137 0x1bec451c6eb06c5 0x22ce2de841c9153 0x1bca45ac58913f5) (w 0x116420e48b78992 0x231625980589173 0x10c2463c4af00b1 0x188c11148cf8b12)) (q (w 0x31ac29186ac91a3 0x21ec02b8a288a47 0x2d2a02bc2350502 0x31d40fd40e181c2) (w 0x186c03241fb89be 0xa060028003032a 0x2fa400c800f0f91 0x2d8c127461b87de)))) (q (q (q (w 0x2144655424f8cba 0x1ccc3b5465d924e 0xed4595473388ae 0x108420f886b0b46) (w 0x1fc04743b58b6a 0xee01f803a80ff 0x1dd4124858b1419 0x2da439c87370cbe)) (q (w 0xffc44f403f8a5e 0xf441e984388e73 0x123423f800e87a7 0x172c1bf8a108ed7) (w 0xb7c29b85f686ff 0x3ec48d821e85bf 0x1ab433986510d6a 0x14de1a4834303f2))) (q (q (w 0x10822e5c4af1789 0x35c210467388fe 0x94235ac5bd0806 0x2b620ecc1d903ae) (w 0x2d1c452486b894a 0x2b041bb800e90f7 0x235e4b28a02913f 0x269c46cc58b15dd)) (q (w 0x239e62d8a7891bf 0x282a476c15b07a5 0x1bac3538adf0bba 0x251413f48f18dde) (w 0x140c28081a506da 0x2a041e488a88a07 0x228e45186a88793 0x2aaa454c00901d5))))) (q (q (q (q (w 0x30bc3b648f98a5e 0xf74256490b8ef2 0x23c647883629227 0x16aa48bc77d10ee) (w 0x26404e843b08ea 0x9f613e84d8813b 0x17d223ac5cf1665 0xffc21b491b919e)) (q (w 0x31b248fc5c1088e 0x24a62a5877d10ee 0x124a499c6771615 0xbd631285c705ea) (w 0x9c62d482710881 0xe3249cc89f0871 0x218c642493b80d6 0x1fd625a87f490c7))) (q (q (w 0xf22038c0711675 0xdac1c643c994b2 0x2516188890e927b 0x173c11e811d04f5) (w 0x2e4404c83549297 0x22a21aac91f1746 0xf423b48a98022 0x165c23b403d883a)) (q (w 0x25462f58ba4929b 0x14fa45cc5af1171 0x8344b5453f8c42 0x25962f2861717da) (w 0x111c5ba835515c5 0x175c3f9496d87fe 0x25a64b489988fe7 0x2304397865f018a)))) (q (q (q (w 0x214455849718e4a 0x49446949839082 0x7a40e9412586d6 0x941b041d3856a) (w 0xad6204847283d3 0x34e06980e30f91 0x38e4b980c516c5 0x102640b80311039)) (q (w 0x166c20e848d1151 0x16f414244738b52 0x1eee22d87ba850b 0x17dc0fc83a7121d) (w 0x2db454783490686 0x1d6410a8cc2874f 0x161c5ce861c8eb3 0x228413549738baa))) (q (q (w 0xc92450c3f501fa 0x16bc2bd43258c4a 0x138e2e184e28af7 0xeb2151c6330545) (w 0x16f448a41e783ce 0x245625b8c66875b 0x1c3a468c4b111a1 0x1154471470f8906)) (q (w 0x2186091886091c7 0x1cca202c405118d 0x173c55a47338c62 0xd662d68358918f) (w 0x38a19cc5990671 0xb5c46b40e385ba 0x262e05c89e491af 0x412281c5cf0a05))))))) (q (q (q (q (q (q (w 0x2a2c1d3410596f2 0x263619787fc874f 0x26324c8c2d5161d 0x734517498d8b92) (w 0x26762ec85f49327 0x12d431187c512c9 0x12942a588a49357 0x4c407c8cca936f)) (q (w 0x3f459649bd8266 0x270e2eb89fa9383 0xaae15682ab04cd 0xab61868c211909) (w 0x1f7a4e3c0d5176d 0x1fa24e7c8250a32 0x20b402749d58a32 0x206640c804f8fd2))) (q (q (w 0x1d04367878310c5 0x261a416c30d0e8a 0xa1c0c54863843a 0x1e56584879493af) (w 0x27662f584c30c2d 0x27763258c3d09a5 0x195c0a3813f1575 0x30020a3c5bd0806)) (q (w 0x8d44a946578b32 0x190422a87a892a7 0x123c17e85b70ba2 0x2d122e8c0e70346) (w 0x96412d82bf031e 0x292426c47a98a5e 0x280a4f2c4d3093e 0x1a9442d49e7843a)))) (q (q (q (w 0x212c63d88a08d4b 0x8c4577484b81fa 0x210c4f24231858a 0x27fc37181a71196) (w 0x69e07e8215068e 0x22c2053c0fd014d 0x226c356485b9462 0x1cae16b872a9143)) (q (w 0x2a7a230c4610c39 0x27c62e481230992 0xe9e16b83a709b1 0x14142a481a508c1) (w 0x7da230c5c90a02 0x193a4fcc4330042 0xe7c4a849fd8616 0xb9617288aa873f))) (q (q (w 0x1f62179c2f31155 0x231400a49518a32 0xb43524405880a 0x208c28c87dc805b) (w 0x243c10a853c918b 0x27464e8812c8a7b 0x22aa104c2091415 0x16244bd49ff8bda)) (q (w 0x1c9446082dd1332 0x14643f24a0589b2 0x206440f4a078a2a 0x207e25f839e9033) (w 0x196a43ec0e510f9 0x14841224a0d817e 0x310416d867b04d2 0xfd41158b7101fa))))) (q (q (q (q (w 0x1c1c388865f0d9e 0x313a122c0bf10e6 0x1de41fc86c50cbe 0x8ac2f889b91376) (w 0x291c56f4269817e 0x1f3c12287d687f3 0x2fd2122c7db0fb2 0xb6c1648201009a)) (q (w 0x2cb405980c705fe 0x26142eb886b17c2 0x1361fa84a5030e 0x293a059cbb30f91) (w 0x35409f8a9f0b42 0x2bd43b540c78236 0x1f2443e8b850b2a 0x11141ff8a83018e))) (q (q (w 0x40e0158102818f 0x4fe2e384bf1789 0x20ba0c3c2dd12b5 0x120c47f4201940e) (w 0x148608d84e085ff 0x146a33dcad310bd 0xfbc2418c3f06f6 0x115417f476b8896)) (q (w 0x23fe07188aa85ff 0xd22019c0330739 0x113440342f985f2 0x162c4f4444d8c62) (w 0x10ca403c9a90dba 0x2b740e344338cc2 0x2e144e387c88cc3 0x176424f885692b7)))) (q (q (q (w 0x16245fb80cc930b 0x2cb4010812d107a 0x21243ce872f0d0e 0x962066c4d30e46) (w 0x17344d4483d85d2 0x1b442c5822d134e 0x173629782d10496 0x27941a48c610219)) (q (w 0x197c46586dd0ef2 0x43616886c1124e 0x2a9a368c65513c9 0xc8c3f149a98c3e) (w 0x2a441e80c28fc7 0x21044288980907b 0x48c2b449818a5e 0xe9a4b3c967060a))) (q (q (w 0x35c12e49e9933a 0xac44874a0f8472 0xa7432b84209423 0xa3a14ec5af08ba) (w 0xa3e297884110a2 0x16bc1ff84470839 0x1abc4f285369433 0x924542834903ae)) (q (w 0x214434288cb0db6 0x1b1c36686c5124e 0x14de16880bb015a 0x69a366c2d116e1) (w 0x2de44f286af0616 0x21443718aa2834f 0x286e16a86810d0a 0x198a118c3070461)))))) (q (q (q (q (q (w 0x845bc82130466 0x1b3c343813116aa 0x69c39188490e5e 0x14f2510c0fd0462) (w 0x17dc547852f0a6a 0x12c082453d8436 0x7d40648872820b 0x1e4c3bf82d11182)) (q (w 0x3261fa8b791752 0x8ac133810504c9 0x5400c87c8820b 0x99e2448265801e) (w 0x2602339c4010ce5 0x2144297898309ce 0x214450e8a8889cf 0x187c4b249818a5e))) (q (q (w 0x19443058522943b 0x2c436d804b10ee 0x258c57781930322 0xb3c06583b10686) (w 0x1e457087a28097 0x32e3ed87d10fae 0x26e21d8c8651139 0x2fa43b345238172)) (q (w 0x1fa2305c3ef07da 0x17f43f24767995e 0xec60048658fc2 0x1f4201dca7101d2) (w 0x26c44fd47678ece 0x1d7c3f2489d86ba 0x1b8c3f087d116f2 0x258e343872f0d0a)))) (q (q (q (w 0x1f624d8c5d7133d 0x1ffc3044a29889e 0x2de43bb87850be2 0x15c44a247ff8bae) (w 0x261c406821b042a 0xc3452c8a8109b2 0x1dfc39286dd16f2 0x232646484d2928b)) (q (w 0x261e23e848b04c9 0x17ce2f9895516e1 0x1fd63fa88ed0449 0x184c1cb83cd143d) (w 0x22aa309c39f174a 0x21e4543429b8536 0xb5c4cd48ed98ca 0x287e53687689337))) (q (q (w 0x2ef22dcc4850b72 0x31aa101c30d0406 0x2da42bb86f103ae 0x1c6c3a983631886) (w 0x1dcc3ba83c310ee 0x137c4e188830eda 0x175c297854b18b6 0x88e31882228aef)) (q (w 0x28be203811b0875 0x2682449c30d1125 0xaca519c22b061a 0xf8448b42b386e2) (w 0x14bc4fd88830eda 0x220e2eb84df0a96 0x26da434c5d710d2 0x6442bf49178bae))))) (q (q (q (q (w 0x23c24dbc21b0a66 0x21dc3a9880d1112 0x152c35c86bf0efa 0xf5c153480d89be) (w 0xf5e130833b0482 0x6f2478c30713f9 0x8f413c827b0666 0x2e120decb4d0db2)) (q (w 0xf421049fd891e 0x179e2f3847d0b6a 0xaac52e81ab0eb5 0x2eec13582150436) (w 0x1b3c34383470686 0x289c642426b8dca 0x1e4416826b0f0e 0x1f843e981230f9e))) (q (q (w 0x18cc3e880f306da 0x1f7c31787e50a96 0x1fa430f87eb0a1a 0x9ac088878e84d7) (w 0x3c607888aa84d7 0x255a317c56b140d 0x1f723adc8ab0456 0xe6c2164a078a22)) (q (w 0x16fc258839e885b 0x245c514439f8a1a 0x5d43ed850d0fbe 0x8a2258c62f0fca) (w 0x12c43f48a2908b2 0x12c624e8aca8453 0x1f3c48bc0fd1315 0x14340b3885b0f46)))) (q (q (q (w 0x169419589ad0b7e 0x1274379816d0f1e 0x8a43f5862b0962 0xa5c12288aa8657) (w 0x1e3c19584b18516 0x10340ba833b02da 0x26b401887e90852 0x103419d84b08657)) (q (w 0xc43f483290852 0x1f3a258c175135a 0x2cb242dc7db1382 0x147a2e2c33b0b8a) (w 0x171428fc8ab01c6 0xca423284b110b6 0xc41fa87e90656 0x8a43f581750fb6))) (q (q (w 0x297c3f44229935a 0x8a61148a288653 0x281a134c52f04d1 0x1f7c3f087d31106) (w 0x229425284a70a1a 0xcae3f5854b0bae 0x8a44a785b10a3d 0x1f9428687df0656)) (q (w 0xcae0ba87db0c5e 0x243c3ff88cb1501 0x229460284a70942 0x9a2232c54b0bae) (w 0x1df445b855d0baa 0x1f7426f852f1376 0xb2423287eb0a22 0x91405f8a0d05b6)))))))) (q (q (q (q (q (q (q (w 0xa7c14b87cf1156 0x1f4c206832b0516 0x14343ef833b0fc2 0x18bc3f281750fb6) (w 0x247c246889e848b 0x1ee442b849d12da 0xa2e2978a0684d3 0x1434134c81f04d2)) (q (w 0xcae2df87d70fca 0x2dac4f2851d10a9 0xcac3ec80fd0ab6 0x1f943f087d30d5e) (w 0x281a195c50d0fbe 0x1f7c07e890b13f6 0x9a43ec44658a1a 0xcac2a781a908ca))) (q (q (w 0x1f7c2df87d70fca 0x1e8c16482db0a1a 0x12744e0426985ba 0xb2645b86f30fb2) (w 0x1f6c13485d50b12 0xcec14f862f02ea 0x253c14b88ab0c56 0x16bc11487b70f9e)) (q (w 0x1f6a134c2450fae 0x16242ea81750592 0x1edc3e7833b053e 0x9143eb85af129e) (w 0x24cc54d42c98452 0x2b426f852f09d2 0x1c6c288824b0fba 0x1dcc367865f0efa)))) (q (q (q (w 0x17d41f087790eda 0x1f7c13482c912f6 0x1f940ba87db0a1a 0x8ac19d829f0c5e) (w 0xa5c45587b70f9e 0x9143eb85af129e 0x15f445542698452 0x210447c87dc852f)) (q (w 0xd6c603877f0a22 0x152c571841f0fb2 0xb263f2850d0fbe 0x1e3c3e48af10eb5) (w 0x48c088811b0f9e 0x2e442e083ff00b2 0x1e8c452849d1256 0x14343ef854b0fb6))) (q (q (w 0x247a195c7eb0bae 0x229424e892b113e 0x1f6c3dc848d08fe 0x175c28687df0a96) (w 0x1f5c134832b0fd6 0x1f940ba8229048a 0x5943c444658c5e 0x24ac45383e70963)) (q (w 0x18bc3f2850d0fbe 0xaec3f581750fb6 0xb2407286d90bae 0x11944e387db0fd6) (w 0x1f940ba82690656 0x9143eb85af0c5e 0x21e44e142458452 0x914194426990d2))))) (q (q (q (q (w 0x1df439783c88577 0xb262a5867f0d0e 0x2f04391826301d9 0x98e2a583e7135e) (w 0xca61af819315d9 0x2b7c21c83a3113d 0x291c3318263093a 0x3cc07c80f51786)) (q (w 0x10a416487f10266 0xaec3f58329017e 0x1ee43f087d3017e 0x8ac0ba87db0fca) (w 0xd6445584e30f9e 0x8a42e082a30f1e 0x18bc12287e90c66 0x14343ef87dd09be))) (q (q (w 0xa8e23e842c84c7 0x2eac1518af51579 0x18bc13187d707fe 0x18cc2d682290b82) (w 0x98e28882450fd2 0x16b433a83690859 0x174c41f87a28577 0x13d42cf82bf05ee)) (q (w 0xaec55e836514da 0x16b4317833b130e 0xd6445584e30f9e 0x15e43ec82290c66) (w 0xaee12287e904c6 0x21ea17bc5891149 0xcfc194c4a501fa 0x1f6431787e50a96)))) (q (q (q (w 0x1f3c28687df04c6 0x8a40ba87db09c6 0x2f72195c2450fd2 0x2dc426433f9112) (w 0xa7c3d1830501fa 0x16fc4a78b570926 0x15e415d832b0fd6 0x1f3c45582630fb2)) (q (w 0x16b431984e306b2 0xcec11482450fd2 0xebc1be893a8453 0xffc55d841d0f82) (w 0x21743c7424586ca 0x257a131c0a9120a 0x203c455429f81b6 0x165c2d184228577))) (q (q (w 0xd6611487e68657 0xda60d481ab1141 0x13aa08dc11b0871 0x144a205c5330816) (w 0x2bcc0d3442d817e 0x119618386870e5e 0x14744e2833d0dd1 0x19a219ec30b060e)) (q (w 0x81c19e8a4907ce 0x156c23281310042 0x1f4c3f087e516d6 0x1f7a19ec7db01fa) (w 0x17c4286856d0f42 0x214442488cf0fce 0x1f72249c6810cfe 0x1cf422c8b87051e)))))) (q (q (q (q (q (w 0xfd428287d7005a 0xf8463f83f30b1a 0x2a43e987e11492 0xd1c641831889c7) (w 0x153c2a585710ada 0x1b9442887410a0e 0x1b5c38e87150e32 0x138c3f343199492)) (q (w 0x11c00282070632 0x317c0248493025a 0x11e3e987e11492 0x11c024c3bf0fbd) (w 0xdc45b584930262 0x12407d800107ba 0x11e22f87e68003 0x2e6461a8a150db1))) (q (q (w 0x144619404987fe 0x2d3c1b28049083a 0x111453585c7157a 0x1262228b1307fe) (w 0x17bc3e8876713d5 0xefe07388aa8633 0x1f442f7876705a2 0x18f42a584ce8927)) (q (w 0x2a22267c7eb0fca 0x14443ee8759160a 0x1af428687df0fc2 0x1cbc372882b15e6) (w 0x1ca43a9872510a2 0x1f5c11487d109b2 0x138e3f485150fca 0x24c022801f0cc5)))) (q (q (q (w 0x5440a7812d0266 0x2c0a282c6870d2a 0x14143888779137e 0x1f4c3d187670186) (w 0x12b2283c1270fd2 0x594283446b88d6 0x1f9427183e70f12 0x12b63eb82290a2a)) (q (w 0x22ac271c0e30f49 0x8a4302863f1636 0x10d2283c7e9099a 0x11d42dd843900b6) (w 0x37447f405b822e 0x1b6403881370f4a 0x101c088843f0f72 0x138c14c407190ea))) (q (q (w 0x1f5c28387eb00e2 0x1e3c3f48515089e 0x36c1224071895a 0xffc5cc839b099a) (w 0x91603884470b5e 0x1db44ab88771205 0x243c2fb86d50bb2 0x8542b985710396)) (q (w 0x2bcc5ea83490562 0xd5424e84d507ba 0x1ab4337807b003a 0x223c1a482b1042a) (w 0x53c32c86dd17aa 0x1e8c34988cb02a2 0x286424689f715e6 0x1ee43f087d306ca))))) (q (q (q (q (w 0x2e6424980a90746 0x1f4422385af07fe 0x132403c401d8452 0x1f441a18305147e) (w 0xdf402441cb8452 0x1b6c43b8c650fd6 0x2d4c1aa849d0396 0x1e3c00e88ab01d2)) (q (w 0xffc5cc8493048a 0x1f9403885af088e 0x1f7c3f487b90a2a 0x24aa00ec2290a1a) (w 0x134c3e780f313b6 0x232c024c85d025a 0x1f6436f86e30d06 0x1cbc25184d28397))) (q (q (w 0x2dac3438a1b121e 0x1f3c07e830704c6 0xd2418281f9147e 0x2d4c3c781cb0686) (w 0x1f4c0548493120a 0x1f6411487d10fc2 0x257a122c8ab081a 0x10d63d1839b88b2)) (q (w 0x3f43e785c313ad 0x1e744fc447581e6 0x1cbc39186871092 0x11d45b587e109a6) (w 0x16bc45583a3048a 0x12b63ec850d0fbe 0x17f44c989250f9d 0x185c31387e50a4e)))) (q (q (q (w 0x17b41a183050c3a 0x1f4428687e10ece 0xe5c1cd85bf0452 0x1f843e984a30d62) (w 0x24ac2d7847516d6 0xe8c12284ad093a 0x743ec88ab0fd2 0xe8c122839a89ab)) (q (w 0x1ff2283c01d0fd2 0xc1427f862703aa 0x141c3b3834310ca 0x1ac426a82870f9e) (w 0x127449584a30b7e 0x1f4c23a8b6b095a 0x8a43e887b90fc2 0x91445585af0fb2))) (q (q (w 0x12b63f483a3003a 0x1f9426ac16b085d 0x22c41a480790c4e 0x12340f689930686) (w 0x1fb42cf8b43083e 0x2e640708bcd1396 0x117414c857d0b36 0x1f4428684ad0f1e)) (q (w 0x22ac2d7840d0452 0x1fa41d1801d048a 0x1c7c24e89ae895b 0x5ac3f285270f12) (w 0x1f3c5d487eb0c4e 0x7b44c983031162 0x167c5a1841f091a 0x2e640708bcd1396))))))) (q (q (q (q (q (q (w 0x117414c857d0b36 0x8a43e8850d0f1e 0x22ac2d787d9072e 0x1fa41d1801d048a) (w 0x1b8c46586db10ee 0x7dc48d40e1895a 0x1f843d187670156 0x14343ef8b6b0746)) (q (w 0x743ec87e90452 0x11d409680210736 0x2124428868301c2 0x12b436d86dd0dbe) (w 0xe8c3f488ab048a 0x3862d7801d0fb2 0x3dc61e801f0c95 0x4cc269815101f6))) (q (q (w 0x1a043928693025a 0x7b605b865913ee 0x1f4c32580630961 0x135c04684b080c7) (w 0x1f843e98063187a 0x23607b80430746 0x1aa2181c2d10e91 0x197c12581d9045a)) (q (w 0x7e404680630e5e 0x1e8c1818bd50692 0x8a43e882d103da 0x10c3e987e10746) (w 0x1964340406381ee 0x18c099408d85a2 0x35436c808d025a 0x1e8c1cd80a901ca)))) (q (q (q (w 0xe8c3f087d303da 0x18e11487d105a2 0x127c25181db1421 0x134c0a8814f03f2) (w 0x1c9434983430692 0xb4432c89f70dba 0x1f3c11583c683b3 0x1c4c61e864b03c6)) (q (w 0x14343ef87e10fa6 0x1f44168886b0fd6 0x127c5fb41db8452 0x3040ed81f70bb2) (w 0x14343ef87e10162 0xfcc21a82290fa2 0xe8c054859b1732 0x18c3c7845d0b5e))) (q (q (w 0x1e8c06d839a83b7 0x1f843e981db03b2 0x1e3c1d182290fa2 0x1fa407087d900c6) (w 0x14bc59e4063803a 0x14443f287dd01c3 0x1f440b587890a2a 0xfaa0edc7e90452)) (q (w 0x4c426c80610002 0x212438286870e46 0x192c21886a70e3a 0x2bc0fb84a3187a) (w 0x26945b58b2d017a 0x1e3c4da85b108ea 0x1f443f087d303b6 0x14343ef83a30452))))) (q (q (q (q (w 0x18c3eb87e907ea 0x26d2030c01d0fb2 0x1c9438886870092 0x1f6411488731182) (w 0x76e06c88aa8093 0xd3c1d387a309c6 0x1ddc38886e50fa6 0x1c1c42488371282)) (q (w 0x1c9428687df07ea 0x8a43e888731182 0x2a4024878f0fb2 0xc0e168865a83c7) (w 0x18c3eb81e300c1 0x27a200ec7e9003a 0x22ac06c87a30ece 0x1c943bb88370606))) (q (q (w 0x23044a086e51092 0xfd443987110e0e 0x14343ef87e90fa6 0x18605482290fa2) (w 0x1a4c26c83a902a1 0x76432c89f70e4a 0x241424980db0f46 0x1f843e980610fae)) (q (w 0x2a411487d10fd2 0x18e28a87e480c3 0x76621e84c11579 0xffc3e08059022a) (w 0xc643e740598fae 0x8a43e8896703c7 0x2af42628ba0869f 0x4541a787eb027e)))) (q (q (q (w 0x36406787670db2 0x16418188ab01ba 0x1843ec85c108a6 0x7411487d10fd2) (w 0x131449c40598152 0x1863dc813f157a 0x1cbc26983c108d5 0x1a0434383a51182)) (q (w 0x3cc4e9812d04fa 0x1f843e9860500c2 0x2d440f140618852 0xd3a06cc1210246) (w 0x10e41c08b510ece 0x3645e18abd098e 0x1af445580610fd6 0x1e3c054801d0fd2))) (q (q (w 0x170411487d100b2 0x17040ec8b9080c3 0x224c45540d987fe 0x4840918b530f9e) (w 0x8a43e880d901e6 0xc1439e897281b3 0x8ac577865912ae 0x3943e788ab0f46)) (q (w 0x3cc0918b5306da 0x2e445d1891f06aa 0x14343ef87b90992 0x17043e8878f0152) (w 0x3643f582290926 0x16403087d7003a 0x15a445540618fd2 0x189c4b1826281b3)))))) (q (q (q (q (q (w 0xc142b489d90f9e 0x9140e5838f0686 0x124c3ec87d11156 0x1e8c23485bf0452) (w 0x2a402487d70286 0x2ba428287788243 0x4fe36e8725074e 0x4840f68659071e)) (q (w 0x1f4c23481430f46 0x124c3ec87d10fc2 0x8a405480490fae 0x19641c8813e8243) (w 0x54c0b0413f83da 0xcdc40a87ce82a7 0x1b640418153060a 0x4fc3d180e501aa))) (q (q (w 0xef405487e10fa6 0x189c15c40e58996 0x1f3c0a4826312c6 0xd0c182856902c2) (w 0xe443d180830396 0x9140738b5301ae 0xef426580e51156 0x1f643e88121157a)) (q (w 0x2a402487d70926 0x912072c5bf0452 0x4fc0a884d90752 0x1f643e887e10fa6) (w 0x2a402487d70926 0x1cbc340868f0452 0x39c1c787a30d0e 0x1f4404688ab048a)))) (q (q (q (w 0x8a405480490fae 0x39e43587ea811b 0x23409680f301ca 0x1f6402487d70926) (w 0x182046c2290152 0x1e3c04684291452 0x16600e87e900b2 0x1861f085350dd1)) (q (w 0xa1c11a89cb1319 0x2af2046c6270b62 0x48623880e5898e 0x1b6444f80a30569) (w 0x1ee45c88ba3123e 0x63409085af0b82 0x1ce45718c0306d6 0x16400e850d00e2))) (q (q (w 0x14bc56689fa80e3 0x1f7c26f85150fca 0x1f3a090c5d50a1a 0x2c9c5a6878f0ec2) (w 0x132c24e87d90fd6 0x2cb20a4c2290fa2 0x3cc0a4887d07e6 0x11642d7849d0fb2)) (q (w 0x145407087e48293 0x8a43e88bd70f12 0x38628887dd08b2 0x19c2978b3d0f11) (w 0x100c28a86d90fca 0x8a43e88423071a 0x14443ee84590b5e 0x132c16880e682a7))))) (q (q (q (q (w 0x1a1c09884751156 0x1ac3c784d30e5e 0x127411487d100be 0x72e26587ea81cf) (w 0xa3c39e877f18e2 0x17428a81a50fca 0xf542d7849d01ce 0x1f7c1e785110fba)) (q (w 0x8e445540e78a1a 0x1f942d58b3103b3 0x1f442df85150242 0x1f7c26f85af0452) (w 0xb443c941218a1a 0x24dc0a387cf1156 0x39c36c81210fd6 0x3840a9835b0832))) (q (q (w 0x14443ee818d0292 0x1f4428687e908b2 0x1c43ec80590452 0xf2c1e784cd092e) (w 0x38600e8471157a 0x16a4073c4f710a5 0xa7401d8891083e 0x22ac2d7829908ba)) (q (w 0xec07386568243 0x16bc21085a9083e 0x1f3c3d981ca8077 0x100455e803b050e) (w 0x1f7c11487d10842 0x22ac090878f0a1a 0x25e201dc4590b5e 0x14f43f240e78bb2)))) (q (q (q (w 0x233439288510a2a 0x1f443f087d309a6 0xb4424e80e70452 0x2af41de82290fa2) (w 0xec22c84210802 0x743f485af01c2 0xee03887d900b2 0x1f4435e81630f1d)) (q (w 0x38607187a30452 0x3cc08780cd0f1d 0x1f3c2e182870316 0x265c5fb83710192) (w 0x1f4c03e87eb0bae 0x14343ef82290fa2 0x38445585b1093a 0x743f4803b0fae))) (q (q (w 0xee03887d900b2 0x33621983710199 0x1ba2070c14b0f49 0x2d52071c53907c6) (w 0x4c444d86cf1092 0x119427f872f0e46 0x3f45798a21034e 0x1f5c024806301cf)) (q (w 0x3f43f582310286 0x1f443f087d30f66 0x1e3c28687df0452 0x1872090c7d901c2) (w 0xccc518892b0bd6 0x8d423a883d165a 0x1244da85b1050e 0x1e3c11487b907ea))))))))) (q (q (q (q (q (q (q (q (w 0x19ca0a1c5c30fb2 0x1f3c0a187d70b5e 0x212a090c0e10242 0xc140ea821306d2) (w 0x1f94313861715d6 0x1fac2df85eb01ce 0x11d43e781f50462 0x50c05e80af0b62)) (q (w 0x11643eb8049136a 0x2af4070878f0242 0x1f443dc87e10fa6 0x1f6428687df0452) (w 0xcdc51087ce815f 0x1f72090c7e1060a 0x28fc3d481bd0342 0x14343ef8287046a))) (q (q (w 0x8c407341438b62 0x2bcc09081430f9e 0x11d43e887e10fa6 0x16fc11489b50b62) (w 0x11d4596892b00c6 0x1e3c02489b50b62 0x3843ec83f50452 0x1263f4805900e2)) (q (w 0x1f94073c6271715 0x2b429b879515e6 0x1a7c182830b0176 0x3f411588150462) (w 0x14343ef87e10fa6 0x1f44168886b0fd6 0x2bc070878f0452 0x1f6402c803b003a)))) (q (q (q (w 0x1732090c7e900e2 0x26140868b31005a 0x14443ee84df0a5e 0x14343ef87e10fa6) (w 0x39c3f28061077a 0x1fac09087cf066e 0x8a43e882d110d6 0xec00e80af0092)) (q (w 0x1fa403887d900b2 0x8d40dd8142805b 0x4363dc85c3050e 0x4343e7833d1441) (w 0x8a43e887e115e6 0x22ac28687df099a 0xb42b587d70b5e 0x1643f480e10f1e))) (q (q (w 0x43603887d90092 0xc143e782130961 0x1f843e980e7011a 0x23611487d10f72) (w 0x1f94046892b0199 0xb44558475021a 0x1f5c2d780e10f1e 0x1f443e980af0092)) (q (w 0x14343ef801d0452 0x16403887d90076 0xa2c653401d8fd2 0xb611487d110a2) (w 0x18c016872509a5 0x13541a4402d8fd2 0x743b380630dba 0x4fa01dc2290fa2))))) (q (q (q (q (w 0x1a6c61e4049816e 0x3042978535032e 0x214432c865d194e 0x128c024878f0076) (w 0x1f843e98af3005a 0x18c3d187d90fa2 0x1c400e82290ece 0xf9c395402d8fd2)) (q (w 0x1f440b58789085e 0x2a342fb403b8452 0x1a0434388510e5e 0x2772024c9e1025a) (w 0x1f4c26c8a810002 0x605580b50fc2 0x17dc29a856f0f3d 0x1c8c37288510692))) (q (q (w 0x2ac000872f0e4a 0x11d45b58049016a 0x22ac2d8803b0f1e 0x1e8c3b38063005a) (w 0x16403887d9003a 0x14343ef87e90fc2 0x2fd2000c2290fa2 0x3dc07d801f0562)) (q (w 0x4cc0a7815103f2 0x1a4c1a18349025a 0x27dc57986dd0d02 0x274c3eb401d8cb2) (w 0x19bc0f3802905fe 0x5442fb82b10d5a 0x8743478851029e 0x27843408a1b03f2)))) (q (q (q (w 0xb63f08ac7025a 0xb406182ff0fad 0x8a43e885b108ea 0xb63c787a30fb6) (w 0xb445580b70039 0x1f443f087d30f1e 0x16a00ec7a30452 0x7c328402d8522)) (q (w 0x4cc0a880f901ea 0x1a1c34a85fd025a 0x1de44d9403b8dca 0xac42c740498e22) (w 0xec5018343042a 0x1a540a786e515e6 0x1a540a8403b85ae 0x66445540598092))) (q (q (w 0x236120823e80b7 0x22aa057c2571155 0x67c45540b584b6 0x39e12f88aa819b) (w 0x22aa086c2591155 0x9744554121850e 0x50e12a88aa827f 0x22aa075c24101d5)) (q (w 0x35c45540cf819e 0x37606e88aa81af 0x22aa0a3c2531155 0x16dc45540e981d2) (w 0x54e2de88aa8293 0x22aa0cbc2931155 0x8d445541998336 0x67e12083008337)))))) (q (q (q (q (q (w 0xaa20d0c241054d 0xbf445541a78482 0x72e17d88aa8377 0x22aa0f1c88b1155) (w 0x62c45541e78e16 0x7b617488aa8317 0x22aa0fac9011155 0x25d445541f99396)) (q (w 0x8e64a188aa846b 0x22aa11fca511155 0x29bc45542459446 0x9563a388aa84a7) (w 0x22aa12bcb011155 0x28f4455425995fe 0x97657288aa84b7 0x22aa12fca631155))) (q (q (w 0xd445542639636 0xa1e5f288aa806b 0x22aa149caf11155 0x68c455429d90fe) (w 0x2e120800a8347 0x22aa153c2411871 0x2afc45542a98bd2 0x44e08988aa8573)) (q (w 0x22aa174c8fd1155 0x25c45542fb8712 0x8be120822e812f 0x22aa17ecbaf1155) (w 0x90437f43018f9a 0xcce35a88aa8607 0x22aa19ec8b31155 0x15c455434f875a)))) (q (q (q (w 0xd56120847280af 0x22aa142c2851155 0x90445440d381a6 0xda64a988aa8483) (w 0x22aa1c0c6571155 0x283c45543898ba2 0xe6e4c088aa871f 0x27321d3ca651155)) (q (w 0x9401184130b22 0x137c2a58362875b 0x11fc24682648783 0xf3e07a8650878f) (w 0x275439985190af1 0xfac3fa885887d7 0xfae286845f13aa 0x15941bd82a51355))) (q (q (w 0x89611285c70896 0xa9642c844b0fe9 0x216422582250fe9 0x188c31c800d0812) (w 0x13e2112c3eb1062 0x1b744f343eb8a22 0x1ec4200c2d709ce 0x20bc0b9878b1012)) (q (w 0x104e11283eb1046 0x1e2c44784e70db9 0x209220cc80902fa 0x10c62a485650afe) (w 0x15428482fd0a35 0xde40c7843107b2 0x169c3058015027e 0x256c339859f0b52))))) (q (q (q (q (w 0xb440a983330842 0x1e2c10e8419057e 0x2024209848702fa 0xbfc0a08455001a) (w 0x20bc1f588230a5e 0x235a02ac175044a 0x1f742978771085e 0x121c28c87e50f46)) (q (w 0xe7c13284b90dfa 0x1540b9862905fe 0x196202ac22507d6 0x4a434085ef0ece) (w 0x5f61f6861a8283 0xe0c1c6805f0281 0x231c5e880f3023e 0xcdc30c85270416))) (q (q (w 0x137424c83970766 0x14342f786130b4a 0xe7c0be85190b7e 0x18a422f83010f56) (w 0x743f2405f897a 0x137424c85ef0ece 0x17bc26687d9097a 0x18a41cf817d0a32)) (q (w 0x7622f822500aa 0x1b944f381730f11 0x1e8c4fd81418ef2 0x17543f287dd0fa2) (w 0x17bc00e84b50c26 0x14642df845f0a1a 0x5a411280550c52 0x243c1ae828e803b)))) (q (q (q (w 0x82e297885118aa 0xb4410e8807111d 0x92c4aa895c844b 0x220217ec2d10b16) (w 0x19dc3508129171e 0x197c30183a10d52 0xbf42f98b190ef2 0x2fc2978349042a)) (q (w 0x1b7401f819109be 0xb44273873d0d02 0x3b625280ec8253 0x64616d8191007d) (w 0xb6e23883af0e59 0x29aa17ecb850c29 0xbaa1c1c3ff088a 0x16245fb43978156))) (q (q (w 0x30fc509817c8743 0x25b441243af8896 0xece25d84af0f86 0x108404c8bb30035) (w 0x151c1bb8c3f0b2a 0x112c27083ed06fe 0x12dc221401b87fe 0x6c1d9826486ef)) (q (w 0xd9445c88248037 0x1f221bfc3ff0036 0xebc04c838d00a2 0x16541bf88d306f6) (w 0xfbc1b282ff11c6 0x6e1ff844b0036 0xdfe1be8af7169d 0x7340f581a7037d))))))) (q (q (q (q (q (q (w 0x1dac1dd852502ea 0x2643e48bcb006e 0x6c27e891516ba 0xcf445c82ff1756) (w 0xffc471859506fe 0xddc22583ef06ca 0x6e1ff88e30b2a 0x2f2c068800d0731)) (q (w 0xdc2c283ba834f 0x12dc38784430606 0xdfc0d3801b067a 0xd941ff88e30b2a) (w 0x5a417f844b07de 0x2dcc4a6800e8037 0x151c221830302ae 0x3e00d83ff0896))) (q (q (w 0x10e400b803d0031 0x2dcc18180eb09c2 0xffc22585950b3a 0x28ac00a40178036) (w 0x561be844b09c2 0x6425780171789 0x44199809909c2 0x204a008c01b0896)) (q (w 0x112c2ca85c116e6 0x5e0088bb307fe 0x3c5d982930f91 0x3e00884b7002e) (w 0xffc22584050f91 0x460688bcb0036 0x10741a981150029 0x34400680110b2a)))) (q (q (q (w 0x6c1ff844b1796 0x112c5c280b28023 0x3e008800f01aa 0x107c1b58ae31025) (w 0x3c2108595080a 0x46225801b07fe 0x12bc5e280a108ed 0x165c2a380110032)) (q (w 0x6c00784210b2a 0x62007c3ff0896 0x3c24184790a42 0xe3402980328023) (w 0xdac05940158836 0x12cc3e280150846 0x34132817d113e 0x120c23c83ff0896))) (q (q (w 0x227a007c011001e 0x10ea008c47b0912 0xc40274015870e 0x249c46087ee802f) (w 0x6e2d680848033 0xce11582cf15dd 0xc34577858b0559 0xf64a8881c806f)) (q (w 0x1f9a027c7371961 0x19c03f40538a22 0x212443b88e080cf 0x232c01086d080ff) (w 0x152c03f40858d0a 0x1844631407f894a 0x43f340998bca 0x1bc3e440a18fb6))))) (q (q (q (q (w 0x7bc033808f071e 0x844573809703e6 0xf343c482bf059e 0xcc41908343068e) (w 0x2d7c10783051392 0x14342da87b91822 0x15ac3f382290fa2 0x1e240b5878e80cf)) (q (w 0x1e43f583210f66 0x14343ef87cf00ce 0x19e3f382290fa2 0x1fc079888501b1) (w 0x1c8c182858b0cbe 0x134c46488a50e5e 0x67c12d406f8a96 0x7340e8848b01de))) (q (q (w 0x1f9c5af801300fa 0xd6419b87b90af2 0x25c29f807c812f 0x15e43f3850d16be) (w 0x13040724097866e 0x9942f384368167 0x29b457a89350166 0x170422383ff0f72)) (q (w 0x3c3ed40b38fce 0x1c63f380b300e2 0x1f44217828b11ad 0x5cc03187e70452) (w 0x2ce3f381690f46 0x88c06ac17d09b9 0x2cc4ea8631090a 0x15d2059c7e708ae)))) (q (q (q (w 0x210c3a9852d1492 0x29c3708ae716d6 0x68403381cb01fa 0x1f8404b83310f9e) (w 0xc14114814b0fa6 0x15843f2854916be 0x1ee42df89650902 0x2f1c60885af0c3e)) (q (w 0x1f6409387e70002 0x19e05987db00e2 0x5ac3c4842f0de9 0xb3c1a186e10ea6) (w 0x2f1c033878f0532 0x2d7c18282290fa2 0x12042b087e50a92 0x187c3dc85bf12ca))) (q (q (w 0x1f6c0008c110b5e 0x1f9c22c87e70166 0x145403787e480cf 0x14343ef87b30f9e) (w 0x8a43e880710fb2 0x6bc043406f8fce 0x1bc3c782290fa2 0x14543f2854b1256)) (q (w 0x1c43f3850d0fbe 0x19c3f580b30fb6 0x29e2df8a1c80cf 0x152c06cc1af0961) (w 0x8a43e8850d0fbe 0x123c053892b0fd6 0x16bc00080670f46 0x1f6c03887e70f72)))))) (q (q (q (q (q (w 0x19e3f380630166 0xf54217838b011d 0x7ac55e854b11ea 0x1fac03c8b9f03e6) (w 0x6c2ff84f515aa 0x5f409a81a1028e 0x18c424287330546 0x14343ef85af03e2)) (q (w 0x19c24e82290fa2 0x14c3f384590ad6 0x1b941908086811f 0x1ecc47d878f0f0e) (w 0x1f4428687df061a 0x127403887d90452 0x1f6c3e787e700ce 0x14c459e4087811e))) (q (q (w 0x8432a8663072a 0xe5c5b589630262 0x1e8c07e855b040e 0x1f8414b81a30f1e) (w 0x1f6411487d10fa6 0x15ac033849d00e2 0x14343ef80530fba 0x187c04787db0f9e)) (q (w 0x23e3f380870fd6 0x1f6033848b00f9 0x36c153822f0025 0x1f400d8563076a) (w 0x187c5e3808f0342 0x8a428680870fd6 0x4e3f384590ad6 0x1c403780970fd5)))) (q (q (q (w 0x6e3d18067093a 0x6941a480ed0db5 0x57c0b58275085e 0x37c30f810b0fd6) (w 0x6c3c7857b0522 0x8a43e887a3059e 0x1f7c03380710fb2 0x1f600987e70a1a)) (q (w 0x1cc40e384ed0ca1 0x159a043c6db0cfe 0x21dc076860d161a 0x137c2a589b7010e) (w 0xd545a6827e810f 0xb843b48b9f0372 0x187c04c886f0ac6 0xbac04387eb0bca))) (q (q (w 0x256c06d80430f1e 0x2a403e848f13fa 0x16bc3e987b90fc2 0x1c43ec82290fa2) (w 0x19c24e850d0fbe 0x14c3ee84590ad6 0x1f9c00985c304c2 0x1e3c247801a80fb)) (q (w 0x21e3f3857b076a 0x8a43e880d90035 0x1fac2a58067093a 0x4c03e80870c3e) (w 0x14343ef856b08b2 0x1ac0de401b8fce 0xa4408781370f76 0x143403e801b0f1e))))) (q (q (q (q (w 0x1f9c00985c308b2 0xa14037878e8037 0x96417d87eb0f46 0x12743dc801b0242) (w 0x4c2e1805300ce 0x30fc1ab401b8fce 0x9045368b230806 0x1ee415b8169157a)) (q (w 0x18c403380710a1a 0x5f424287e708b2 0x1ccc23181210546 0x6c3ed81f10c62) (w 0x1f9c2d780530026 0x4e3f380630ad6 0x2dc4124899b0205 0x6ac32f88510e2e))) (q (q (w 0x25bc3c3877f0f02 0x1fac03c85d71076 0x127403887d9081a 0xb4428687df00ce) (w 0x1fa43f382290fa2 0x6e3e7822b0026 0x1f3c00d83d71641 0x16bc093857b052e)) (q (w 0x1f6c22b82290fa2 0x6e3f380130002 0x8a43e887610fd5 0x1f3c3f38067093a) (w 0x6c3c780710fb2 0x19c25e80130fd2 0x1f9c00980010fb6 0x1f6c25e80668037)))) (q (q (q (w 0x1ae00987e70002 0x1ac3f588ed00c5 0x1f7400d830105a2 0x8a43e8850d0fbe) (w 0x115c3f48067093a 0x1f9c00980010fb6 0x124c500401b80a6 0x136c22b88ed11f2)) (q (w 0x23543bf88410fca 0x1fac31d8229099e 0x43ed801b0c52 0x4c3f48067093a) (w 0x4e3f3850d0fbe 0x4e00980530fb9 0x1f9c3be8a290a05 0x48c1828a0b0b0e))) (q (q (w 0x18142a5860d00f2 0x12dc3ec401b8fb2 0x19e05f810480c7 0x10da016c4530059) (w 0x1ae2e0843b04d6 0x28ca01dc03b0091 0xc341a1406f859e 0x176041805c80e3)) (q (w 0x144a03ecb9700e1 0x5a041c417074a 0xd643e840878192 0x7bc054813e811f) (w 0x2b9c18d81a1134a 0x221c079826f07e6 0xf441e9884705da 0x2d7c6088a5b041a)))))))) (q (q (q (q (q (q (w 0x16b430f8bbf0992 0x1ee428680011452 0xd642af842900a6 0x4c3eb81690fb6) (w 0x25e3f380e10f1e 0x178c2058b0d05c5 0x1b943a687830da6 0x1d0405f8a4915ba)) (q (w 0x136426987450efa 0x296454083c90cf6 0x230426f82c90a96 0x102c48740999082) (w 0x2c3425084a71112 0x21dc00d875303f6 0x1c8c39486e50efa 0x137c3e987e10e5e))) (q (q (w 0x6e2a580530fba 0x1f4c3f088410132 0x14c3ee80130fae 0x1c9439e83c88133) (w 0x17bc26f854b0132 0x1f9c28680010fbe 0x14c3ee87d30fc2 0x157c3f284290296)) (q (w 0x3843c780970fd6 0x5a43ed408f811e 0x210400d408f811e 0xe7c06a401b8e4a) (w 0x25e00e862902aa 0xdc41ca8ccb1371 0x239c25484ab113a 0x127404b87eb0bae)))) (q (q (q (w 0x1f7c1fa87d30fc2 0x1f9c11487d10a1a 0x157c3f2852f008e 0x1f6400b80530fba) (w 0x49c00987d7011e 0x266162820a812f 0x1cd43bf82150436 0x152c46a89f511da)) (q (w 0x2ce00b852f18b6 0x30ac09483010f9d 0x1fac00e86290152 0x1f8409380970166) (w 0x5c02987dd0fa6 0x8a43e8850d0fbe 0x11c00987d70fce 0x157c3f2808f0fb2))) (q (q (w 0x740bc878e803b 0x4c04785790142 0x1e240bf878e803b 0x1b9446d89e71412) (w 0x1d9c2fb87790ee6 0x1f9c11487d10142 0x5c2af87e50a5e 0x1f5c02987dd0062)) (q (w 0xc600e87a30026 0x1f842bb805f0fd5 0x7400980530fba 0x1f4428687df0062) (w 0x5bc3c787e50452 0x17e0188062808f 0x17c26e80110f7d 0x1fa4318844d02fa))))) (q (q (q (q (w 0x1f6422787b9008e 0x1bc42fd40478062 0x20b401b83c10aba 0x99c21c83bd01e6) (w 0x152c26f84dd0022 0x18c4226817d096e 0x1f843f583190fd2 0x1f7c02987dd0f72)) (q (w 0x1f6422787e50a1a 0x1f4400e87a30062 0x11e02387cf0452 0x1d9c29781410bed) (w 0x1f7402382a50fd2 0x1f6400e87a300a6 0x8a43e8850d0062 0x2d6c05340478fca))) (q (q (w 0x187c40f85ad14b6 0x1ee426485c10a1a 0x4c00080310fb2 0x1e3a02fc01d0fb6) (w 0x152c06588f509aa 0x1f4400987eb00f2 0x7428687df0452 0x23e460885e80c7)) (q (w 0x1e3c06189450592 0x137c01887d30fc2 0x4c3eb80530fba 0x1f3c00e82290fa2) (w 0x18c253850d0fbe 0x17c3f587db0fca 0x37401a4097808e 0x1ac2d4840706ae)))) (q (q (q (w 0x25c14c82630222 0x8dc031849d1506 0x17c3f58079101a 0x1f4c3dc87e10f9e) (w 0x14343ef80530fba 0xc43ec844f0fca 0x8a43e880130fae 0x16b42f7801d0f46)) (q (w 0xd602387db0002 0xb40b5849d0a85 0x44d487eb0036 0x1f7c11487d10fb2) (w 0x23a016c0310a1a 0x134c164873d094e 0xb43c780c30792 0x26a43f5854b0036))) (q (q (w 0xc43ec87d30fc2 0x1f7428687df09be 0x1f5c00087e500a6 0x1f4402387db0026) (w 0x601a801d0452 0x16442c481871711 0x4e4fb8941082a 0x352000c5150001)) (q (w 0x112c25a862311a2 0x600087e68037 0x24c453c401d8542 0xc6027870c805b) (w 0x454214892f11d1 0x11e0c08000806b 0x1912027c1b70001 0x2029c0f501f2)))))) (q (q (q (q (q (w 0xd7c1fc405f8a32 0x23ca031cac706ba 0x14b4184406b85ee 0x25e3bd860880f3) (w 0x1aea050c889121d 0x313452440a7817e 0x4e06280128167 0x2061c5170001)) (q (w 0x16c00040c98332 0x32e0e2800080b7 0x80206ac1130001 0x17da06cc0010a2e) (w 0x179c44f40df85ba 0x3861be83ff1756 0x21b2048c02b0121 0x244400040e58c6a))) (q (q (w 0x6d400040ed8336 0x2081c7c901df 0x16c0f34105990e 0x12fc26282648217) (w 0x45614d80008227 0x9c2090c3cb05b5 0x171c40f41298b42 0x4fe0a983a6826b)) (q (w 0x1a9204ec09f0139 0x13400b409f869a 0x5062da85b8809b 0xeb20a3c5b5143d) (w 0xb7400940bd817a 0x52e11380008027 0x20aac2890001 0x1d40004157832e)))) (q (q (q (w 0x5e6146800080eb 0x20bec1b10001 0x2e433d400180e6 0x4bc011824c80e7) (w 0x2dc34f412f8176 0x5fe168879b0f62 0x1ec466b82d70075 0x6b201dc79b1052)) (q (w 0x1a2c09e8393152e 0x1e0498045000e 0x72426883df00f5 0xeac1a8800715be) (w 0x1b044a08b7b1332 0x191432588450cd6 0x1a04099804514a6 0x24c05f89710032))) (q (q (w 0x54444c8844800f 0x4cc022800714a6 0x24c05f80190d02 0x91c2c888dc800f) (w 0x7e0118025003e 0x1a4446d88af12d1 0x4cc00f8007029e 0x1e05f80190d02)) (q (w 0x7fc42f84a70c1d 0x236c4578989081e 0x1a3434886c510ee 0x2092049c313017e) (w 0x26240d481818a1e 0x181c18986c9030f 0x156430741978ca2 0x2dec1d5842d15be))))) (w 0x1c4436781868333 0x192c0cb87810332 0x61e32886070626 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1122437),(3,172881056634387572507788299822769260142615),(5,954848893111279669),(6,163),(7,15101255893),(8,9335065932723656384674),(9,4612068861783472250909),(10,9076798001593970122902),(11,8322211925),(12,1878047777884643348),(13,1148557008301686999),(14,16711688377),(15,25691887514806439620190213),(16,153933305790469),(22,38387896287281850947977286),(24,1535784104560721956),(25,2398355982999265452054),(26,122060220342407),(27,4685968426419391750166),(29,5030423864941701591659251824607297),(30,1753174),(31,37783101291044111051563044),(35,12416639028),(36,1945623764205535252),(37,1416251145350862533945784750355108397639417885),(38,38387305919405101037404213),(39,15503646887),(41,14351864157159685283844),(42,1148549861476049044),(43,1148524020133584948),(44,4612068857383009550348),(45,11611185204),(46,7637843850511506276487),(47,249),(48,563012082338471996),(49,95042366040471626455577920363799373042387783174529044),(51,93694924242954495960981525),(52,122113314206249757130022941),(53,4685968444013859741716),(54,16644841496),(55,4685765758938131963924),(56,1441221704109490231),(57,7140250064340820585500926894383129),(58,1253513),(59,508960088569397265),(60,8744265658175870189648),(62,314462462161203361683658219545),(63,124826276857168573766492182),(64,14093884491596093177907),(65,841883855432524205103840960532),(66,71282143448723934312881552829270081542),(67,38386973832974677137874972),(70,837769598262722613),(71,1032526621482544827231367274516),(72,25388807397082652425232390),(73,26675583118617123791615525908807537975148817883140),(74,1531270604228059155),(75,38387896287285699708321854),(76,4649875533854591020211433216285087605102854188),(77,12655038453846748413990),(78,609140252142318316026823090323),(79,32039855012066195602448388),(80,4103490942438518049781845644519863777363345452),(82,2031716),(83,3136216737648679788566),(87,9002857885867223318580),(89,18777495616067495222806128876532965422),(90,9002839868169239298100),(94,102770058244427991996243973),(97,241),(99,122060220833949),(100,11074052148),(101,828759099600830600),(102,828757449729155124),(103,84122639949876),(105,86321663098932),(106,9076667382909312974900),(107,117107988783156),(108,112),(110,84122639835188),(111,1711436585125715997),(112,76472749417889753648914594),(113,4612140935321234145297),(114,38387896201690914952224790),(115,9076653869361651695668),(116,117107988668468),(117,5756068780064155664437),(118,968375087236440116),(119,12282290311),(120,9408979020803176939572),(127,14647106643980540108804),(129,100616522317956),(130,104465954168967),(132,136349710737540),(133,9002857885867558936628),(134,9002857885867223187508),(137,140202699579596),(138,16711622708),(141,999917878962077843),(144,136354408931537),(146,8523364153084907806882),(148,8191322751510859112615),(151,93097618525725993520513029),(154,9445881515601102069975),(157,1148557009844887648),(159,8117540287063797243956),(160,633901773896658350518551879890),(161,846777896022474804),(162,76169411036720840517574803),(163,5192923331761425220960975106777298),(164,16980549684),(165,16174817457),(169,16443416628),(170,12953526455),(171,12953526324),(174,11437661439067005837365),(188,12416639129),(190,12282355879),(191,614065413200886770986723483670),(192,2031718),(193,30225580658762184805892100),(194,1324087980348203014),(195,115197773560926465807159119717485833889963791839254396140720799748),(196,38388006967746293205008432),(197,74357940746170611323273268),(198,15436906723),(200,4612194981816908029997),(202,1315079681447600132),(204,19888200205335230459487618764935928851601921797423439326421005),(205,12282388532),(206,16644251744),(217,16644284512),(221,139100905775156),(224,16644284480),(225,11363649242107862032389),(227,122113314269304002955452469),(229,139100905906228),(231,140204377366732),(233,105016045478050),(236,12013690932),(237,86321931657268),(238,1657386792661942317),(239,307041168638461097597651427356),(241,16442687540),(242,1603336999258267693),(243,9002857885867558862900),(244,1459212463857246217),(246,851275997957562420),(248,1139547610023633080),(250,140200014716980),(251,262474421489161483201370275844),(252,9002839868169843277876),(253,13209309965288424874031),(257,2576145825245948874594892160344089),(258,9335183041157442216142),(259,463918594066161671),(260,115465624213973144219402310),(263,131957436235919),(265,20771337609743961784390301034488209425),(272,16644841488),(274,37783101313542317509083153),(280,562985691509088278),(281,1396163717401862163),(282,1139514621251829812),(283,11363577191111229612061),(284,1117010918040322100),(287,118208037281844),(290,633901773785977887723682725940),(295,4612068857384620294164),(297,9408979024651468054580),(298,1148557009375043636),(299,64382089098034530724585524),(302,1148536114828992564),(303,990910129816969268),(306,14631420108),(308,2576175538829649066693219771400258),(310,16644579424),(314,855785096552431766),(318,436893145997950996),(320,1918659562391637983241),(321,16644251664),(323,959351393092788276),(327,1878069771674361924),(329,118211795263540),(330,16644579344),(332,12416393268),(334,959382179619577908),(335,972894631258988697),(338,9408979020254428274903),(340,626473526762809309505466318900),(341,1396149423549374486),(343,15237452002731642806327),(345,172882219891467661308025227170367893020711),(346,74357940935342691024519315),(348,77078356138423477672886324),(349,9002857885867223064628),(350,9150269676428479438901),(357,208915598368797),(358,11807303351597028188180),(367,1711436585461194781),(370,869298643609600052),(371,107),(372,1112492474402766900),(375,1000293939306801620495058313269),(376,2150175607069896720337864199553028),(377,139101174472756),(378,77078356084376432981581986),(380,34156213174242234870497328),(382,74961518356394069072191622),(385,5756068781163868618805),(388,4169459615997507649616),(392,1720444884026351671),(395,3456787025699210412184038061023333265229160470),(398,106115691282594),(402,1148557007093506231),(403,1612349146651205702),(404,4685968444013389733913),(405,1130522268021588116),(406,105015642783906),(407,1148522920622260386),(412,9408979012007419863202),(415,33615953909756782696645977944067175188302676811820),(416,1585403421229195361),(423,959370087072161844),(432,1459212463857246212),(433,108210888628097960200814670),(436,7932928714642998607924),(441,9445881522749001294017),(442,13577312604388260847633),(448,950360687451996212),(449,140202162692303),(450,262466260059102798556430442500),(452,628950013370527898150555066420),(458,15053020595190753755202),(461,126037305763245688489812020),(462,932334193106534532),(464,4612122919273859915805),(472,2576145827663911225812140891185174),(475,77380661434360918514974908),(479,117108525670452),(480,886463600268612827217258004558),(481,1612345298024800335),(483,121510330744989),(487,122406174453910658544091140),(501,229),(504,1103486374659940518),(512,4612194980714980286481),(516,139104865665236),(517,111234309995293603084910637),(527,990910679573102740),(530,6937188265686821825131012254384150),(531,9261364524272049627284),(534,841883855432524203454439530521),(537,436900846740488214),(540,999917878962077846),(542,9076770979996205965462),(543,140202229817479),(548,140202162692249),(560,7261734054629727131314445433454662),(563,16643522584),(567,155039394127890),(584,1139547059999326365),(586,1135030266232471708),(589,9445881516149313994914),(626,1873633797380907105),(630,107604728577300715888910341),(632,1603340847749865477),(633,1878069769794920477),(636,2031845),(639,14905446628856175190060),(645,1022594089789506730268404990039),(647,231),(657,37783433354946641343520793),(660,38386973832963681350451225),(661,8818399452329718177942),(671,1148557009375371469),(674,31133418946813199999688726),(681,1139547610023649464),(682,16644251712),(685,4169428084752130891798),(686,13208377720165357772847),(691,2576128482599459764189059174686726),(704,4686035996356855111709),(713,77078245444448234050519202),(729,1787984030600568836),(741,9076811514592278274198),(752,1139547059999383758),(764,67132261031769992436841700808414363654),(765,14905446628856040898589),(766,122113314206249757130063927),(768,5132063721736688662495436910100668),(780,1153061708313116862),(790,16644284432),(802,1751936540138848260),(803,38386973832963681350492182),(804,1769950938648330244),(805,1787965337157812228),(806,1148555358832615535),(807,1751958533056086060),(808,1823994134176776196),(809,3318039),(815,3547445),(816,53171695977222787670108087562583679029),(817,2435051291319650533380),(818,1540282755446136851),(819,3318025),(824,81304430810679363213336642),(828,2629943),(830,1153060608666992819),(833,3449113),(834,3514649),(835,3547417),(841,3514653),(842,3547421),(844,619044981234851520566003335322),(846,3350821),(851,14499618272979467206722),(852,1783483730447679532),(853,14794766178158820032578),(856,14942340130748496445506),(861,2213848007114865426452),(862,562996687028002841),(865,3210003715043230982169),(866,3383607),(869,1139527817807634585),(870,11363757335096324431892),(871,3547447),(882,3547457),(883,3252549),(884,563009333559427132),(885,3252551),(890,13577312605487772336145),(891,1878068121400131634),(892,16644251676),(893,14610298737421724516418),(896,9335065928322052685958),(897,277330608654923736974124138512),(900,2793793),(905,436900846740586566),(907,3449175),(909,3449189),(912,51177427936563469212387987540404125700),(915,9335183028513058496708),(925,309521886228302928163606331430),(927,3449191),(933,14093884491596093415511),(936,34156213174254881468710950),(937,3481969),(938,53171412006152339592386521244270780445),(939,202866405654608),(942,4612068860133399461917),(943,479170744036687511012086748975743252226077),(945,15089733919008555704326),(946,16644579356),(948,633901773896676373164203933900),(951,3579091736498750930966),(958,3383655),(966,193521630584849),(968,2150098845719558013830939430526982),(970,3456759802611396243640586916833859183545827332),(971,12618036868861837647879),(974,1540282755445891091),(976,15237506057473787895815),(979,9297978754048064987190),(982,33853833920188962826453008),(983,9298194926832661831741),(986,1080995317645107374),(989,959367885968556165),(990,7748415323678461416582051009650798),(995,828762948495523990),(996,9798992004),(997,631425893449098665299034153170),(1002,9076766459352336187455),(1009,869295895434543239),(1016,1261054628464893974),(1017,4686035998008270037021),(1024,2398346974700297912356),(1029,1130522268155822230),(1033,136349240836228),(1036,138552828133500),(1045,194069506760709),(1046,13245334262553636167702),(1050,141295700901952),(1051,12618036870511105556559),(1052,626473226892776360596723966005),(1056,3416421),(1060,3383639),(1062,2287643992258225815572),(1063,3136225745947647483926),(1064,3416445),(1067,563017030879158366),(1068,1148557008301646014),(1070,1261055728110739476),(1072,968380035106267314),(1073,11806488226453558583313),(1075,28317776302989068642130713966038496449290116964356),(1078,1396149973036736534),(1080,9445881522748330311893),(1081,186922815889428),(1083,3383679),(1092,13577312605488041173069),(1094,14563876948),(1095,1441214007528095761),(1098,16644841536),(1099,16643784768),(1101,14942245541958624911366),(1103,981902929958592674),(1105,59485184138905808780496886024922054700),(1106,572024230268117086),(1107,38387896287281850679541840),(1110,1736788),(1114,1711436585461653587),(1117,1148519072331514006),(1118,1490998),(1119,1148519072331612310),(1120,3416405),(1121,2892117),(1122,1867876),(1123,968378385771675814),(1125,3514721),(1126,436900845264011312),(1132,4538191810197216223254),(1133,3449173),(1135,37782916652445147639242774),(1138,1720444885033402430),(1139,38388006967746293205090369),(1141,15237582613718174720022),(1143,1835104),(1144,14352044306644888641580),(1146,4685968442362645954608),(1147,4686022494354267422768),(1148,13134644792563942072388),(1149,14093884491596093440062),(1155,38388006967746293205024816),(1156,1116976830227316788),(1158,16980549716),(1159,262470492037476332793191841836),(1161,20937633108370245921905885530626293826),(1162,123709488275639),(1163,391859900516638745),(1164,968383332164452484),(1166,9408695262688423854230),(1168,75566940623003356736667826),(1169,9335025395928627650708),(1171,3416373),(1172,15237582624166085443646),(1174,2793781),(1175,14563876950),(1179,117110270566547),(1182,7969952820925654171781),(1183,4686036006804967432272),(1184,3514709),(1187,69825498669118),(1188,950360688727212182),(1189,968375087236694163),(1196,3121509),(1197,9003002018649833971846),(1200,1445688469291941908),(1205,9445881522749001547998),(1208,1589817401732931613),(1211,4612122919273994035229),(1213,563017030140821564),(1214,1387141674270367780),(1215,1878069771338817572),(1217,15385147566807593812028),(1218,563009333559517271),(1219,139103053717710),(1220,1396149973036736550),(1223,3514711),(1224,1441220604597739537),(1226,27649646686),(1228,1531270608053510173),(1230,208915598630972),(1231,563017027993190429),(1232,2398355985748044693524),(1233,1531271707766464537),(1234,382851049981132820),(1235,4612235516959917588540),(1240,572025876515373085),(1241,14021056788617746677780),(1243,34156213151735781605679149),(1246,123622995615119366364012552),(1249,1711437685778686053),(1250,508966138030981168),(1251,9003002018649833971859),(1255,1884262),(1256,2398355979149095649300),(1257,382843353399738388),(1258,16913473660),(1262,7139670653093377691281150787502084),(1263,2398346971949840908296),(1265,153941627314198),(1266,123323420617485105863778370),(1270,1148555359906676919),(1271,1261037034399662085),(1272,140202162692279),(1273,75566940623001156706558099),(1275,1927609364018274324),(1277,1711436586065731685),(1278,1139529467276009605),(1279,77078282130749906077515828),(1282,4612122914325856165917),(1284,1531271707766267929),(1285,14093884496544566927454),(1286,562996686692458521),(1291,1117010917370028164),(1298,38388006967746293205008422),(1302,9408852906269715513494),(1303,1108007568621101203),(1305,4685765761687045447700),(1306,1612349146651205670),(1307,7748766889280406320438368174661726),(1312,38387564200851427920691238),(1315,14647012062339038109700),(1316,123314603042287727034376258),(1322,25703489630),(1323,1396149973036507155),(1325,633902378470248625024578281678),(1326,307041168527758110209454997532),(1327,140204712845505),(1328,1139531666433941652),(1337,136354408882380),(1338,1139547059596730551),(1339,14942159953224739758086),(1340,13208440776058035019846),(1341,14094708658021262041135),(1342,9408979023552426025150),(1344,193521630584909),(1345,122060287959175),(1347,14020097521898996146236),(1352,9408965508355497582782),(1353,9150557956290641444996),(1356,1148557009173881015),(1359,1108007568553975958),(1367,14094897809210108289103),(1371,972895727079120967),(1373,5111771402567281864138860839272596),(1378,972895731106373767),(1380,238045945315336),(1383,4612235513113841639501),(1384,886432171481282684980134993958),(1390,122408425186410819356295234),(1391,119688342092277903713206338),(1392,38386973864499874327928857),(1396,193520556679185),(1401,68727060570157),(1412,11437445232199360462895),(1418,1531279404347629573),(1420,14020088513050138124341),(1423,38388006967746293205024828),(1430,436900846740586518),(1438,508966138030858257),(1440,24763965520),(1444,4612122919274128310294),(1451,1148557007496159389),(1452,6896232216620433909786073026838532),(1454,125908847091925),(1460,1603340847884836900),(1461,53332421566486),(1464,1387141674270367764),(1465,9003002018649834406021),(1467,382843353668198422),(1468,67),(1469,1531270607113789465),(1478,9335178530960543547549),(1490,633902378359595187678180262094),(1492,115457101809195093984813111),(1493,139102651064525),(1494,118761685901447),(1496,1130525566757953671),(1500,11437553318590417354774),(1503,1153058410180829368),(1514,1441220604597878837),(1517,8523251547150365376678),(1518,2576128490155799620174094440783916),(1519,572025879401341022),(1540,13134590742771008118852),(1541,39881687938962269401209586782362058898),(1545,1657386790648406055),(1550,140204712927415),(1551,25692072022796618007199769),(1553,32038674285319895036256262),(1560,999917878961954963),(1566,119687567288493311217205314),(1569,14093884498193834369086),(1573,1315079681447600149),(1580,38387453493357689371549721),(1583,15089828501747556081668),(1586,14093884498193834369118),(1589,14905541226988472623148),(1602,14093884496544365289527),(1604,1148522920622260288),(1606,1148557008100139191),(1609,13134644792563807584292),(1617,9445881505702410117273),(1619,1711436585125814325),(1622,14905446628856040955950),(1624,1603338098971279396),(1630,1932095923027591238),(1631,11363649248705133297709),(1632,11806425149670295044143),(1642,136351724003460),(1643,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b3c46087870331 0x745df41978d8e 0x201440d85ad0c66 0x6a40c3850d104e) (w 0x5c16781971312 0xb64354831305ba 0x7fc307401d858e 0x1c1c36788771312)) (q (w 0xe44236842d0e22 0x740a6813d0726 0xc4c34480bf0126 0x7616382d90d52) (w 0x2b7c03d808909a1 0xea426c40898cda 0x1a54392814d0112 0x11bc20887111182))) (q (q (w 0x2fc099801d0b12 0x183a00ec68905b2 0xd742c481ff15be 0x2dec4cc89890306) (w 0x23043628877049a 0x74340867f124e 0x14c35486970626 0x3d407c822b148e)) (q (w 0x7616c82c7017e 0x8ac0e1892d1629 0x1e00e800680a7 0x162443b872f155d) (w 0x19fc34382d917ba 0x29c42789a506ba 0x14c00389d30fe2 0xd2a00ec0b90456)))) (q (q (q (w 0x1d0c104408982ae 0x25842fe40938f0a 0x248c56282fc827b 0x5361ff848f088a) (w 0x13ea01dc8110075 0x2b4201cc3b90072 0x28dc3de849d034a 0x60e2a5877d10ee)) (q (w 0x21dc47d8ab71251 0x65e0798bb8830f 0x40a0ccc1870db5 0x40e45f88bb047a) (w 0x67e187855711c9 0x1600280ad0e41 0x28b20d0c4a50f2d 0x6c008844b02b6))) (q (q (w 0x3b2008c859001a 0x72c085401b808e 0x1bd2076c149008e 0xd74604410b843a) (w 0x1bec29a85f682b7 0x21444d941a3933a 0x74c06541a59182 0x14ac2c940cb84e6)) (q (w 0x4a20d3c1cd066a 0x9d448e8a910f6a 0x4b20d3c5a5034e 0x2de4328889b01ea) (w 0x44c07084368353 0x341ff85c71756 0x278c1954113888a 0x171c54f8ba501e6))))) (q (q (q (q (w 0x4d41328365088a 0x189452d41358706 0x1104051808c8357 0x63418f83d10b56) (w 0x16d43128a7d12d6 0xffc2e385e505ea 0x69c13c408d801a 0x6aa051c00d0b8e)) (q (w 0x77c126408d811a 0xb3427f41a78496 0x1b94343865f0352 0xd0c33c80668357) (w 0x392033ca33061a 0x2ec418680f3093a 0x24643fd85d51016 0x256c0a689c7028e))) (q (q (w 0xffc27c844513fa 0x2a4a072c641001a 0x2eac5b98a7301c2 0x243400683ff088a) (w 0x63404e40e1902e 0x10f45d58b5d04ca 0x2761ff830301d6 0xc1c10d802b10cd)) (q (w 0xd24584897d0d9a 0x1b94367865f17aa 0x4f2015c22b05a2 0x2fc11580a7079e) (w 0x29e11580a701f2 0xdd2075c4c104c9 0x61a0a3c78b0e9e 0x57618686c502ba)))) (q (q (q (w 0x2dc48a806f0ff5 0x208a0d6c7b10f36 0x453c80410072 0x246444f882506ce) (w 0x249c128818f06f6 0x223c36d86dd0efa 0x16642d381730f16 0x10e421d85cb06da)) (q (w 0x1fec2e781231862 0xb3c0d6800b1466 0x12dc3d8879b016e 0x152c04b400b801a) (w 0x2dcc092809c8073 0xffc2228a61083a 0x10600685cf0b6a 0x20ca04bc3c10301))) (q (q (w 0xfdc4d2409d94be 0x2dc029801d000e 0x765ae8822800f 0x205c3bc80df0a5e) (w 0x292029ca0d0cbe 0x20444148429000e 0x3860708007813a 0x1ec407080410ff5)) (q (w 0x5409440418f36 0xc8c43082750b52 0x152c035849d0246 0x5542e780b7105e) (w 0x27440b879b1042 0x3843fd8041002b 0x20943d888210f36 0x14c5b840418a1e)))))) (q (q (q (q (q (w 0x72029c2dd016e 0x2044414842904d2 0x744f88832803b 0x14c3fd8825102e) (w 0x11b4338401d905e 0x784013814f00f6 0x93c34a83e107ce 0x124502805912ee)) (q (w 0x10441882dd003a 0x20bc40888290a1e 0x1e6c3d880b71042 0x106262808c803b) (w 0x157418881dd0141 0x1afc3be88770ea6 0x12626f854b0d72 0x21b2029c55d1145))) (q (q (w 0x1df4367874d067e 0xb6416380530e8a 0x8ac05b80490496 0x229a024c4df0a96) (w 0xf6c02484a10bba 0x41b580f3071a 0x227c54988230872 0x20cc263844509f2)) (q (w 0x20a421482610082 0xef441788251022 0x449e4041801a 0x10f421b8a170242) (w 0x1fec2e78445113e 0x11f44c3848b0082 0x600687b107fe 0x205c00380150ff5)))) (q (q (q (w 0x20843cd88250002 0x6287801d0f62 0x197c5b889f10ff5 0x14bc41980df0ef2) (w 0x209427c882304d2 0x2dc40888290852 0x14bc052400785ba 0x2dc432f877901be)) (q (w 0x1a00ac2dd016e 0x424a88310a1e 0x20843cd87b1003a 0x31a000c167105e) (w 0x30c000401d8992 0x44c03788328003 0x27ba020c79b016e 0x640538681003e))) (q (q (w 0x20c2024c0b7059e 0x12440b80150082 0x20bc3cd88111052 0x16d407288328083) (w 0x126404848f0226 0x329c3bc802b0301 0x208c02488310a5e 0x1e6c408882909f2)) (q (w 0xae0008809105e 0x1cbc41580f90355 0x1dc1f3878d04fa 0x20a4417862d017e) (w 0x1043d8802b102e 0x208400088090f36 0x29d400388308057 0x1e417879b0a1e))))) (q (q (q (q (w 0x7c388865f0e41 0x10b410d8215008a 0xf741a4812d0266 0x2a0426c86dd0d02) (w 0x1c40b89710032 0x204441482cf016e 0x20ca003c82f0f36 0x143c24e8661026a)) (q (w 0x1b9434388cb09a6 0x1ba43bc877707c2 0x208c168852f194e 0x53427c88310c86) (w 0x202441788111052 0x2b7426940199042 0x1b8c39781c71502 0x1e3200fc6850d0e))) (q (q (w 0x25403288c10e4a 0x199c32981070006 0x2f45ac4003808a 0x71c36e89271182) (w 0x4cc3f880450006 0x244a001c0bf003e 0x2a0426984d907ee 0x1a1c460872f0822)) (q (w 0x23045ac401f8d02 0x18b2020c7251056 0x11402080498f1a 0x10a400f87f10266) (w 0xc05f88111052 0x1c3d88019102e 0x10a4417802b0ff6 0x440488111052)))) (q (q (q (w 0x606188210f36 0x3418e4003912a 0x6600681ec800f 0xcba015c00d05c9) (w 0x3411a4041801a 0x1960068700808b 0x3c2037c00d0739 0x3412b407b801a)) (q (w 0x256006889e811b 0xae204ec00d0551 0x3419640a1801a 0x2f60068338814f) (w 0x32a063c00d0935 0x3406a40cb801a 0x307c0d68816801b 0xb3c3cd8001061a))) (q (q (w 0x35611580030f62 0x1fec06a80111065 0x112c00540118002 0x2e41780030002) (w 0x440058c1d1065 0xe12005c0c30002 0x54415880290756 0x1b743498343029e)) (q (w 0x13cc4fb821d042a 0x20bc579875d0026 0x4641882cf1052 0xc3d8800b0186) (w 0x40078817017e 0x5a400040038f36 0xe2aa80018006 0xb3c0ae86db00e1))))))) (q (q (q (q (q (q (w 0x2c22488328017 0x20940008451105e 0x83c09c81608017 0x444264861d029e) (w 0x179418285c70d26 0x444d088330d82 0x205c0628067046e 0x4214822b0016)) (q (w 0x1d34085400b859e 0x5ac3c5854b0306 0x40bc811708a2 0x132419b80a28023) (w 0x20bc0bc80111066 0x2c3fd8117104a 0x43d888210006 0x5bc00040038a1e))) (q (q (w 0x2001c0c30006 0x1ba000c00302c6 0x6641a34003975a 0x602f80008017) (w 0x24c2c4898f106d 0x46252836f005a 0x175c1b784ab0059 0x24c2c48cbc8027)) (q (w 0xa61b784ab005a 0x1fc3b186b9034d 0x3f410386c30626 0x6843b1824a80cf) (w 0x7f4285809b0d72 0x19c3fd831502aa 0x282c47d858b0bbe 0x208425288291022)))) (q (q (q (w 0x440e880902ea 0x192c0c9825080cf 0x1c5c0d0879d0ec6 0x12943c387810cbe) (w 0x2084408806700df 0x440e880902ea 0x1fc39881e480cf 0x1c626f80fd17ba)) (q (w 0x55403fc50b1329 0x129447d80710ff6 0x208400888291022 0x129452a880902ea) (w 0x19c40481751042 0x1bec35583950daa 0x208c00888291022 0x20240ba882109f2))) (q (q (w 0x2222008c001103a 0x2292033c3e10eae 0x1294417854b0bba 0x19c00881751042) (w 0x208425284f91046 0x152c3cd880902ea 0x440e850f104a 0x2682008c833105e)) (q (w 0x1b6c2c587a10ec6 0x152c10e888f11ee 0x12940b9882080e3 0x304c3b185f88127) (w 0x1c5c3a983e90f2e 0x1e043c1806f0cbe 0x24c47d8a410f0e 0x1c1463580710f16))))) (q (q (q (q (w 0x1bec35386b1072a 0x208c4db88291022 0x2074419854b09f2 0x12940d9406f8002) (w 0xb3c3d882ef00e3 0x20a440886b100de 0x20cc27c88230052 0xbe2014c001103a)) (q (w 0x1e2c037c21d07ca 0x13e441185310126 0x208403782208137 0x208c298809b00ce) (w 0x159c47a406f89f2 0x26dc26f821d0ea2 0x256c02182210a96 0x80c033882108aa))) (q (q (w 0xb3c3d8848f00e2 0xa4298806f0582 0x13e4411879b1052 0x2094419854b0812) (w 0x2434000881d0a1e 0x440e8831002e 0x3302014c011105e 0x1c9a033cc23061e)) (q (w 0xd6c300883908aa 0x2da4658848f0a5a 0xafc16782430f62 0x1bdc1b8822d00ce) (w 0x137c4db802d146a 0x210439f84f91046 0x1e1c3bf87810dca 0x12a41fd874b0406)))) (q (q (q (w 0x4419d80290bba 0x102448688250a96 0x20a441880170a1e 0x2074419882f0f36) (w 0x268c40b40118002 0x2b3c017809e8053 0x137c49f88f916d2 0x103427c88230a5e)) (q (w 0x12ac01485d71052 0x21dc46d871b18ca 0x440e876d0ee6 0xb64e180a48053) (w 0x440c0879b0052 0xb2014c82f1066 0xa43a5877f10a2 0x44000881d0302))) (q (q (w 0xc5a008c82f1066 0x109a014c0fd0456 0xf9c14a402d8b2e 0x1be16e86e900cf) (w 0x19fc16c86c50051 0x1ec405b885d0d76 0x20a4418840916ae 0x3f411588090c0a)) (q (w 0x1ec2014c001103a 0x20bc01480150382 0xc2200ac79b0022 0x12742a4852d00ce) (w 0x323454c88711042 0x20c441a840902ea 0xa64048605105e 0x20c401483250bc1)))))) (q (q (q (q (q (w 0x1bc3b240299012 0x1fec014852f1012 0x13e44118011002a 0x2024136882f0002) (w 0x9c29785b2802b 0x37c16f824f0346 0x1a5400b82dd02a2 0x10444a087770e22)) (q (w 0x1ec2013c3f5017e 0x1e343c5802702f6 0x20bc4148811106e 0x1c1c42488090302) (w 0x2fc20888c10e4a 0x5440b83f50f36 0x5644b8001103a 0x1aec13e830b0165))) (q (q (w 0x2b22013c22b109a 0x136459e872f0cc6 0x1d8c1ca8a490a62 0x2dac01380bb015a) (w 0x204410384f91046 0x143c412855b1052 0x20bc00a87fb01fa 0x9e000881d0f36)) (q (w 0x1e8437181fb0bf1 0x19fc34289270efa 0x1092014c12d0d02 0x1f243a1836b131e) (w 0x7dc021848f064e 0x2dc05687630f62 0x1ac401480a90176 0x20744148811072a)))) (q (q (q (w 0x243427c88230002 0x2d044444029881a 0x27b42a4802907c2 0x27cc411849d093e) (w 0x1034418890d0bca 0x172427e84f9031a 0x440e882f0ab6 0x1a1c32f812e8053)) (q (w 0xfec1fe872f03ee 0x10cc59684d30b22 0x1e741ba866280cf 0x21243a981310042) (w 0x1c8c39483710d0e 0xf84269876f0e5e 0x204401480670a62 0x20bc000881d1052))) (q (q (w 0xbc2014c4f91046 0x21043a684ed1112 0x1d1439e877d0d0e 0x10ac4f684610a92) (w 0x3ec07984df093a 0x28d2033c33701ee 0x233427481850ade 0x1bb43518cad06c2)) (q (w 0x7ec2768c5f0ca2 0x1b9434388410efa 0x134c39787250e46 0x20bc20688291022) (w 0x3ec27c882309be 0x1be000881d01ee 0xf840e7864d0611 0x19c03783a30a62))))) (q (q (q (q (w 0x204441885e50052 0x984000881d1052 0xa627c8823105e 0x197c3d080050109) (w 0x1de43b6877703fa 0x152458c873b134e 0xcdc30b86190baa 0x17244148811093a)) (q (w 0x6442978001103a 0x2d24168803f0326 0x16000881d05a2 0x1462f8a490dd1) (w 0xfc32189850326 0xa42f782d10a5e 0x20a440884f91046 0x2074266833b105e))) (q (q (w 0x1af400b40058002 0x9c0c08005102e 0x443cd8001103a 0x5a40bf4005802a) (w 0x2f422a8140804f 0xa62f28623090a 0xa441880fd004d 0x207400a87fb0f36)) (q (w 0x1441080110002 0x9c002813a804f 0x89411040278022 0x15441180a90a5e) (w 0x54008882f09f2 0x9c41880051042 0x5c15e8014800b 0x440e8005102e)))) (q (q (q (w 0xde402e40058186 0x562aa80048023 0x12a013c0c3105d 0x1da2014c30d0456) (w 0x123c06d829f005a 0x13e441180290f62 0x2044417864108b6 0xcec26680051052)) (q (w 0x102441984a5002a 0x207400b8831121a 0x242014c0c30002 0x191c36682490202) (w 0x16043c380870cbe 0xc3401482d11752 0x5400281270456 0x440e8833094a))) (q (q (w 0x56436586988053 0x9d44a4820502be 0x20c407780110bc2 0x1ec406887f31026) (w 0x22340b187bb026e 0x20a4408804d102e 0x440e8833094a 0x14087807502f2)) (q (w 0x13fa008c0290ff6 0x3fc4938033197e 0x1d5461e86b10dba 0xa6251849f0456) (w 0x328c4f685831815 0x9e411e823b0b4a 0x5f402785c9066e 0xb608781791176)))))))) (q (q (q (q (q (q (q (w 0xa2019c3a10e25 0x1b8c0c988cb1502 0xb3c11583491002 0x1ac4060813c807f) (w 0x127c167822b0052 0x1e540c040298946 0x92c0e180b10097 0x1b94367865f0686)) (q (w 0x86c0148a810e5e 0x20744148811007e 0xb3c3fd822b0002 0x19940254029802a) (w 0x21241a18cbf0386 0x1c8c37286cf0cbe 0x207441488110e5e 0x54167822b0002))) (q (q (w 0x208c3fd802909a6 0x1437c882f09f2 0x13fc2ed899e802b 0x52014c6b1121e) (w 0x1eec08140158186 0x44002810f02f2 0x1274016403f802a 0x5c00a801112ee)) (q (w 0x440e803f102e 0x600286f9000a 0x4410816f0009 0x47c3e4400180be) (w 0x40c08c87c8800b 0x200a008c103023e 0x5f413b401582ea 0xfe05388c6805b)))) (q (q (q (w 0x1f22025c4c701d5 0x2542638bad0236 0x108c23e898706d6 0x16d41ff844514c2) (w 0x6ec5c6404d9756 0x3f413e405d8002 0x76406b80b480cf 0xc1e3406f8002)) (q (w 0x41ff813f047e 0x4243813e8007 0x21635b821e80e3 0x2a045bd87090ea9) (w 0x3e4331882b004a 0x96096813301ea 0x1a1c371872f0ebd 0x2ba012c0250d0a))) (q (q (w 0x405a40878002 0x25600080cc8123 0x43204dc00101cd 0x40a1409f8002) (w 0x2b600083be8147 0x35a057c001019d 0x406e40b18002 0x2d600080e88167)) (q (w 0x65205bc00103b1 0x40a440bb8002 0x3060008152817f 0xbca062c0010335) (w 0x40dd40cd8002 0x34600081e2819f 0x79a06ac0011211 0x40c540d78002))))) (q (q (q (q (w 0x66000801881b7 0x7d2015c0010055 0x40fc40dd8002 0x116000804481bf) (w 0x8fa070c0010471 0x412240e58002 0x3a600089fe81cf 0x952075c00104a5)) (q (w 0x403d40f18002 0x3ce0008a5c80f7 0xaea046c0010119 0x412e40f58002) (w 0x3ee000825e81ef 0xa4a07fc001050d 0x414e41018002 0x276000809c8207))) (q (q (w 0xba2050c0010141 0x41a741078002 0x15e0008056821b 0xda2087c0010501) (w 0x41c041138002 0x46e00083888233 0x76a08fc0010735 0x406941218002)) (q (w 0x456000811481a7 0x55a092c0010531 0x406441298002 0x11e00080468193) (w 0x22202dc00100b5 0x407640898002 0x4be0008c4a81db 0x3200dc0010035)))) (q (q (q (w 0x4542a940018002 0x1b140cb8186801b 0x218c1104131861a 0x20c209ac1751012) (w 0x17c204413993aa 0x20c26c413b9032 0x20e33f87070e46 0x4042228a830f91)) (q (w 0x4042228002827b 0x2c4025813c8007 0x20c2025c04d1756 0xc02587b11362) (w 0x207440b87fb061a 0x43407a87c88007 0x2d43e4404d8182 0x6c06d80b18162))) (q (q (w 0x48c2e780c1008e 0x246064809081b7 0x13209ec0c1016a 0x9d40be80ef008a) (w 0x11c06280ed014e 0x36c0018808809b 0x602001c81d102e 0x5ac3c5821d0016)) (q (w 0x1e6c186811108a2 0x2e3fd80c3105e 0x208401380770c59 0x2ba203bc7fb061a) (w 0x17ec48786511056 0x18c03e40db8586 0x2dda031c30d15c2 0x36c48780f906ba)))))) (q (q (q (q (q (w 0x1ca03ec2d30586 0x1b8c46086831196 0x87a039c6dd0dbe 0x193c03e86b3004a) (w 0xb4c039834714f6 0x21dc52b80630586 0x2b8425380830d8a 0x251c03b87b119ae)) (q (w 0x2084186800b024e 0xc3fd88291046 0x2e40483eb16f2 0x2bc012c0b30f91) (w 0x45c2288075026e 0x29a031c01b008e 0x39413c87c9012a 0x11c2e780c50246))) (q (q (w 0x18c3cd40778036 0x173c06287d480c7 0x2b74045808480fb 0x1dfc1d48345033e) (w 0x69402c897b0dba 0x20c413485d705ae 0x13c0ea80ed104a 0x48c13c8113014e)) (q (w 0x1ec466b807d15c2 0x18c093804700ee 0x202440888231042 0x2c06285cf05ce) (w 0xe40e83eb0006 0x3340a586370111 0x2d406480a28017 0x21a02cc10d0f92)))) (q (q (q (w 0x1c02d85410cfa 0x2fc09486370016 0x232c3c64007819a 0x5c44fd878b0eee) (w 0x20c42eb8823004e 0x2e00183eb1042 0x23a031c1670005 0x1cbc39285510d0e)) (q (w 0x1e6c41484d300d6 0x1ae1f5882302da 0x2a0456f86eb012d 0x1c1c460877d0e4a) (w 0x129c41188291022 0x1df404b408387d6 0xd041f588230e46 0x2dec1ae8adf0dd6))) (q (q (w 0x1e6c41488110106 0x1ac253882302da 0x12c40b8cd707d6 0x20744108007105e) (w 0x1ec4001800b02da 0x1e6a001c05f00c6 0x5f43e34007824a 0x11c082400b808e)) (q (w 0x3bc02280588097 0x2f6a031c04702fa 0xa0a035c825014e 0x23ec3c187530216) (w 0x60418684a50a96 0xc06c879b1012 0x14a41d88c588107 0x36400184a501fa))))) (q (q (q (q (w 0x20e4048083061a 0x1ac02384a500fd 0x11c418806301da 0x20c3fd80c501b2) (w 0xc00b88170006 0x2942978bde80d7 0xc252806b00ff 0xca2035c05f01b2)) (q (w 0x1f8a041c1810a96 0x16404187fb00c6 0xc3cd8831019a 0x1ac094816d01b2) (w 0x14bc42b406380be 0x36400184a5014a 0x18e02f80630bae 0x18c00180171159))) (q (q (w 0x18c252807e80c7 0x23bc02f800301b2 0x2a031c16f0007 0x4f40468937000a) (w 0x13c4904005818a 0x101c08e894b013a 0x6c07680f50f92 0x2fc06285cf008e)) (q (w 0x5f4022401b87d6 0x314076801b007e 0xae01580588037 0x1e6a01fc0b100c9) (w 0x5a4001404580c6 0x4f466a804c80c7 0x27c05687b0809b 0x19606082bf05ae)))) (q (q (q (w 0x1f2406f814501fd 0x4f406080590162 0x26c0648cd480d7 0x12c06981070146) (w 0x33541f8809080ff 0x34c00c800b02fa 0x1fe062804b00fe 0x20e06c81350005)) (q (w 0x1b6c43b80810261 0x112c18680d90106 0x2063fd81810006 0x1ec200dc1390036) (w 0x1f44d382d700ee 0x208c29785d7008e 0x20400d83eb01b2 0x3600689d48037))) (q (q (w 0x6e01e805f0035 0xf632786970175 0x6c03bc8950005 0xc00d8015001a) (w 0x1f61f588c4801b 0x14a040c05f1011 0x1d4c1e1840b0622 0x1dd43be88770e36)) (q (w 0x270c49f876d0ee6 0x137c2a5805f1052 0x273a029c0d900fa 0x17c3fd80530a1e) (w 0x17c070400d801a 0x3400d82610102 0xc00d8014801b 0x454003400d801a))))))) (q (q (q (q (q (q (w 0x1c0f8806c800f 0x24c3c540158006 0x274433f821d11d6 0x20b42ae8791025a) (w 0x1f45bc854b09be 0x1ec407e830d1052 0x3642b5833b0236 0x1fec01f80430c0a)) (q (w 0xdc1f58003001a 0x143c412801b8a96 0x3408a87fb01fa 0x36201bc01501b2) (w 0x343fd80fd0036 0xdc0f8850f104a 0x192200ac003002a 0x23e42758705005e))) (q (q (w 0x1b3c42083e90466 0x1e1c3bf821d159e 0xc3464289070072 0x14bc2eb8003099a) (w 0xdc426f854b0026 0x6e00680d911ce 0x4e403e8b79117a 0x5bc3cc4037802a)) (q (w 0x11401b80030a1a 0x1ec416b89a6806f 0xe63fd830d00c6 0x4e429785d7022a) (w 0xfe03e80d9002a 0x4e429785d70071 0xe603e80d9002a 0xafc6498959150d)))) (q (q (q (w 0x4641ad809f031e 0x2b4038841f0b52 0x115c06080d9090e 0x1ebc46f40458006) (w 0x3418680fd0036 0x14e06c81390a5e 0x62447382b3163d 0x1e9c3fc87f7144a)) (q (w 0xe4286804500a6 0x5409c8037007e 0x1f45bc800d01b2 0x4e400d8180802b) (w 0x10a420487fb1046 0xfac00a8b79001a 0x5602f807700be 0x5406280470099))) (q (q (w 0x3400b88170272 0x12c1828b1e8037 0x3354287806b104a 0x36419d8065000a) (w 0x4f400d85ef1046 0xfac00a8047018a 0x60008058800b 0x3354025800b0055)) (q (w 0x4f400288090646 0x1600a8047018a 0x7543bf82150131 0x310c58f89071012) (w 0x1fc1828323014e 0x4c03685230f62 0x175c40888290006 0x208c06c801b0a5e))))) (q (q (q (q (w 0x205c1fa8015008e 0x6041f5800d000a 0x464081400380be 0x116c09b81090192) (w 0x103406a812500ea 0x28bc01240058f36 0x24bc01a8075026e 0x20cc2e384c90222)) (q (w 0x1e6c09d8017024a 0x160018005102e 0x261c13284c30141 0x14fc31080f1018e) (w 0x207407588308017 0x20ba006c0031066 0x2074419807b0092 0x15bc27840138006))) (q (q (w 0x13fc1558347148e 0x1bbc0f2836301e6 0x1a9c37d85fd137a 0x56c2ae86b1072a) (w 0xabc079401589be 0x1c94420872303ca 0x20bc447862c8037 0x96001883300f6)) (q (w 0x1a1c00d83f70029 0x1cbc39286cf1082 0x205c4148b790026 0xa9441087b1004a) (w 0x20bc3fd855d09fa 0x20c4002800d00f6 0x29426f881d1066 0xf1403c40158006)))) (q (q (q (w 0xf7424885010c02 0xcec00a83bd0a9a 0xa9441080d109be 0x29403d882f09fa) (w 0x1ec4067881d1066 0x4a00ac0031062 0x1ec400a87431196 0x1ec27e82a51042)) (q (w 0xc40e88331062 0x2c540118030802b 0x4cc07c81a906be 0x2e4034801f025a) (w 0x1fec4148b79002a 0x13f41528821102e 0x14006807b105e 0x20744198831014a))) (q (q (w 0x4c3d840158006 0x5437180731196 0x13f403d82a51042 0x20cc4148005014a) (w 0x3440b881d1062 0x2c419400d8006 0x2e00184290812 0x1743c5852d1679)) (q (w 0x20cc2f287b102ca 0x2c41784290812 0x4e001800d1062 0x1d5453b83e100cd) (w 0x2ac4ee401580d2 0x232c09680211502 0x5436f86e30d06 0x156c103801316d6)))))) (q (q (q (q (q (w 0x20bc07e882916f2 0x143fd88310016 0x2f43e54005801a 0x14410848508aa) (w 0x10a420488330016 0xc1f58831001a 0x5dc08f8146800b 0xa0a005c52f0242)) (q (w 0x17dc3ba875306ea 0x14bc00587b105ae 0x30c41780a5000a 0x1e6c0ce879b000e) (w 0x2e1e380fa800f 0x108455d80b70569 0x10fc06080b10f92 0xffc1c1800b001b))) (q (q (w 0x17bc00784450202 0xc419881d0b8e 0x14bc59e862c8017 0x6cc0528005004e) (w 0x30c01d882e801f 0x6340058817001e 0x1c093800509fa 0xca005c3eb0006)) (q (w 0x152009c4a306de 0x88200ac0ad0186 0x6e061882f0802 0x1c9413e812f12fd) (w 0x1a5c29c8ae907c6 0xc2c16a88f1121e 0x128c1ef8544803f 0x277c0f489828043)))) (q (q (q (w 0x264410c86e70dba 0x38c48786fb0a76 0x84c010830b003e 0x8c4316801f81fa) (w 0x2de400a882116d6 0x20cc4148005014a 0x2c3fd800701fa 0x267a00ac003081a)) (q (w 0x1ba2010c2d711b2 0xb5c01487030a76 0x13bc0eb87ac8047 0x1dcc372871b0692) (w 0x1ba42fb83a50ef2 0x8e16b80230a72 0x8c0308af30051 0x8c400f80210616))) (q (q (w 0x3f426f801316d6 0x6c410401385ae 0x103400a87b10026 0x20a400280a516f2) (w 0x1600587fb000e 0x205c48b800f0f61 0x2c3fd8007000a 0x1f2407489f2800b)) (q (w 0x31419a802c800f 0x1a005c5c9008e 0x1e2e480c10162 0x10402d80cb01ad) (w 0x3bc13d827700a2 0x30409e808d000e 0x2c2e48047018a 0x34c00c80a2800f))))) (q (q (q (q (w 0x11c07b881c801f 0x4e00180051066 0x1e6c00180dd1065 0x11c0084015800a) (w 0x4600180051066 0x208c2fb852f004d 0x1ddc00b82d707d6 0x3c3d88a091282)) (q (w 0x2c00880090192 0x20cc0038817008e 0xcec27e818d000a 0xfac00180150026) (w 0x14406540058302 0x30403780870f92 0x12004c047018a 0xc419400580be))) (q (q (w 0x143c0c6800c8017 0x7422285c70202 0x133400583ff01d6 0x39c1b9400d87d6) (w 0x20d441880cd076e 0x1440481290016 0x702001c00307d6 0x43c095400f800a)) (q (w 0x27143228687042e 0x292402180a90e5e 0x1a7402c80a313ca 0x2ec01e82bf0d2e) (w 0xb7c2fb802f031e 0x2144147897f0596 0x2022008c52f130a 0x1c92009c0050682)))) (q (q (q (w 0x3c3d880130022 0x3440e80fd0006 0x119c40487fb0252 0x3642b588291046) (w 0xfac5bc8817000a 0xe002880904da 0x9ec644805b0011 0x1724002804f17b6)) (q (w 0x2602380c5027a 0x63400380570001 0xc02385c90012 0x61f5800b102e) (w 0x144048a5f1061 0x22d420840038016 0x335c27288c110a2 0xc061882f001e))) (q (q (w 0x208440481271046 0xfac000800508ce 0x21cc46180128007 0x30c417816719ae) (w 0x20244108003103a 0x40028467024e 0x2f8005112a 0x0)) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2720664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4066,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),(R u121 Z2096 121),Z3209⟩,⟨(R u79 Z343 79),Z1421,Z2365,Z3433⟩,⟨Z532,Z1547,(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨(R u80 Z822 80),Z1809,Z2889,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1214,Z2166,Z3292⟩,⟨(R u65 Z443 65),Z1438,Z2385,Z3501⟩,⟨(R u79 Z556 79),Z1584,(R u37 (R u21 Z2719 21) 37),Z3756⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3942⟩⟩,⟨⟨Z87,Z1288,Z2222,Z3315⟩,⟨Z476,Z1501,(R u79 Z2421 79),Z3569⟩,⟨(R u79 Z647 79),(R (R Z1628 u28 28) u64 64),Z2794,Z3789⟩,⟨(R u116 Z1019 116),(R u37 Z1960 37),(R u121 Z3028 121),Z3992⟩⟩,⟨⟨Z146,Z1341,(R u100 Z2267 100),Z3341⟩,⟨Z501,Z1524,Z2537,Z3617⟩,⟨(R u79 Z776 79),(R Z1734 u36 36),Z2840,Z3854⟩,⟨(R u21 Z1082 21),Z2025,(R u57 Z3124 57),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z366,Z1425,Z2369,Z3445⟩,⟨(R u79 Z539 79),Z1557,Z2646,Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),(R u116 (R u100 Z1858 100) 116),(R u57 Z2924 57),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1235,Z2170,Z3296⟩,⟨Z459,Z1443,Z2394,Z3521⟩,⟨(R (R Z586 u16 16) u28 28),Z1588,(R u101 (R u85 Z2745 85) 101),Z3761⟩,⟨Z954,(R u37 Z1909 37),(R u121 Z2944 121),Z3946⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1310 u28 28) u58 58),Z2253,Z3319⟩,⟨Z480,Z1507,(R u79 Z2427 79),Z3575⟩,⟨(R Z669 u69 69),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2806,Z3823⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),(R u121 Z3038 121),(R Z4012 u60 60)⟩⟩,⟨⟨Z175,(R (R Z1365 u28 28) u59 59),Z2276,Z3359⟩,⟨Z505,Z1532,(R (R Z2562 u52 52) u58 58),Z3632⟩,⟨(R u80 (R u79 Z807 79) 80),(R u100 Z1752 100),Z2855,Z3870⟩,⟨(R u85 Z1104 85),(R Z2033 u36 36),(R u121 Z3138 121),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4097 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3247⟩,⟨(R u1 Z408 1),Z1430,Z2375,Z3454⟩,⟨(R u79 Z545 79),Z1566,(R u116 (R u100 Z2687 100) 116),Z3715⟩,⟨Z901,(R u37 Z1875 37),(R u57 Z2928 57),Z3923⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4165 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),Z3302⟩,⟨Z465,(R u21 Z1461 21),Z2411,Z3543⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u79 Z1595 79),Z2765,Z3775⟩,⟨Z967,(R u101 Z1934 101),(R u121 Z2976 121),(R Z3958 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1314 u28 28) u58 58),(R u100 Z2258 100),Z3325⟩,⟨Z489,Z1513,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3602⟩,⟨(R (R Z697 u16 16) u46 46),(R u37 (R u1 Z1677 1) 37),Z2814,Z3828⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),Z3097,(R Z4019 u20 20)⟩⟩,⟨⟨(R u100 Z182 100),Z1381,(R u101 Z2304 101),Z3380⟩,⟨Z511,Z1538,(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨(R u80 (R u79 Z811 79) 80),Z1785,Z2869,Z3875⟩,⟨(R u85 Z1111 85),(R u100 Z2054 100),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,Z2148,Z3261⟩,⟨(R u65 Z434 65),Z1434,Z2380,Z3489⟩,⟨(R u79 Z550 79),(R Z1579 u15 15),(R u116 (R u100 Z2693 100) 116),Z3721⟩,⟨Z920,(R u101 Z1890 101),(R u121 Z2933 121),Z3933⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2218,Z3306⟩,⟨Z472,(R u85 Z1487 85),Z2416,Z3563⟩,⟨Z618,(R u79 Z1599 79),Z2770,Z3783⟩,⟨Z979,(R u101 Z1941 101),(R u121 Z2980 121),(R Z3982 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1337,(R u100 Z2263 100),Z3331⟩,⟨Z497,Z1517,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3613⟩,⟨(R u80 (R u79 Z753 79) 80),(R u101 (R u65 Z1704 65) 101),Z2826,Z3832⟩,⟨(R u21 Z1078 21),Z2009,(R u57 Z3111 57),(R Z4024 u20 20)⟩⟩,⟨⟨Z262,Z1390,Z2356,Z3424⟩,⟨Z520,Z1543,Z2586,Z3663⟩,⟨(R u80 Z816 80),(R u100 Z1798 100),(R Z2883 u64 64),Z3879⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),Z3205,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1154,(R u121 Z2100 121),Z3210⟩,⟨(R u79 Z344 79),Z1422,Z2366,Z3434⟩,⟨(R Z533 u15 15),Z1550,(R (R Z2616 u52 52) u59 59),Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R u116 Z2890 116),Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4145 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1215,Z2167,Z3293⟩,⟨(R u65 Z446 65),Z1439,Z2387,Z3505⟩,⟨(R u79 Z557 79),(R u79 Z1585 79),(R u37 (R u21 Z2720 21) 37),Z3758⟩,⟨Z932,Z1905,(R u121 Z2940 121),(R Z3943 u20 20)⟩⟩,⟨⟨Z88,Z1293,Z2250,Z3316⟩,⟨Z477,Z1503,(R u79 Z2424 79),Z3570⟩,⟨(R u79 Z648 79),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2797,Z3791⟩,⟨(R u116 Z1030 116),(R u37 Z1961 37),(R u121 Z3029 121),Z4004⟩⟩,⟨⟨Z152,Z1358,Z2268,Z3351⟩,⟨Z502,Z1525,Z2541,Z3618⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1735 u36 36),Z2841,Z3861⟩,⟨(R u21 Z1083 21),Z2026,Z3129,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2112,(R (R Z3234 u59 59) u64 64)⟩,⟨Z369,Z1427,Z2372,Z3446⟩,⟨Z541,Z1558,(R u116 Z2680 116),Z3710⟩,⟨(R u85 (R u65 Z873 65) 85),(R u116 (R u100 Z1860 100) 116),(R u57 Z2925 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4157 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1239 57),Z2188,Z3297⟩,⟨Z460,(R u21 Z1449 21),Z2399,Z3522⟩,⟨(R (R Z587 u16 16) u44 44),(R u79 Z1589 79),(R u101 (R u85 Z2746 85) 101),Z3762⟩,⟨Z956,(R u37 Z1912 37),(R u121 Z2945 121),Z3950⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1311 u28 28) u58 58),(R u100 Z2254 100),Z3321⟩,⟨Z481,Z1510,(R u79 Z2428 79),Z3577⟩,⟨Z671,Z1654,Z2811,Z3825⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u121 Z3039 121),Z4016⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1366 u28 28) u59 59),(R u37 Z2287 37),Z3372⟩,⟨Z506,Z1533,(R (R Z2563 u52 52) u58 58),Z3635⟩,⟨(R u80 (R u79 Z808 79) 80),(R u100 Z1753 100),Z2859,Z3871⟩,⟨(R u85 Z1106 85),(R Z2034 u36 36),(R u121 Z3143 121),(R Z4033 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1190,(R (R Z2141 u44 44) u58 58),Z3258⟩,⟨(R u1 Z417 1),Z1431,Z2377,Z3456⟩,⟨Z546,Z1571,(R u116 (R u100 Z2689 100) 116),Z3716⟩,⟨Z903,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4166 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),Z3303⟩,⟨Z469,(R u21 Z1467 21),Z2413,Z3545⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u79 Z1596 79),Z2766,Z3776⟩,⟨Z968,(R u101 Z1936 101),(R u121 Z2977 121),Z3959⟩⟩,⟨⟨(R u65 Z118 65),Z1326,Z2259,Z3326⟩,⟨Z491,Z1514,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3604⟩,⟨(R u80 Z698 80),(R u101 (R u65 Z1692 65) 101),Z2815,Z3829⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z3101,(R Z4020 u20 20)⟩⟩,⟨⟨(R u100 Z183 100),Z1384,(R u101 Z2310 101),Z3410⟩,⟨Z512,Z1539,(R u116 Z2579 116),Z3649⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1787 u36 36),Z2875,Z3876⟩,⟨(R u85 Z1112 85),Z2064,(R (R Z3180 u58 58) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4126,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1197,Z2161,Z3262⟩,⟨(R u65 Z437 65),Z1435,Z2381,Z3491⟩,⟨(R u79 Z551 79),Z1580,(R u116 Z2695 116),Z3722⟩,⟨Z923,(R u101 Z1891 101),(R u121 Z2934 121),(R Z3937 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1274 121),Z2219,Z3307⟩,⟨Z473,(R u85 Z1493 85),(R u79 Z2417 79),Z3564⟩,⟨(R (R Z642 u5 5) u15 15),Z1606,Z2771,Z3784⟩,⟨Z980,Z1957,(R u121 Z2981 121),Z3984⟩⟩,⟨⟨(R u65 Z130 65),Z1338,(R u100 Z2264 100),Z3333⟩,⟨Z498,Z1518,Z2464,Z3614⟩,⟨(R u80 (R u79 Z756 79) 80),Z1712,Z2830,Z3833⟩,⟨(R u21 Z1079 21),Z2011,(R u57 Z3112 57),(R Z4025 u20 20)⟩⟩,⟨⟨(R Z270 u5 5),Z1391,Z2358,Z3427⟩,⟨Z521,Z1544,Z2592,Z3665⟩,⟨(R u80 Z817 80),(R u100 Z1799 100),(R (R Z2884 u52 52) u64 64),Z3880⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z3206,(R Z4062 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4072,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3211⟩,⟨(R Z349 u69 69),Z1423,Z2367,Z3437⟩,⟨(R Z534 u15 15),Z1553,(R (R Z2618 u52 52) u59 59),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),(R u116 (R u100 Z1850 100) 116),(R u116 Z2896 116),Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4151 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1221,Z2168,Z3294⟩,⟨(R u65 Z447 65),Z1440,Z2388,Z3517⟩,⟨Z558,Z1586,(R u101 (R u85 Z2736 85) 101),Z3759⟩,⟨Z936,(R u37 Z1906 37),(R u121 Z2941 121),Z3944⟩⟩,⟨⟨(R u1 Z90 1),Z1305,(R u100 Z2251 100),Z3317⟩,⟨Z478,Z1504,Z2425,Z3572⟩,⟨(R u79 Z656 79),(R (R Z1630 u16 16) u64 64),Z2801,Z3792⟩,⟨Z1036,(R u37 Z1969 37),(R u121 Z3036 121),Z4008⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1363 u28 28) u59 59),(R u100 Z2269 100),Z3352⟩,⟨Z503,Z1527,Z2551,Z3619⟩,⟨(R u80 (R u79 Z805 79) 80),(R u100 Z1749 100),Z2849,Z3866⟩,⟨(R u21 Z1085 21),Z2027,(R u121 Z3132 121),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨Z372,Z1428,Z2373,Z3451⟩,⟨(R u79 Z543 79),Z1560,(R u116 (R u100 Z2681 100) 116),Z3712⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1866 100),(R u57 Z2926 57),Z3918⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),Z3299⟩,⟨Z462,(R u21 Z1452 21),(R Z2408 u15 15),Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u79 Z1591 79),Z2753,Z3763⟩,⟨(R Z957 u20 20),(R u37 Z1915 37),(R u121 Z2973 121),Z3952⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1312 u28 28) u58 58),Z2255,Z3322⟩,⟨Z484,Z1511,Z2435,Z3578⟩,⟨(R (R Z693 u16 16) u46 46),(R u37 (R u1 Z1666 1) 37),Z2812,Z3826⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z3040 121),(R Z4017 u20 20)⟩⟩,⟨⟨(R u100 Z177 100),(R Z1367 u59 59),(R u37 Z2291 37),Z3375⟩,⟨Z507,Z1536,(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨(R u80 (R u79 Z809 79) 80),Z1765,Z2862,Z3873⟩,⟨(R u85 Z1107 85),(R u100 Z2042 100),(R u121 Z3144 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1191,(R (R Z2142 u46 46) u58 58),Z3259⟩,⟨(R u1 Z421 1),Z1432,Z2378,Z3458⟩,⟨Z547,(R Z1574 u15 15),(R u116 (R u100 Z2690 100) 116),Z3718⟩,⟨(R Z904 u20 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1265 121),Z2211,Z3304⟩,⟨Z470,(R u85 Z1475 85),Z2414,Z3546⟩,⟨(R u80 Z603 80),Z1597,Z2767,Z3778⟩,⟨Z970,(R u101 Z1937 101),(R u121 Z2978 121),Z3960⟩⟩,⟨⟨(R u65 Z126 65),Z1335,(R u100 Z2260 100),Z3327⟩,⟨Z492,Z1515,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3610⟩,⟨(R u80 Z710 80),(R u101 (R u65 Z1698 65) 101),Z2823,Z3830⟩,⟨Z1076,(R u101 Z1999 101),Z3105,(R Z4021 u20 20)⟩⟩,⟨⟨(R u100 Z187 100),Z1388,(R u101 Z2316 101),Z3412⟩,⟨Z515,Z1541,(R u116 Z2580 116),Z3651⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z1788 u36 36),(R (R Z2880 u52 52) u64 64),Z3877⟩,⟨Z1129,(R u57 Z2067 57),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4130 u60 60),Z35,Z35⟩,Z1202,Z2164,Z3263⟩,⟨(R u65 Z440 65),Z1436,Z2382,Z3496⟩,⟨Z554,(R u79 Z1582 79),(R u37 (R u21 Z2710 21) 37),Z3724⟩,⟨Z924,(R u101 Z1894 101),(R u121 Z2935 121),Z3938⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1277 121),Z2220,Z3312⟩,⟨Z474,Z1496,(R u79 Z2418 79),Z3566⟩,⟨(R (R Z644 u5 5) u15 15),Z1608,Z2776,Z3786⟩,⟨Z985,Z1958,(R u121 Z2982 121),Z3986⟩⟩,⟨⟨Z139,Z1339,Z2265,Z3337⟩,⟨Z499,Z1519,Z2482,Z3615⟩,⟨(R u80 (R u79 Z757 79) 80),Z1729,Z2832,Z3835⟩,⟨(R u21 Z1080 21),Z2019,(R u57 Z3117 57),(R Z4026 u20 20)⟩⟩,⟨⟨Z290,Z1392,Z2361,Z3428⟩,⟨Z522,Z1545,Z2594,Z3666⟩,⟨(R u80 Z818 80),(R u100 Z1800 100),(R (R Z2885 u52 52) u64 64),Z3881⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),Z3207,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨Z365,Z1424,Z2368,Z3439⟩,⟨(R Z538 u15 15),Z1554,(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),(R u116 (R u100 Z1852 100) 116),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4152,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1226,Z2169,Z3295⟩,⟨Z455,Z1441,Z2390,Z3519⟩,⟨Z565,(R u79 Z1587 79),(R u101 (R u85 Z2742 85) 101),Z3760⟩,⟨Z953,(R u37 Z1908 37),(R u121 Z2942 121),Z3945⟩⟩,⟨⟨(R u1 Z91 1),(R Z1309 u28 28),Z2252,Z3318⟩,⟨Z479,Z1506,(R u79 Z2426 79),Z3574⟩,⟨(R u79 Z657 79),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2802,Z3816⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),(R u121 Z3037 121),(R Z4011 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1364 u28 28) u59 59),Z2272,Z3357⟩,⟨Z504,Z1530,Z2560,Z3620⟩,⟨(R u80 (R u79 Z806 79) 80),(R u100 Z1751 100),Z2850,Z3868⟩,⟨(R u21 Z1086 21),Z2031,(R u121 Z3137 121),(R (R Z4031 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3237 u59 59)⟩,⟨Z402,Z1429,Z2374,Z3452⟩,⟨(R u79 Z544 79),Z1562,(R u116 (R u100 Z2683 100) 116),Z3713⟩,⟨Z883,(R u37 Z1873 37),(R u57 Z2927 57),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),Z3301⟩,⟨Z463,(R u21 Z1456 21),Z2409,Z3525⟩,⟨(R (R Z589 u28 28) u44 44),Z1592,Z2764,Z3764⟩,⟨(R Z960 u20 20),(R u101 Z1933 101),(R u121 Z2975 121),Z3954⟩⟩,⟨⟨(R u1 Z104 1),(R Z1313 u58 58),(R u100 Z2257 100),Z3323⟩,⟨Z488,Z1512,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3579⟩,⟨(R (R Z694 u16 16) u46 46),(R u37 (R u1 Z1672 1) 37),Z2813,Z3827⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z3041 121),(R Z4018 u20 20)⟩⟩,⟨⟨(R u100 Z180 100),Z1373,(R u37 Z2296 37),Z3378⟩,⟨Z508,Z1537,(R Z2566 u58 58),Z3644⟩,⟨(R u80 (R u79 Z810 79) 80),Z1782,Z2863,Z3874⟩,⟨(R u85 Z1109 85),(R u100 Z2048 100),Z3158,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4121 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3260⟩,⟨Z429,Z1433,Z2379,Z3488⟩,⟨Z548,(R Z1577 u15 15),(R u116 (R u100 Z2692 100) 116),Z3719⟩,⟨(R Z906 u20 20),(R u101 Z1889 101),(R u121 Z2931 121),Z3931⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),Z2217,Z3305⟩,⟨Z471,(R u85 Z1478 85),(R u79 Z2415 79),Z3550⟩,⟨Z615,(R u79 Z1598 79),Z2768,Z3780⟩,⟨Z971,(R u101 Z1939 101),(R u121 Z2979 121),(R Z3981 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1336,Z2261,Z3328⟩,⟨Z495,Z1516,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3612⟩,⟨(R u80 (R u79 Z751 79) 80),(R u101 (R u65 Z1703 65) 101),Z2824,Z3831⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u57 Z3106 57),(R Z4023 u20 20)⟩⟩,⟨⟨Z258,Z1389,Z2325,Z3417⟩,⟨Z516,Z1542,(R u116 Z2583 116),Z3661⟩,⟨(R u80 Z814 80),(R u100 Z1796 100),(R (R Z2881 u52 52) u64 64),Z3878⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1205 u20 20),Z2165,Z3291⟩,⟨(R u65 Z441 65),Z1437,Z2383,Z3500⟩,⟨(R u79 Z555 79),Z1583,(R u37 (R u21 Z2716 21) 37),Z3752⟩,⟨Z926,(R u101 Z1895 101),(R u121 Z2937 121),Z3939⟩⟩,⟨⟨(R u65 Z71 65),Z1282,Z2221,Z3314⟩,⟨Z475,Z1500,Z2420,Z3568⟩,⟨(R u79 Z645 79),(R (R Z1627 u16 16) u28 28),Z2793,Z3787⟩,⟨Z988,(R u37 Z1959 37),(R u121 Z3026 121),Z3988⟩⟩,⟨⟨Z141,Z1340,(R u100 Z2266 100),Z3339⟩,⟨Z500,Z1520,(R u57 Z2490 57),Z3616⟩,⟨(R u80 (R u79 Z760 79) 80),Z1732,Z2837,Z3841⟩,⟨(R u21 Z1081 21),Z2020,(R u57 Z3118 57),(R Z4027 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),Z1393,Z2362,Z3432⟩,⟨Z528,Z1546,Z2613,Z3668⟩,⟨(R u80 Z821 80),Z1808,(R u116 Z2886 116),Z3882⟩,⟨(R u21 Z1142 21),(R u121 Z2093 121),Z3208,Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
