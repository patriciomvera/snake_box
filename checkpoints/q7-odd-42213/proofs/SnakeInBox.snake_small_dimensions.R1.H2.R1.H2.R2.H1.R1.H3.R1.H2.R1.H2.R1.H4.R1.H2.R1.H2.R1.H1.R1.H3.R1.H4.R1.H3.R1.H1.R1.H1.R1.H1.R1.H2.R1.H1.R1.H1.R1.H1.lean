import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2380030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 1712209) (lf 8892402629997261095088)) (node (lf 110512261243017) (lf 3288703017) (lf 14967070931) (lf 3482023)) (node (lf 117108257235077) (lf 103916399665309) (lf 1585320401457348688) (lf 3162443)) (node (lf 121508719763613) (lf 7896134315035445444742) (lf 136905372803241) (lf 10940022812))) (node (node (lf 4630683653) (lf 101716705222821) (lf 123709085556937) (lf 843863)) (node (lf 96217938927759) (lf 12148170899) (lf 68725718556749) (lf 3490073)) (node (lf 30238650327059) (lf 4228309023) (lf 59930162274341) (lf 3211615)) (node (lf 122606352326811) (lf 128106595131529) (lf 110016824881924623630434348) (lf 1335350))) (node (node (lf 10134560903) (lf 1925307) (lf 14698602707) (lf 1711436585126035516)) (node (lf 10134659219) (lf 101716973625493) (lf 139103053717709) (lf 3195179)) (node (lf 153933305790472) (lf 1614019) (lf 128108608413863) (lf 3244397)) (node (lf 123705863938193) (lf 6241787981) (lf 69826572574799) (lf 138550545711156))) (node (node (lf 22541666230281) (lf 1433647) (lf 120960574849172) (lf 141304224686305)) (node (lf 29138736029701) (lf 1414164371881811994) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 10404224882845128286226) (lf 117111747289221) (lf 132506789404901) (lf 3391869)) (node (lf 88253503491431971867082756) (lf 7449747535) (lf 62129722695761) (lf 16107044931)))) (node (node (node (node (lf 1204357) (lf 15301853284) (lf 1204357) (lf 1204357)) (lf 783718705347707014) (lf 53331750395977) (lf 2056403)) (node (lf 9887797121271134814221) (lf 62125695639569) (lf 16846119067) (lf 3326221)) (node (lf 117110136348821) (lf 139100905971885) (lf 141302345490641) (lf 3293515)) (node (lf 8117414157133615939732) (lf 57729796874249) (lf 909419) (lf 13087506460))) (node (node (lf 13221568645) (lf 8560081976655523119240) (lf 123709085556881) (lf 17181909224)) (node (lf 10035389090457605750792) (lf 33538661720085) (lf 123709890978005) (lf 3391773)) (node (lf 87421443301523) (lf 8523341855) (lf 13134568226422339960868) (lf 3408225)) (node (lf 8191210140627843104918) (lf 1044949476249731208) (lf 132507057823917) (lf 16107044899))) (node (node (lf 13355835527) (lf 4094042157) (lf 51132995510293) (lf 141304224768189)) (node (lf 12013723795) (lf 846776247694688404) (lf 9298167940976811278492) (lf 3457327)) (node (lf 101715094462601) (lf 1613893) (lf 1071984270166999206) (lf 3285391)) (node (lf 1351843) (lf 14027432133) (lf 110621361574202983892762670) (lf 13422362678))) (node (node (lf 92918464454791) (lf 91277957943850287122137102) (lf 122609976631495) (lf 3187075)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 123710025162911) (lf 3506497)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 136905372803303) (lf 3506557)) (node (lf 125905424130181) (lf 7449731087) (lf 13577312605488510992432) (lf 1597566)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 53331750363153) (lf 1728691)) (node (lf 95118293082253) (lf 132503030849705) (lf 53332555816989) (lf 3178773)) (node (lf 17044108140563) (lf 1135011022429913244) (lf 1153045214564942032) (lf 3424597)) (node (lf 17044242358287) (lf 12101532530700077023240) (lf 2056427) (lf 15771861020))) (node (node (lf 13221666949) (lf 483373) (lf 132505178546321) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 121510733455517) (lf 3178789)) (node (lf 118207768879239) (lf 175926021685296) (lf 130307497435301) (lf 3514795)) (node (lf 88521357631641) (lf 1679555) (lf 139104127590573) (lf 1335422))) (node (node (lf 7305658333200028598407) (lf 11879686309) (lf 1531274456545656852) (lf 1153060609606910172)) (node (lf 1220629) (lf 1396149973036613654) (lf 53332690034719) (lf 3424565)) (node (lf 720660063086346376) (lf 55531042021381) (lf 62129454243941) (lf 3482023)) (node (lf 1351717) (lf 15906480325) (lf 1080995317913796814) (lf 15301640246))) (node (node (lf 84122371432581) (lf 12819226791) (lf 118211594469526) (lf 3252619)) (node (lf 117108257235091) (lf 8389107771) (lf 1008928926708973774) (lf 3227975)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 136904835915945) (lf 3539327)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 13577312604388730732592) (lf 138551887888456)))) (node (node (node (node (lf 873787397950718084) (lf 16107159664) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331913224) (lf 132505178595529) (lf 991287)) (node (lf 43433863667727) (lf 132503030833297) (lf 68725987057749) (lf 3375385)) (node (lf 47830836387863) (lf 4228341815) (lf 1153045214430625952) (lf 3359063)) (node (lf 10551960982613777399830) (lf 110514274869385) (lf 68727060930637) (lf 117658348077086))) (node (node (lf 4764803079) (lf 1433773) (lf 8855446076609906966672) (lf 2072701)) (node (lf 7674638256168252833928) (lf 101716973740181) (lf 123709890928797) (lf 3457321)) (node (lf 1253401) (lf 21475344432) (lf 1062975421309026468) (lf 3457381)) (node (lf 123705863954585) (lf 1794243) (lf 9298240007368015970476) (lf 11275321384))) (node (node (lf 40134925950983) (lf 11611185293) (lf 120960574963908) (lf 1153060608667254972)) (node (lf 29139004465171) (lf 136901614182553) (lf 69825498701903) (lf 3359031)) (node (lf 828750302635262088) (lf 125908377215173) (lf 62129454227529) (lf 3449251)) (node (lf 55528894308389) (lf 15906480269) (lf 1974385) (lf 16107044918))) (node (node (lf 110512261111941) (lf 16040452239) (lf 6376087579) (lf 3350935)) (node (lf 86321931657349) (lf 4094009373) (lf 1843297) (lf 3424585)) (node (lf 10478164998020038557708) (lf 118210990497927) (lf 136904835899593) (lf 9664708624)) (node (lf 1368103) (lf 16040845519) (lf 132507057856721) (lf 126458199326806))))) (node (node (node (node (node (lf 548869) (lf 14362329174) (lf 548869) (lf 548869)) (lf 127005338443943) (lf 53331750412361) (lf 9445818464106941382832)) (node (lf 6198790635083801870468) (lf 7583703085) (lf 16846151899) (lf 3514795)) (node (lf 117110136316053) (lf 139100906021045) (lf 193520556818512) (lf 3195211)) (node (lf 121508719730829) (lf 8486430125394151096454) (lf 132506789159081) (lf 98966515908636))) (node (node (lf 78582687194285503361908741) (lf 101716168319113) (lf 132505178579145) (lf 843831)) (node (lf 113810124972175) (lf 12550824083) (lf 68725718556701) (lf 3522841)) (node (lf 30238650327047) (lf 8523341879) (lf 1603340847951945796) (lf 3318163)) (node (lf 122606218076311) (lf 1044949476249747652) (lf 110016824868412175078228012) (lf 1597603))) (node (node (lf 11208302727) (lf 1053944579064430754) (lf 14430134419) (lf 1711436585126035516)) (node (lf 10403094675) (lf 103915996881045) (lf 121510330736797) (lf 3244331)) (node (lf 153933305774088) (lf 1630403) (lf 127008828350631) (lf 3342701)) (node (lf 123705863905425) (lf 7315529805) (lf 69826572574767) (lf 12080627764))) (node (node (lf 40133852274697) (lf 4228259887) (lf 1761367) (lf 141303956250849)) (node (lf 46730922074117) (lf 12685107355) (lf 123710025195735) (lf 3408193)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 136904835916005) (lf 3416479)) (node (lf 125905692598437) (lf 6375989319) (lf 62129722695729) (lf 16912449603)))) (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 62127843418185) (lf 2056371)) (node (lf 9887797121271134789636) (lf 7583703057) (lf 9224371956933029675162) (lf 3211535)) (node (lf 117110136283269) (lf 139100905971869) (lf 141302345490593) (lf 3342667)) (node (lf 8117414155484147122316) (lf 12101532530700077023300) (lf 1941739) (lf 117658213859356))) (node (node (lf 11074117765) (lf 8560118009301034123400) (lf 132505178579089) (lf 140754200363192)) (node (lf 10035389090457605734408) (lf 169328817643556) (lf 139103322218715) (lf 3490077)) (node (lf 118207768879251) (lf 12819316910) (lf 125909316706469) (lf 3440993)) (node (lf 8191210140627843104910) (lf 876623) (lf 139104396091597) (lf 16107462768))) (node (node (lf 11208417415) (lf 7315267629) (lf 186923151433796) (lf 141304224653533)) (node (lf 12013756563) (lf 846777897163456660) (lf 1826911) (lf 3178801)) (node (lf 101715631349909) (lf 55531042054213) (lf 1044962122311188646) (lf 3408241)) (node (lf 1368227) (lf 14832771277) (lf 132507192058063) (lf 14227767350))) (node (node (lf 110510650499207) (lf 11879702695) (lf 122609976533143) (lf 3195139)) (node (lf 46732801122309) (lf 1548349) (lf 123710025097375) (lf 3522881)) (node (lf 837756402579759250) (lf 8412670172895966150788) (lf 132506789404873) (lf 3539325)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 111225344864161882050265136) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 10920940892388331929636) (lf 62127843385361) (lf 137454121795762)) (node (lf 112710479126669) (lf 132503030849681) (lf 68725718605909) (lf 3277077)) (node (lf 30238247673875) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3473749)) (node (lf 52228882915351) (lf 12101532530700077006856) (lf 1941613) (lf 138548935098396))) (node (node (lf 13221798021) (lf 483375) (lf 132506252353681) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 1387141674136010772) (lf 139103053766813) (lf 3375401)) (node (lf 118208171532435) (lf 175926021685296) (lf 1062977070778040516) (lf 3539297)) (node (lf 88521357631633) (lf 1794253) (lf 130307497500845) (lf 11274731560))) (node (node (lf 1122313) (lf 12685025453) (lf 121510330785989) (lf 1153060609606910140)) (node (lf 15944596496403) (lf 101716973658265) (lf 53332690001999) (lf 3473717)) (node (lf 828750302635278484) (lf 117111747322053) (lf 57731273498665) (lf 3506545)) (node (lf 29140078370853) (lf 13758931085) (lf 1080995317913796782) (lf 15435874358))) (node (node (lf 92918464454789) (lf 11745419407) (lf 122060220711062) (lf 3260675)) (node (lf 99516339626131) (lf 4094074925) (lf 1008928926708973726) (lf 3293511)) (node (lf 51129237069845) (lf 118211393167559) (lf 128108608430249) (lf 9664118800)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 141303419363565) (lf 13422805064)))) (node (node (node (node (lf 1089541) (lf 16644030584) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 114912858284177) (lf 1040487)) (node (lf 9961593105863934074886) (lf 132503030800529) (lf 53332555767837) (lf 3408153)) (node (lf 30238247673863) (lf 4228341791) (lf 15504023779) (lf 3359067)) (node (lf 10551960982613777399822) (lf 114912455614601) (lf 68727060930605) (lf 131951999451166))) (node (node (lf 1543626759) (lf 1532077) (lf 14430150867) (lf 208915598770268)) (node (lf 1204243) (lf 103915996995749) (lf 139103322218701) (lf 3506473)) (node (lf 1261021641035644936) (lf 21475328048) (lf 1062977070777794724) (lf 3506533)) (node (lf 123705863954577) (lf 1925339) (lf 9298226494919463764140) (lf 12080037940))) (node (node (lf 22541666164741) (lf 15906218149) (lf 120960574963860) (lf 1720444884026638398)) (node (lf 46732801122323) (lf 101716906541208) (lf 53332689936415) (lf 3359035)) (node (lf 17044376608787) (lf 117111478853765) (lf 62129454227497) (lf 3187075)) (node (lf 55528088969221) (lf 1695823) (lf 62129856946281) (lf 16643981366))) (node (node (lf 92919001391241) (lf 1450033) (lf 1558297154291458074) (lf 3416479)) (node (lf 99516339658901) (lf 8389107757) (lf 53332690051153) (lf 3457353)) (node (lf 103914654638235) (lf 127007083520135) (lf 136904835899561) (lf 10200989720)) (node (lf 30239724216359) (lf 14966972559) (lf 141303419347153) (lf 15772336214))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033417824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 62127843434569) (lf 9445818463007429755056)) (node (lf 7379454317793297612932) (lf 3288670225) (lf 14967070875) (lf 3547567)) (node (lf 99516339626117) (lf 139100906021021) (lf 193520556802128) (lf 3244363)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 136904835670185) (lf 10469425180))) (node (node (lf 10000343173) (lf 128105521160357) (lf 114912724066449) (lf 712759)) (node (lf 927837191354310790) (lf 837768498751226002) (lf 68725718491165) (lf 3293467)) (node (lf 84023517438318590189256710) (lf 4228243487) (lf 1603340847951945764) (lf 3342687)) (node (lf 7010483411371519295630) (lf 1044945627757707400) (lf 139104396091621) (lf 15302156388))) (node (node (lf 13355786375) (lf 1417261) (lf 8043744303020015894674) (lf 141304224768237)) (node (lf 12013707411) (lf 846777897163571348) (lf 139103053717661) (lf 3309867)) (node (lf 101715094462613) (lf 1728707) (lf 131407143297191) (lf 3211631)) (node (lf 303139) (lf 7315628109) (lf 62129856700463) (lf 548918))) (node (node (lf 40134926016521) (lf 7449468967) (lf 52232641372183) (lf 141304157569248)) (node (lf 46732801155093) (lf 12819325083) (lf 123710025195679) (lf 3440961)) (node (lf 87421711769747) (lf 125908377182341) (lf 128108608659657) (lf 3441021)) (node (lf 99517145063557) (lf 7449731143) (lf 62129722499121) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 62128917192781) (lf 1859795)) (node (lf 86321394720901) (lf 91882494582086001678942224) (lf 1810525) (lf 3293455)) (node (lf 6641530511650192507012) (lf 139100905906333) (lf 141302345474257) (lf 3359055)) (node (lf 8117414157133615890572) (lf 12101424440460528091144) (lf 1958123) (lf 125354795368476))) (node (node (lf 13221601413) (lf 8560118009301034107016) (lf 132506252353737) (lf 17181909176)) (node (lf 97317584773257) (lf 169328817643540) (lf 123709890977949) (lf 3359007)) (node (lf 87421443301511) (lf 12819316894) (lf 130307766132933) (lf 3473761)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 139104396091565) (lf 16912769148))) (node (node (lf 13355901063) (lf 4094009357) (lf 186923151433748) (lf 141304224653501)) (node (lf 14161240211) (lf 34638307581975) (lf 53332690034775) (lf 3211569)) (node (lf 101715094446217) (lf 55530236715013) (lf 1071984270166769830) (lf 3441009)) (node (lf 1466531) (lf 15906513101) (lf 132507192058031) (lf 14362001462))) (node (node (lf 110511187370119) (lf 11879702671) (lf 122060220809414) (lf 3219847)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 122610245099679) (lf 3547567)) (node (lf 981886983818403986) (lf 1630279) (lf 132506789404841) (lf 3359103)) (node (lf 125905692565637) (lf 14027448519) (lf 13577312605488510795824) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 1032299) (lf 1335443) (lf 1335443)) (lf 10920940888539839889416) (lf 62128917192721) (lf 1040505)) (node (lf 918828891648401540) (lf 97318390276241) (lf 68725718605853) (lf 3211543)) (node (lf 17044108140551) (lf 1135011022027194524) (lf 1153045214564941984) (lf 3490133)) (node (lf 52228882882575) (lf 114912455614661) (lf 68727060930661) (lf 10470015004))) (node (node (lf 1105927) (lf 876603) (lf 8855446076609906966728) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 103916265447603) (lf 123709890928845) (lf 3408169)) (node (lf 118208171532423) (lf 21475344444) (lf 1062977070778040484) (lf 3391845)) (node (lf 123705863954589) (lf 1925325) (lf 139104127393965) (lf 117659019165736))) (node (node (lf 22541666164743) (lf 15906250925) (lf 117112149942421) (lf 1153060609606779068)) (node (lf 29138736029715) (lf 136901614280873) (lf 69825498701911) (lf 3506485)) (node (lf 828746454143238280) (lf 125907840344261) (lf 62129454243913) (lf 3539313)) (node (lf 55528357437477) (lf 15906611405) (lf 1080995317913600174) (lf 876598))) (node (node (lf 110510650499205) (lf 16040452263) (lf 1794139) (lf 3293443)) (node (lf 117108525670547) (lf 4094074909) (lf 1008928926708908190) (lf 3342663)) (node (lf 10478020865789331144716) (lf 127007486189767) (lf 136905372803301) (lf 109960827043856)) (node (lf 8412526037914533249156) (lf 14966972615) (lf 141303419363537) (lf 125358553464916)))) (node (node (node (node (lf 2483101701) (lf 16912466044) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 123709085573265) (lf 1040471)) (node (lf 9961593105864873598982) (lf 1080961229026328744) (lf 53332555702301) (lf 3424537)) (node (lf 47830433718279) (lf 8523341883) (lf 8634112179769926238370) (lf 3178845)) (node (lf 10551960982613777367054) (lf 128107132035269) (lf 68726792429613) (lf 10604232734))) (node (node (lf 2617434119) (lf 1532079) (lf 14698586323) (lf 208915598770236)) (node (lf 1543675923) (lf 103916265447589) (lf 123709890863261) (lf 3522857)) (node (lf 153933305790484) (lf 565315) (lf 1892455) (lf 3539301)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 1957999) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 15906349229) (lf 117112082825364) (lf 141304224751857)) (node (lf 29139004497941) (lf 136351858458776) (lf 69825498701855) (lf 3391803)) (node (lf 32437673631771) (lf 125907571875973) (lf 57731139051561) (lf 3219847)) (node (lf 55528894341157) (lf 5436465223) (lf 62129856946257) (lf 16912449590))) (node (node (lf 110511187435657) (lf 3288719401) (lf 14967087323) (lf 3449251)) (node (lf 117108525703317) (lf 8389107741) (lf 1585320401457348688) (lf 3490121)) (node (lf 103914654638229) (lf 127008023109831) (lf 128108474212521) (lf 10201579544)) (node (lf 30239321546759) (lf 16040714383) (lf 141303419347121) (lf 131955757547606))))) (node (node (node (node (node (lf 1106053) (lf 131956697071716) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 62128917192783) (lf 2056419)) (node (lf 9887797121270329483268) (lf 7583703081) (lf 14698569883) (lf 3178765)) (node (lf 117108525670533) (lf 103915996946589) (lf 141302345490653) (lf 3260747)) (node (lf 8117288054694580748428) (lf 1646665) (lf 893035) (lf 10469531676))) (node (node (lf 11074084997) (lf 128104447385737) (lf 132506252353741) (lf 141303956185273)) (node (lf 1187857) (lf 1482805) (lf 105181121517887267174711324) (lf 3326235)) (node (lf 84023517546408279781031942) (lf 8523341871) (lf 1603338648727093284) (lf 3375457)) (node (lf 8191075032088930599054) (lf 1044949476249747592) (lf 132507057823949) (lf 1925283))) (node (node (lf 10134610055) (lf 3288703013) (lf 1744981) (lf 141304224768221)) (node (lf 10403111059) (lf 828761849185206420) (lf 139103053652125) (lf 3326251)) (node (lf 101715631349911) (lf 1859779) (lf 1071984270166999238) (lf 3244399)) (node (lf 319523) (lf 7315496973) (lf 110620845065368920025317422) (lf 1597494))) (node (node (lf 40134926082057) (lf 7449468943) (lf 1540282755446259734) (lf 3162371)) (node (lf 29139004465157) (lf 12550824091) (lf 123710025162959) (lf 3473729)) (node (lf 102815008792731) (lf 7822338331541218279556) (lf 128108608659625) (lf 3473789)) (node (lf 125906229469349) (lf 7449862223) (lf 13577312605488510992464) (lf 1032259)))) (node (node (node (node (lf 1204359) (lf 15436071014) (lf 1204359) (lf 1204359)) (lf 57727649128487) (lf 62128917192777) (lf 1859763)) (node (lf 112709673787525) (lf 97318524493969) (lf 53332555817045) (lf 3440913)) (node (lf 1237015) (lf 1135011022429913260) (lf 141302345474209) (lf 3391829)) (node (lf 1302559) (lf 12101532526851584983048) (lf 1925347) (lf 126454307012636))) (node (node (lf 11074183301) (lf 385069) (lf 123709085524113) (lf 16712007864)) (node (lf 6493974569610265067656) (lf 169328347742228) (lf 139103053766869) (lf 3522847)) (node (lf 118208171548823) (lf 12819218590) (lf 128108474179749) (lf 3490145)) (node (lf 8191210140077751713934) (lf 1695949) (lf 139104127590605) (lf 1032227))) (node (node (lf 13356032135) (lf 7315365933) (lf 186922681532436) (lf 141304224522429)) (node (lf 7748434236364146507923) (lf 3691307031) (lf 69825498701915) (lf 3391797)) (node (lf 101715631349897) (lf 55531042086981) (lf 1908841) (lf 3457393)) (node (lf 1859747) (lf 14832738501) (lf 131407143362735) (lf 15033172022))) (node (node (lf 110512261111943) (lf 16040468655) (lf 122060220809366) (lf 3227907)) (node (lf 83418980840616371454885892) (lf 4094124061) (lf 122609976598687) (lf 3211591)) (node (lf 981886983952621714) (lf 56629748359175) (lf 136904835915977) (lf 3383707)) (node (lf 125906229436549) (lf 14966989007) (lf 13577312605488242360368) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 1925246) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 123709085573321) (lf 991319)) (node (lf 918828892453707908) (lf 132503030833321) (lf 53332555767885) (lf 3277079)) (node (lf 30238650343447) (lf 1564735) (lf 1153045214564843680) (lf 3539285)) (node (lf 52231030431767) (lf 128106595147973) (lf 62129722662989) (lf 10603642910))) (node (node (lf 1543577607) (lf 10994736881380318609442) (lf 8855378520966094717072) (lf 1135045110511911098)) (node (lf 7674638256168252850312) (lf 101716973740197) (lf 139103322218709) (lf 3424553)) (node (lf 711652314142883974) (lf 175926021685296) (lf 1044961022799544484) (lf 3424613)) (node (lf 88521357598865) (lf 1794255) (lf 8855504637150434525356) (lf 15771959336))) (node (node (lf 40133852209159) (lf 12684992677) (lf 121510330671253) (lf 1139548160517701820)) (node (lf 46730922074131) (lf 136901614280857) (lf 53332690001951) (lf 3522869)) (node (lf 828750302635278472) (lf 112713432342661) (lf 62129454243881) (lf 3252619)) (node (lf 29139809902597) (lf 14832738445) (lf 1076488969238724782) (lf 1925174))) (node (node (lf 110511187370117) (lf 16040583343) (lf 6376104027) (lf 3326211)) (node (lf 117110136283283) (lf 8389107765) (lf 1008928926440472734) (lf 3408201)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 132506789388457) (lf 131951059927056)) (node (lf 8412526040113556504708) (lf 16040714439) (lf 141303419363505) (lf 14228111444)))) (node (node (node (lf 2483200005) (lf 101716168335497) (lf 132505178595473) (lf 1040439)) (node (lf 87420906365063) (lf 12550840499) (lf 68725987057693) (lf 3473689)) (node (lf 47832447000599) (lf 4228309039) (lf 1876069) (lf 3277149)) (node (lf 88521357615255) (lf 114912455598217) (lf 110016382146554406048989228) (lf 442403))) (node (node (lf 4764917767) (lf 1925295) (lf 14295916691) (lf 208915598639164)) (node (lf 1812127763) (lf 103916265447573) (lf 139103322218653) (lf 3162411)) (node (lf 1261021641035644936) (lf 581699) (lf 61029808136231) (lf 3178861)) (node (lf 123705863938201) (lf 1679437) (lf 69826572574823) (lf 15772057652))) (node (node (lf 40134925950981) (lf 15906218125) (lf 990909030104334484) (lf 141304224751841)) (node (lf 46731190542357) (lf 4228341787) (lf 105785658228184424664186910) (lf 3350935)) (node (lf 50029859676187) (lf 125908377247941) (lf 62129453998121) (lf 3375485)) (node (lf 55528894275589) (lf 6376005711) (lf 62129856913489) (lf 1032246))) (node (node (lf 110512261177481) (lf 7583703087) (lf 16846135515) (lf 3457285)) (node (lf 99516071190661) (lf 68723570810909) (lf 193520556818524) (lf 3539273)) (node (lf 121506840682637) (lf 127008023044231) (lf 136905372803273) (lf 86871887822876)) (node (lf 56628540153895) (lf 8781650092566125265038) (lf 9445818464107210014896) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa40fc3210669 0x208e34e88218eb2 0xb2a412c13d09fe 0x18ea413c10503ca) (w 0x62414c67d0eca 0x1cd2415c06d00ee 0xf4c04a482d8ec6 0x20be07282ac812b)) (q (w 0x1a64418c76f0db1 0x20d63b187609067 0xf3c0c548378e52 0x16c002483987a6) (w 0x47c09e483b80aa 0x634171816e907b 0x3d400c483f830e 0x210622c845b0062))) (q (q (w 0x210e328860908b5 0x62422c76f0ed9 0x1172423c129025a 0xab2424c10b06b6) (w 0xb54317484b81ba 0x213e3b186a8909b 0x1b8a428c10308b5 0x1d7438148538ec6)) (q (w 0x2741d6868b10ab 0x1b42000c0030002 0x1d8c38740038eb2 0x152a345c729013b) (w 0x1cc4397485786ee 0x1b3a42dc6e910b3 0x1b3c157485d90a6 0xddc238485f8cf6)))) (q (q (q (w 0x218e3ac871090c3 0x1ca2432c4e908dd 0xd4c22c48678ec6 0x146102805090d3) (w 0x1b82435c76f0dc1 0x6c40d2486d9062 0x49634a812490df 0x195a438c35308c1)) (q (w 0x1f2a439c48d0b26 0x18ba43ac7bb0206 0x169432c48778b0a 0x1aae34186aa90f3) (w 0x21ee3e181030fed 0xeb436287230e11 0xa84162487d846e 0x62440c0f710ff))) (q (q (w 0x19e4363488381ee 0x10ec22d46c7846e 0x221e1858654910b 0xef2444c4c508b5) (w 0xce2445c4b10986 0x2236281885b90b6 0x223e1d283c9074d 0x1962448c7630d9d)) (q (w 0x225626388938b56 0x1c5444bc7310da9 0x141244cc44f055e 0xde4238489b8d16) (w 0x19ec387844e913b 0x1db2450c729113f 0x217419d476d90d6 0x228e44d845090d7))))) (q (q (q (q (w 0x18aa452c7310e29 0x18c424548a785aa 0x22ae25983bc9153 0x8aa362c6c5046d) (w 0xfdc2eb422b840a 0x11f41e783bc915b 0x4c40958018915f 0x137445085029163)) (q (w 0x22ce30f87f29143 0xc3b248b58f92 0x22de31f82ad0007 0x22e606e849f05fe) (w 0x1d92445c88b1081 0xc31f48bb8eb2 0x220e0858882917b 0x764143886b0565))) (q (q (w 0xcd41918802917f 0xab4367867b0dc6 0x1ef406e82f50f9a 0xea401382c89183) (w 0x118426083cb0626 0x10fc1de801906a6 0x184a461c611087a 0x641de82a108fe)) (q (w 0x117422d835b06a6 0x8f4461c8831186 0x230416a82090472 0x18bc3fd81cb02e2) (w 0xd4c08384609183 0x10fc1de80190986 0x21c2462c88b087a 0x21c621e83bd0986)))) (q (q (q (w 0xd4c1d483cb08c1 0x10f421f83bd1056 0x16ec30086649057 0xe541de84af118f) (w 0x117422d835306b2 0x621cac3431056 0xe54415c10101e2 0x217415643958686)) (q (w 0x232e03e81509193 0xaaa466c61f1005 0x11fc26448bd917a 0x117422d888b06c2) (w 0x4ac45882a50c26 0x22bc22d48b1828a 0x20ae41588af88ba 0x8fc11e84830c6d))) (q (q (w 0xd941b088c6919f 0x4cc00c810b08ba 0xb421b0c43b0686 0x20ac237486d90da) (w 0xb5c3dd48d18876 0x8f445848d38ef6 0x72c3eb820911a2 0x191c30948d58876)) (q (w 0x514095845b054a 0x1df246bc43b11a2 0x1d8246cc77b0c3e 0x236e19a885390a6) (w 0x237636787630d69 0xa1c2ad82ab0426 0xc15548df83b2 0x1adc3ac86e48007)))))) (q (q (q (q (q (w 0x238e1e885b891c3 0x2396309864708b5 0x13c0e583750729 0xcea1cac5450a82) (w 0xd6429b48c99192 0x23a631a861291cf 0x230c445810910e1 0x21c61048239047a)) (q (w 0x22f617f849f1179 0x18bc0e582d510e1 0xc4060801890e3 0x120c22c845b08de) (w 0x222a461c43b08fe 0x72c1a183810876 0x123422c48eb809e 0x23be194833891db))) (q (q (w 0x1cac478c7590df1 0x23d6281839111e7 0x1b0c47bc7570cdd 0x96c2dc48f9800a) (w 0x90a47dc5330a6e 0x1d6435b48fd8612 0xc0e18188fc91ff 0xeb400288f70e09)) (q (w 0x23f62c9863c91ef 0x240633d87610c7d 0x1414481c8370c7d 0x19ec3b0863c920b) (w 0x242617b863e920f 0xd2c282868b0895 0x12cc245490b891a 0x16bc299490d82d2)))) (q (q (q (w 0x24462d78534921f 0x244e15186330c25 0xd8c0f180190486 0xd8e2d785330a6a) (w 0x2456182830d0485 0xcaa455c4c71155 0x69e0d681a705ca 0x238a172c6790ced)) (q (w 0x8b429b82550bfa 0x17f616a81e70a6a 0x19de33d870f0895 0x72c10446798dee) (w 0x21fa48bc04f11c7 0x764109487f81e6 0x121c30949198ab6 0x246e3188612890f))) (q (q (w 0x18cc1de85b50485 0x245432c86550c62 0x219c36745b59156 0x20de41b850490cf) (w 0x112a455c5410c51 0x24763b2867d0e22 0x247e0ec855d0a4d 0x1ef63dd86250f79)) (q (w 0x1a0c36a82f7105d 0x39424c844d0e2a 0x1b5417b82ac9243 0x39422687150d06) (w 0x219e43382ac8e2b 0xcd246dc8db0c7d 0x248e156885d90ba 0x13fa492c40f0a09))))) (q (q (q (q (w 0x87410449039206 0x214c31e492784d6 0x24ae17b833b1253 0x85a496c61f0f99) (w 0x1bf434186bb050e 0x24be2af840f0722 0x187c3ec493180ce 0x24d639886fc9267)) (q (w 0x18943ef49378d76 0x1f2a49dc61d1273 0x1a14351493d8c3e 0x50249fc1430d47) (w 0xd2c2254941821e 0x251630f87ba9287 0x1f0a4a3c0df0f05 0x252e3dd89498c3e))) (q (q (w 0x253622888630ec9 0x253e3b488a50899 0x19bc00249518c7e 0xbdc45b49538ce2) (w 0x255e49088d892ab 0x6431b8489019d 0xadc16081ef0c26 0xe3a4acc23f047a)) (q (w 0x19e41c7495b8aba 0x1eca33cc0670aba 0x257e3dc895d8c3e 0x200a4b0c4d51259) (w 0x25963ef89638c4a 0xd9a4b3c61f0f91 0x14d430081ef0792 0x25024b4c63b0b26)))) (q (q (q (w 0x110433d89590d36 0x169c31d83bd0ec2 0x18e429985370b26 0x24744b44941847e) (w 0x1f2403389410692 0x82416d861f0f66 0x247624c84470396 0x7c2474c44111d1)) (q (w 0x9ac10449418066 0x18e433281cb123a 0x19c4ad491d89f2 0x10042c9860092b3) (w 0x1d944b4c5050c76 0x1c4433d867d0e52 0x112a4b5c4990e1e 0x4f24b6c96b0932))) (q (q (w 0xd2c3e4496f821e 0x25b430f89718fa2 0xd0c48e820904d6 0x15142a0804f0396) (w 0x23641be83770a86 0x22ac27c86390cca 0x247416a8944923b 0x247646c84990e2a)) (q (w 0x25a24a2c4010c01 0x19ec34187610e5e 0x25a624c86e30dd2 0x1ada4b6c5410c5d) (w 0x1af2410c5051042 0x23cc1c646bd8d0a 0xa8400c438d8a0a 0x25d6101824292e7))))))) (q (q (q (q (q (q (w 0xe4248ec91d12d9 0x19c4bbc40f0abe 0x25ee07282ae92f3 0x8da4bec6850dad) (w 0xf441b348f991f2 0x17f429a85370052 0x8f410445fd83ce 0xecc309863712ff)) (q (w 0x641b384430542 0xd0c29985350066 0x14124c0c04f0396 0x2084108498391e6) (w 0x1ddc14284110423 0x8423bbc067125e 0x1dd41438061082a 0x2602108c7770fde))) (q (q (w 0xcc0f38367076a 0x1dde1a185330a6a 0x504068810f019d 0x169c1de84890286) (w 0x1ee403389771032 0x19ec34d86f70fe6 0xa84309863b0ec2 0xd0c0f780190886)) (q (w 0x162c02781cb06da 0x10441c648218b26 0x1ee405980670ef2 0x9ac2dc85fb0fe6) (w 0xb4104823904e6 0xd241e883670052 0x162c2fe88210a6e 0x72c1b683430eee)))) (q (q (q (w 0x1f0a1c6c639009e 0x1c3c22645fd9242 0x1414394844d8cf6 0x24741c685fc8eef) (w 0x111c46c85430a82 0x22ac24c837d06ee 0x17f63618236871b 0x1b0e24c840f0eed)) (q (w 0x18fc12781e10a4d 0x199c33486b10c76 0xe243ec8113000a 0x4f402e806700ae) (w 0x1a6c3b287390286 0x1c4c33d867d0d02 0x1144451870f0e22 0x201c3f087a90696))) (q (q (w 0x1c420f0c4990d86 0x253c31d424f9052 0x1fbc3f685950932 0x25aa0f0c37703c2) (w 0x50c03387b90536 0x104433d87790d36 0xd2c22888a30e1e 0x15040f087f31012)) (q (w 0x78624c83770a8a 0xeb21c4c55d100d 0x24740f046b18e0a 0x7864ab838d11b2) (w 0xc0618383010485 0xb2c16281e512e5 0x1c1642986428d87 0x1b0c40b83010f29))))) (q (q (q (q (w 0x72c1a1820305aa 0xd2c33c4711809e 0x1dde3f988090f72 0x1cb43a7c7510e9d) (w 0x1ea628285f10e5b 0x156428288f30715 0x1dda3f0c40f0696 0x12641bb836d0e22)) (q (w 0x24743e180df01a2 0x23641c6895703c2 0xd2c2ac838a83c3 0x207432e8818871b) (w 0x1c443f087f28e23 0x1dde1b686291012 0x221c403c60b0591 0x7443e188218616))) (q (q (w 0x50c10a80d101ca 0x1a04341869f0d76 0x15741c786fb0dfa 0x16d410187b900ce) (w 0x205c40487950696 0x72c1b68343103a 0x1a0624d848d03f2 0x1fca414c89f0ded)) (q (w 0x1a061be83770d02 0x1b0a44fc34b089d 0x34407287c305aa 0x80c48a844f123b) (w 0x207440b87950f72 0x1bdc33d870f1262 0xd0c1a5840f071a 0x13c0fc81cb06da)))) (q (q (q (w 0x1a0440487f30e22 0xddc2a087770936 0x90c22189128d03 0x1dde0f481e30032) (w 0x62c3ca849b1145 0xc4016861305ce 0x90c1de83670882 0x16c42d78349123a)) (q (w 0x14dc326864b0c8a 0x1ee410187770a6a 0x205c3f9840f1262 0x72c1b683430e22) (w 0x150c2a0804f03f2 0x1a0440e837d06ee 0x1d8c34d4681888e 0x1a0431447778d9e))) (q (q (w 0xa1c48c46818a82 0x50c42f869a9227 0x259c498893290bf 0x784340895d06da) (w 0xddc455865d0436 0x1ad248cc8d903f2 0x1a143aa491d905a 0x212342c6eb0be2)) (q (w 0x95c162492f804e 0x150448c862e9267 0x19ec39a85269233 0x253e30f87d08e6b) (w 0x1f644abc65d0c51 0x784340895d8c3e 0x1f824b5c54111b2 0x1f243c287d10936)))))) (q (q (q (q (q (w 0x1bee3a886fa8fc3 0x3944a349738d3e 0x32e06582a4928f 0x122c30982e70485) (w 0xef432586450b62 0x1f5a1b1c3630a6a 0x25cc0a149778c3e 0xe344b9813c9303)) (q (w 0x1eec3e8840f01ca 0xd8a4c2c61f0f92 0x43c4c285350b16 0xd8e1b6834308de) (w 0xe324c2c3491145 0x24443e889711052 0x1eec20783bd01ca 0x110430f87c90fae))) (q (q (w 0x72c1b6834306c6 0xddc2a18541009e 0x140a1b1c20306fa 0x103c1c6882991e6) (w 0xdb430f87c90fa2 0x1e5a4c3c4cb06ee 0x1dd2450c61f1142 0x2cc450840f082a)) (q (w 0x12140c580a5128e 0x10d41de803109da 0x192c1a48367005a 0x14dc488858b0c9a) (w 0xb541b189870a6a 0xd0c4b6821d043e 0x111c2a1804f09f2 0x80c48c837d06ee)))) (q (q (q (w 0x1a044b585d90a82 0x261210ec8d903c2 0x1f843c285370936 0xd8e20789470c3e) (w 0x259c1b189770b69 0x80c4b5821d114e 0x15040e5836d0686 0x1a041be83770a86)) (q (w 0x87648c88d903c2 0xdb430f89310f65 0x23640f0868103f2 0x19bc41d421d843a) (w 0x16c429a43638ce2 0x7844b386808b6b 0x87610e837711b2 0x784340854112b9))) (q (q (w 0x1a6a10ec8d9043a 0x19c6227866f813a 0x199e33486670009 0x1a043bac61f0fb9) (w 0x1f860ec885e8d03 0x23640f0821d0d01 0x50c226869a83c3 0x1136371833a843b)) (q (w 0x1a7c340c7510d71 0xcec48086e28d73 0x217e46687cc9077 0x5020f0c1e11276) (w 0x187449648a18236 0x24663ac869c919b 0x187c3ca49478dca 0x259e30e87de92bb))))) (q (q (q (q (w 0x72c493496b8f9a 0x25b630e87cc924f 0x1fda4c2c93d0fed 0x7844c249878c3e) (w 0xa9412083bc83c3 0xf3c06484af1313 0x262e22e88e508b6 0x130425789890c25)) (q (w 0x6401884590c8e 0x10ec237898b0182 0x13c0e5834306fa 0x23043c546478a86) (w 0x132c32389608f17 0x258621d846e9183 0x1ff43da89310fd5 0x18743c547b58c3a))) (q (q (w 0xddc1ba8977118a 0x150402781cb0686 0x187c3c2478b8a86 0x49c05f81749313) (w 0xefc3438695010e 0x1b041de86690cda 0x1e5c11b84ed0d7e 0xca418e83270506)) (q (w 0xcec00e803700c6 0xacc09e8143066a 0x1aa4367869d0dd2 0x1cbc33d867d0d06) (w 0x103c28187290e56 0xdf432382f501ba 0x1f5c3dd87c90fb2 0x187c3e6879f0faa)))) (q (q (q (w 0x197446089890686 0x210421d892c803b 0x72c1a1801d098a 0x78430e878b009e) (w 0xab200ec8d91156 0x140a05fc67b0d9e 0x37417a840f10ce 0x1fcc475879502eb)) (q (w 0x1894401837706fa 0x191c4b14669902e 0x7843ef86690996 0x18e400e87c30e22) (w 0x1b0a00ec8d91156 0x72c10182d50606 0x191e1ba88708607 0xc0c3dc89310fe6))) (q (q (w 0x7e41b68711102e 0x220c31c85430a82 0x19a61a181cb009e 0x150402783430c8d) (w 0x12bc1de46478a86 0x10ec22e845b079e 0x1ed2336c3430702 0xdf41b681f90416)) (q (w 0x220c32e86470cda 0x19a41a181cb009e 0x236445581e1003a 0x1a0c11f82088d07) (w 0x1a0e02781cb0416 0x191c336837d0f69 0x220c0fc836d0f6e 0x19b61a181cb009e)))))))) (q (q (q (q (q (q (q (w 0x1a0c33689770605 0x78400e88830cd2 0x72c1a188ab0cba 0x213200ec8d9009e) (w 0x187c3dc43038a82 0x19b6181895e8cd3 0xe041db801d0c6d 0x14da341c04f0686)) (q (w 0x1994314469586ca 0x6434a85bb0c02 0xaf43418613087e 0x150c2a28541056a) (w 0x8e427c801d0396 0xfb41d7826b047a 0x8fc32383430702 0x1a5446342b5809e))) (q (q (w 0xb1c341c2a10032 0xfb41d7888309f2 0x1aa631583430702 0x64361c1ef118d) (w 0xebc309843f0f17 0x18ac1a1838107da 0x191c15a86a90576 0x13e411c823f04d6)) (q (w 0x15042a28543003a 0x7431b81cb009e 0xd0c1c083b7047a 0xad6027823f0c8e) (w 0xdf421d888b0625 0x13c0e58343056a 0x8fc11e8239003a 0x14142008360856b)))) (q (q (q (w 0x19f4150872b026e 0x50423f869d0c26 0x12341e7810f077a 0x116c22e846f00ce) (w 0x18a421d88af116a 0x15142a084f906fa 0x220c00e88d90a86 0x19b41a181cb009e)) (q (w 0x8fc323826b0472 0xb2401980188627 0x116c2308611087e 0x72c02783619106) (w 0x1e2a33ec2b50686 0x18ac16282cb0542 0x1a0e15b86828d3b 0x84405b817f0165))) (q (q (w 0x10fc22e85310c02 0x24bc361801903e6 0x18a434182c903a2 0x19f424684c90d3a) (w 0x15142a081f906da 0x72c44188d90a86 0x19b427c801d0606 0xad413582730472)) (q (w 0xe041f683b7075e 0x8fc32383430626 0x251c0a0417f809e 0x5fc10442118676) (w 0x5fe02781cb0606 0x782135c32311b5 0xbdc31e417f82fe 0xc0e143892a856b))))) (q (q (q (q (w 0x11ba070c0e10285 0x4f427f810f0996 0x1d8433d869b0e52 0x1e1406e849f0c7e) (w 0x1f743eb82f71116 0x72c1a1861f0876 0x7446c837d009e 0x23141c0431383c2)) (q (w 0x14c602781cb0686 0xc4c466466d8ff6 0x19ee04880b48627 0x14c6298837711d5) (w 0x117233ec3130fbd 0x14d400480f506d2 0x18bc309821b054a 0x72c1a183810876))) (q (q (w 0x18943364683809e 0x1644104868306ee 0x8fc12083b50b16 0x150402781cb0a62) (w 0xdf44b142418a86 0x7840bf82410b23 0x1e52120c67d0626 0x236445c82410626)) (q (w 0x1a8444b82ac8483 0x11bc087866d827a 0xbd406e81750996 0x10ec3f885310f26) (w 0x23640f0837706fa 0x20020bac01d1026 0x90438881750c4a 0x5d633e8313003a)))) (q (q (q (w 0x13c2120c9730281 0xaaa189c3f50906 0x5d43de467d83a2 0x1a0e455837d02fe) (w 0x13fc068893f0e65 0xbf413587c28d3b 0x1e0c3dd87c1093e 0x740ba87bf0a62)) (q (w 0x784341862902fe 0xb5c4a4401d8a82 0x1504317817591a6 0x5d20bfc01d0272) (w 0x111430941758272 0xe3449b891283c3 0x1f243ec826b881e 0x250429944458c3e))) (q (q (w 0x14da341c5af1222 0xa9400481f106ce 0x1a0c1de86310c26 0x1aa422083bc8d53) (w 0x9ac40446838d06 0x253a135c7110fe6 0xdb40fc826b088a 0x18a446b86830cba)) (q (w 0x82411c823d047e 0xa9c31782d9009e 0x1aca135c1cb0686 0x2612222c6d90ede) (w 0x8fc31488d704d6 0xb640278209047a 0x72c1a182a70c5e 0xdf431782d912be)))))) (q (q (q (q (q (w 0x5fc00e85430a82 0x180a341c8cd04d7 0x1a0c4b246038cba 0xddc42f426b84d6) (w 0x9ac1bb89650c3a 0x1a0e3ba881c84d7 0x334309426b84d6 0x3a445b40cd82da)) (q (w 0x217415546a985fe 0x18ea361c2f70d67 0x110c0b646d98b2a 0x6c442f846f0882) (w 0x9cc13881ad035e 0x18bc16c8209047a 0x1e5a0b6c04f0396 0x21bc4c447758c3e))) (q (q (w 0x233c30980cb0d52 0x9c43ba816d08d2 0xb64104823d04e6 0x18e402781cb0c5e) (w 0x18744968499054e 0x9ac00e85430a82 0x33631b80cc82db 0x3360668489090d)) (q (w 0x6bc0d680cb0362 0x8f411f827304e2 0x18bc16c82090eea 0x6be153804f0396) (w 0x121e0e588d11279 0x13c4240882b1279 0x13c1a181cb090e 0x18ba243c3f509f2)))) (q (q (q (w 0x8fc104848985b2 0x72c0d78487047f 0x742a18541009e 0x5b60b6826b0c72) (w 0x1d7c230848d0c75 0x1c64423876f06ca 0x72c26a84670eea 0x24b4087834306da)) (q (w 0xfb430085930b76 0x18e41a18381075e 0x6be0a2804f124e 0x6bc1be843b1161) (w 0x199411c823d072a 0x18bc16c89270412 0x150402783430396 0x7427c85450a86))) (q (q (w 0x5b4153826b0c72 0x5a431b81e0835f 0x4a40d582a5019a 0x9cc1388775025e) (w 0xb640a38209047a 0x18bc15386390396 0x15040278343035e 0x5b4135801d0a86)) (q (w 0xa9416c897e819b 0x120409486130c5e 0xfd418984f109ee 0x6ae02781cb08d6) (w 0x5b40d5823f0199 0x150c2a0804f0396 0x336153801d09f2 0xca43e589690669))))) (q (q (q (q (w 0x187c33288d505ee 0xdf431782d9124e 0x13c1a180cd119a 0x13e42a285430a82) (w 0xa9c1358639003a 0x14d43b088fc819b 0x76437188090ec6 0xc84361833503a2)) (q (w 0x1cbc282416d85ee 0x1ba43f987310822 0xa143fb833b072a 0x1e543bc849f0d52) (w 0x205c27c81b1036e 0x233c30941ab85ee 0x6940d680cb08d2 0x72c4b1823d025e))) (q (q (w 0x9cc3ef82a70a86 0x5b43ce81ab04e2 0x1f7c10487b90472 0x13c0e582d9124e) (w 0x18e400e85430a82 0x150431780cd04d6 0xeb442a8720803b 0xb8c18740cd89c2)) (q (w 0x1cc4374833a82db 0xcea0d2c5050e5e 0xbdc46f41ab850a 0x78616b862e835f) (w 0x5fa11fc94911a5 0x8ec18a401d803a 0x74314417f8622 0x21b419c401d8a82)))) (q (q (q (w 0x9c61bb896284d7 0xcea139c4e90a25 0x85c35b87590dca 0x1fcc033855f0623) (w 0x20743dc828705ee 0x7c2189c1f91032 0x14cc29b80270b66 0xc5621083550752)) (q (w 0x113c38787630899 0xd241ac87f701ca 0x2024189831511f6 0x7e43dc8287035e) (w 0x205c2a185410396 0xbdc15386631032 0x74402865f103a 0x14d440443139156))) (q (q (w 0x14c218ac5930b2a 0x3743fb87950b22 0xbdc40b82ad105e 0x74402865f103a) (w 0x18f21cac7df1156 0x1b44233c7590eca 0x18bc10d8315072a 0x198c40c85430a82)) (q (w 0x201432f881d05ee 0xc4e18988ab003a 0x74429b83d10a69 0x1b8c3b186cf0556) (w 0x197c40e82f70676 0x18bc16c87b9050e 0x14d218ac6631032 0xc542dc88fb1282))))))) (q (q (q (q (q (q (w 0x1ee411c81af1012 0x7e431782d90412 0x207440b804f0396 0xa9c33188190cbe) (w 0x150c2a083130efa 0x6be455801d100a 0xd2c10b8937071d 0x9c43f9431380ce)) (q (w 0xe561b68313062b 0x19c10b84670d6d 0x205c0fc86470fe6 0x165414381e10efa) (w 0x20642ad865f103a 0x22ac00e88050cc6 0x150431782d50f72 0x1fda233c1af0f86))) (q (q (w 0x1df40fc8467072a 0x156c14387df03c2 0x7440286631032 0x18bc16a87b91156) (w 0x119e0d787c30a82 0xe543fb84b906c1 0x119c17582fd0f2a 0x20741a181f90ab6)) (q (w 0x1f7c0f0877d0cbe 0x1ee4143804f0396 0x1f0c2a0862f05aa 0x20143318819035e) (w 0x1e521b0c8ab003a 0x19c18843958972 0x1fcc2af8819050e 0x17a2188c81904e2)))) (q (q (q (w 0x101429985c90b26 0x1bf41c783910692 0x1aec3ac87310e9a 0x19c2af82170d6e) (w 0x1b043ae8745062a 0xc4417882fb046e 0x98414383611012 0xb543ef82090f72)) (q (w 0x14f40e581f90c5e 0x20542a1804f06da 0x206432f881d0f5e 0x7843be88ab0cc6) (w 0x7440281af0f86 0x1af410941af8a82 0xc4621d845c8413 0x1aa218ac2fd0675))) (q (q (w 0x93c22543618946 0x18f2127c5950696 0x1cdc29144678b2a 0xaba234c7650eb2) (w 0x11ae3b586ed0dae 0x3a4240c4a312a1 0x13c60338216890f 0x37c3c245318abe)) (q (w 0x150e05080b68a83 0x15162b486630c55 0x16462b1851b0a95 0x11b231bc8bb0e6d) (w 0x138c236464789ce 0x110c23846a98882 0x1aee2bc862e8d6f 0xb2a240c0df0901))))) (q (q (q (q (w 0xfdc2ea46cf83a2 0x1b5e2b7862e8da3 0xb1a37ec7590e99 0x1c3e07f8159004e) (w 0xac607482ff0561 0x146238cc7590e6d 0x12b428a472f897a 0x18dc320473789c6)) (q (w 0x1b4c15846378a52 0x19063a887388563 0x1d660ab802502a5 0xb2a3afc5630c5d) (w 0x1bf437c476181f6 0x104c1c985f10df3 0x1ce448f46fd80ca 0xb2a158c2b10ea2))) (q (q (w 0x194a39cc025004e 0x1142a546538b4a 0x1e0e081845c8eeb 0x1e0a3c5c4130725) (w 0xf3428c47b58876 0xb9617280048f6f 0x1de23dec0650725 0x6b23dfc8190512)) (q (w 0x1b8c19b40a18142 0x1fc649982c68f83 0x562367c2eb0d9d 0x1bb437547fb8a1e) (w 0x200620985f08dd7 0xcda409c51b0a8d 0x1aba19bc5950e0a 0xbf43c246af8dda)))) (q (q (q (w 0x9640f946ed8fba 0xb404a47058056 0x1c160e48704812b 0x175a152c1cd0549) (w 0x16342e845d78b1a 0xe161a183848ba3 0xe0a2e9c58d0ba5 0xd1c28e43838686)) (q (w 0xe061a183808a3b 0xd9a1b5c34106d5 0xd041b443678682 0x17562c685d486d3) (w 0x16e22dbc58b0b6d 0x162c2dd45b98b16 0x7ce0e481f28b17 0x7d20f8c1c903e1))) (q (q (w 0x7240fb41f58392 0x16ee2c688ac83ef 0x1b42065c2e70195 0x161c2d142e78b1a) (w 0x16862c385a08b1b 0xdc22cfc5870b3d 0x16242e44371867e 0x171e2c485c68b47)) (q (w 0xc4a1dcc3b91185 0xa2437e43138aba 0x172633a80048513 0x12335c66b0009) (w 0x19fc01140058ce6 0x19ce35f82368047 0x9a211bc6c1046d 0x1b6c17042698d92)))))) (q (q (q (q (q (w 0xb8636e82e08ceb 0xeb233fc7010759 0x1c1c1d646bf8e06 0x1b2638483ac8d83) (w 0xfaa1d6c70b0759 0x1c6c23d43eb8e1a 0x1ab63b786ac88f7 0xfaa33ac76f0ce9)) (q (w 0x1dbc23d43eb8ede 0xb863b182e088f7 0x9a2011c7510045 0x1cc435042698ea2) (w 0x19ce3ad86728d43 0x19aa33fc75b0cfd 0x1d7411b466b8eba 0x1afe3ae86be846f))) (q (q (w 0x12368c7570de1 0x1d2436040058e92 0x1a36391868c8d83 0x1bca352c7230d49) (w 0x1c8c2e446db8e46 0x1b2639186c88b93 0x1a22353c6df0d4d 0xd1400c46898dbe)) (q (w 0xd061a08018868b 0x621a1c3430031 0xec400c4347868e 0x1b763f280188763) (w 0x6236fc7e90031 0x1e2400c46f18f8e 0x5e00b83bc8033 0xef2379c7a30779)))) (q (q (q (w 0x4c1de400d801a 0xef63d386f28027 0x32a28ec1cf0a39 0x73c1a340cb839a) (w 0x1b763d686dc868f 0x1bc236fc7b10dbd 0x1e0400c46f18f42 0xa262af82888033)) (q (w 0x183432185930a71 0x14e6230845d091a 0xaaa379c1d90a51 0xbdc3c946fd83b2) (w 0x224437e470185ea 0x1c1e41685248e07 0x1c2607482f51191 0x7642ca80030c79))) (q (q (w 0x16dc12e86548007 0x11841e886090e17 0x1c3625b884308b6 0x1c6e14585951001) (w 0x1c8e404834b0fe5 0x1cc619483210fbd 0x1962385c70b0ca1 0x21ac1554749898a)) (q (w 0x1d5e08784708ea3 0x1d6e16587050319 0xe4a3aec0df08a1 0x37c4514763881e) (w 0x19bc228476f8936 0x37c3c4c1430f03 0x260c1c947938936 0x165c20687a88f47))))) (q (q (q (q (w 0x1e9e08989528b2f 0x1ea6203840d0759 0xb242db860b0cad 0x63438280910126) (w 0x1f1e26884fe8f5b 0x1f960a082cd042d 0x17a23f4c2870675 0x84a400c5870b12)) (q (w 0x2432415c1c7038a 0x210631884ed0882 0x33a423c6a30ea9 0x59415084430266) (w 0x1a8c3f240f381e6 0x1434b41658d7a 0x35c01e8127824e 0x50c0a0821701c6))) (q (q (w 0x1a5e35e882b0d46 0x38c06b811b05c9 0x4f23f2c1430282 0xb9242ac11301ae) (w 0x21543f2805b00aa 0x217e068844e90bb 0x13fa436c48f0895 0x1f1a437c48f099e)) (q (w 0x44409e47c7891e 0x744164487181ae 0x18543ef488381a2 0x225e30f881a9117) (w 0x8622cbc4970b2d 0x23fc48c81431106 0x225e44b87da9157 0x1a4a456c09f0681)))) (q (q (q (w 0xf4c04b4005800a 0x22be01983688d27 0x1314458c10908b5 0x44c069813c9173) (w 0x5941b185fc9177 0xbe419c8319063e 0x1af441586eb0676 0x200a1b1c6a31176)) (q (w 0x130443448bb8c2a 0x230e37c83929183 0x17c2462c6eb11dd 0xe4c290c2190a42) (w 0xe4a463c067081e 0x1b7a464c0670696 0x233640b800d0026 0x234604680750171))) (q (q (w 0x24604f8091015d 0x8a206c40d0a09 0x76c02d80e306a2 0x15408a81408047) (w 0x1e9e08d87a686a3 0x203a46ac0670281 0x235e21d846d06ee 0x20462c3863d1021)) (q (w 0xeb42f783e70a05 0x1b6246cc8010f52 0xb41b448df906a 0x4240c6845f07a6) (w 0x227609a889c91d7 0x112a458c43b1161 0xf410a48fd867a 0x1af435180550282))))))))) (q (q (q (q (q (q (q (q (w 0x19fc39f85a0921b 0x11b22d0c24b0b0e 0x22e43ca473f86ee 0xcfc19e89589227) (w 0xcfe30c888a867b 0x18ea445c1db0429 0x71410a492b8b0e 0x924321492d838e)) (q (w 0xd3e1a786768493 0x3ba497c2f10c7d 0x38c0a14005800a 0x44433540ef80b6) (w 0x129a088c3510282 0x254c38f80d701a6 0x1952069c6b10d82 0x1682360c2c90c16))) (q (q (w 0xc7419a45a1878a 0x1605e80048e3f 0x1f2a05ec0330681 0xc6c19a4931910a) (w 0x18643ef493385e2 0x24344418142927b 0x2282441c6a300aa 0x92c12448a180aa)) (q (w 0x76c02d82188493 0x92e21d886080b7 0x5040a1803d0009 0x24c2415c82b042e) (w 0x24363c287cb0212 0x24fe3ca88b10fed 0x8624a0c681042d 0x1ad24a4c1430d72)))) (q (q (q (w 0x72405e47358e6a 0x43c2658472817b 0x25461928338929f 0x13224afc5870a45) (w 0xffa4b4c45d079e 0x28c20f85cb06fa 0x5c1a1441f89de 0x25de1e1863a92e7)) (q (w 0x1f1c1a8887111ed 0x1b4435848f781de 0x21c447c46d186e2 0x1a8c49980ef06a2) (w 0x25fe140827d0dd6 0x24bc4bb83df10f9 0x1dac28284ff0f8e 0xa0413e897f0e66))) (q (q (w 0xbec47c49778932 0x3bc1a88871064a 0x1a8c19c833b1266 0x126427f87330dd6) (w 0x260e411814092ff 0x11c4265810f09fe 0xbc438f498588da 0x9f414086c48e3f)) (q (w 0x140c47983929317 0x2860d980a091e7 0x263632d861b0b8d 0x33449788531265) (w 0xce417d832510fa 0x23dc48c86e50676 0x49c0a0498f819a 0x264e19f881a9323))))) (q (q (q (q (w 0x1c7e49788530e3d 0x238619c88e1042d 0x254a19fc33f0fb5 0x44c16685fd1116) (w 0xcd445081410632 0x1dac37586a30d7a 0x1c94270488b8c7e 0x1a6c19c885d0642)) (q (w 0xf7c4c7834f0dc6 0xd8c415434f8a0a 0xd341a586a30d7a 0x19c28287a30e66) (w 0x7ec18f88e0869b 0xcfc30f899286c7 0x13863758334867f 0x220c0a180ef01a5))) (q (q (w 0xc744c647258d46 0x20ae35f887d0e8a 0x22a4c0c0d11301 0x2a4193824d0002) (w 0x1a3c19c833b0156 0x251c0a140018dca 0xce43b6865a8117 0x2ae35181408153)) (q (w 0x93634f86fb0725 0x7fc293891d0429 0x1cfe21d873e8d1f 0x152c2a382750485) (w 0x19542d686070c66 0xddc1d3476d8cb2 0x25dc4bf491d8ad6 0x18ba4bfc4dd128f)))) (q (q (q (w 0xf3c1b4498d8ad2 0x3dc4c7c45b08ba 0x6cc05849958012 0x22d603388b4932f) (w 0x4da4ccc0671165 0x2654237846d009a 0x25fc3ef499b8876 0x1f143cf865d0fba)) (q (w 0x23c41c7499d8faa 0x23dc377872b06e2 0x4461a880ef0222 0xce42de827b0c05) (w 0x246442286e50cb6 0x14f42b481110d32 0x23cc20484030802 0x3bc4a9411189ba))) (q (q (w 0x1f4a1a8c35110e2 0x44608886038c36 0x1cc43ef897f0fba 0x1e5c4cd87cb12e2) (w 0x1f543e2879f0272 0x22d43e487d10aba 0xd241c7499f867e 0x42c37d845d1343)) (q (w 0xdb40a083430d3e 0x11bc236810f026a 0x18da4d1c43b132a 0x16760ea82fb0b3a) (w 0x21bc0b0847b0e4d 0x1b1443e86a5099e 0x167406b84030812 0x157424c87890f46)))))) (q (q (q (q (q (w 0x125c39241618f26 0x157446487a30dfe 0x1a5c38b844a88f7 0x164c0ea85288c6f) (w 0x1c9432c887d0e7a 0x2642352c48d091e 0x38c39986a31106 0x1a943c484ff01ae)) (q (w 0x58413e86368d4b 0x1f740b0c4990e3e 0x1f543e2879f0cba 0x15740b046378aba) (w 0x23cc26c847a82c3 0x1dc4415447b8aba 0x100c35287250462 0x90c130847b09f6))) (q (q (w 0x196430586330b5a 0x12342478497110e 0x11ee185855d0bb2 0xdbc100827b0625) (w 0x107c05187d3016a 0x2340c684c7001a 0x21043eb80350de2 0x19bc225408d8366)) (q (w 0x1dcc04681270282 0x35c07184010822 0x11ec3c487a301a2 0x18dc0b087dd0616) (w 0x1e4c3c280f30fbe 0x63c4d187cb12e2 0x1f143ea855d133e 0x1f443cf87d70f42)))) (q (q (q (w 0x80619f88b50f92 0x116422e848d0d39 0x1bb424f890286df 0x341b444fb8f0a) (w 0x42437689028d3b 0x1f7422c845d091a 0x13ee27d87dc8d4b 0xfd4003813708e1)) (q (w 0x11f41e784f506d2 0x1a9427d810908b6 0x10ec4ca84cb09f2 0x18a42b486028e3f) (w 0x4e43ef871f0cba 0x4241e7845a8e3f 0x1f5c35284fb0d3a 0x11741e7869c89f7))) (q (q (w 0x130444946a588b6 0x42c15f86f10026 0x13ec32e862d0d4a 0x265438f84ed09de) (w 0x13ee3eb84cb0876 0x1f743ef87310221 0x1f143cf84cb128e 0x2aa088c55d0faa)) (q (w 0x38c399808d024e 0x1e2427f80d101ae 0x5843ee847b0616 0x100420887730c6e) (w 0x1e5c3ef80f311e6 0x25c43c987850222 0x1f542ae84fb0f96 0x1e7c3eb87a10f8a))))) (q (q (q (q (w 0x1f2410084cb0fa2 0x268a046c8b5067e 0x187c3f987b10aba 0xce2055c1391336) (w 0x268c19182d1041e 0x2ac3d287ed1012 0x1a6441881391336 0x43c0a089190dca)) (q (w 0x236a055c43b08de 0xcd2088c49f05fa 0x133c36441279252 0x9f41b1416189b2) (w 0x50441982d08403 0x22d40558986841f 0x167436240ab811a 0x1e2406b80e30b92))) (q (q (w 0xd8e1a5855d0932 0xa14208848d0699 0x107c1be87790eda 0x205c3d8855d0ad2) (w 0x50406b8670869b 0x7542fe87a712a6 0xd34407868f03b6 0x3cc4208895119a)) (q (w 0x20743ca879d0616 0x176415383630e22 0xc8c1a587930aba 0x76e18f83210632) (w 0x100c204886d0d91 0x1bec10b88c91316 0x1a6c34f809d0d02 0x76a23dc34b0aba)))) (q (q (q (w 0x76e18c847b1142 0x76a267c3231029 0xc8c26787af0fce 0xd8c178888a83b7) (w 0x8062ae82010932 0x3cc1a688951199 0x1e7440788410616 0x188c388881d0f2a)) (q (w 0xa9c47082810402 0xd2c3c9855d0bb2 0x187c107811b022e 0x1974410434d83b6) (w 0x74424684990fc6 0x50c10a88fd01a2 0x1bdc35186bd013a 0x157419e87870dfe))) (q (q (w 0xdc210ac34b0f26 0x1f941c786f50c46 0x1cf439d86a3126a 0x15741a683ab12be) (w 0x76c107811b0696 0x1cd449641db842a 0x75410c41c5838a 0x1bbc36d82371316)) (q (w 0x23241c7840306e2 0x50434f86810df6 0xd2c0e28319059a 0x7f40fd81ff0aba) (w 0xd8c1188200859b 0x8062ae834b038a 0x18c41a6c0171199 0x1ec43b6888706fa))))))) (q (q (q (q (q (q (w 0xd8e1858895102e 0x25621a6c8170699 0x112c1b887130df6 0x35c071866b0dde) (w 0x12343d187890806 0x1e54407856906c6 0x80430f8711103a 0x7ec0ff87930bb2)) (q (w 0xd2c0e281db03fa 0x83429343638aba 0x1bdc375882d0672 0xb341b1833d0dfe) (w 0x15741a581c503b6 0x76c30f881483b7 0x187c40441db9166 0x2ac19f81db067b))) (q (q (w 0xdba055c08d116a 0x132c4c381db8876 0xdb44ad43638692 0x4d434f84710df6) (w 0x34408583b10286 0x13b427786a50d3a 0x1fcc3d888170f3a 0x1fdc21d81db132a)) (q (w 0xdbe26583230642 0x13b44ac89810d49 0x205c3ce836d07ea 0x1fdc21d84710fe6) (w 0x43c08b861f071f 0xd8e1b1836f041e 0x20221d5c36d0ead 0xd8c19e43b18646)))) (q (q (q (w 0x76c1a4836e86c7 0xc8c3fb83b10996 0x1b7c08586a486df 0x1e7409a84ed09de) (w 0xd2421d8995071e 0xe3e40b84cb03b6 0x24cc04d868d1315 0x1ab4372819d0672)) (q (w 0x45c0a086991232 0x15a43148711071e 0x10442018815101e 0xdbc2ec855d11e6) (w 0x1fcc26581db0692 0x71c30f87f71012 0xd8c0ff81fd03f6 0x2ac04688b5067e))) (q (q (w 0xd8e416895e8137 0xc4c4ac898b0dee 0x1f942e486f506e2 0x714450885501de) (w 0x11ea189c34b0aba 0x714189869b06c6 0x19e2189c34b0aba 0x1bd41d68371091e)) (q (w 0x8c34f43638696 0x1a243f282e50112 0x83c089811b06c6 0xc4c11882350632) (w 0xd2c2ae81c50f26 0x104420184090c46 0xd2c10a855d11e6 0x502011c4cb0fe6))))) (q (q (q (q (w 0x16842944089859e 0xce427f820d091e 0x246441686e50e56 0x1f9c10080890d36) (w 0x157416688f30806 0x132c3f988150696 0x176401181fd03f6 0x26c30f833f1012)) (q (w 0x8e45a808d0156 0x1ba448c885911ed 0x2a419c85c10dca 0x23603387c88113) (w 0x25e43d589a30f35 0x43c0a0869f0df6 0x10ec236846f06da 0x2ae2af83888137))) (q (q (w 0x1a7c37d89791031 0x11bc1b6810f0282 0x5020e2c43b08da 0x83610b82018d72) (w 0x1a7c0ed86fb1341 0x43c0e2814109ba 0x26c236846f06da 0x2ac3e5809b8876)) (q (w 0x1f1434b41c58f92 0x103c3e888c90dfe 0x85605587d9050e 0x1a8c19c81970281) (w 0x232447986ff0dd6 0x202420782870696 0x22320cbc0ab1032 0xca43ec8287081e)))) (q (q (q (w 0x8540cb84dd046b 0x8c04681c50f92 0x76c1a488f2838b 0x2ac3e587d9081e) (w 0x65a0edc08d0f92 0x1f240ed8215046a 0x8c0e284cb011a 0x65e30f8818811b)) (q (w 0x231a04dc0ab0135 0x1b9c47f88f10e9e 0xc8c3fb41c58dca 0xa1c3fa81c50672) (w 0x5960b2833883b7 0xa1c46481c50dfe 0x112449241c5881e 0x23c442c81430726))) (q (q (w 0x103c37286e91232 0x8541d88338842b 0x65c14381db038a 0x22cc4cc809b0156) (w 0x23204dc023011a 0x5920e2c023032e 0xa1c28187330dd6 0x132c0e2840f02cb)) (q (w 0x266445980ab0136 0x140a011c023011a 0x11c2046c1431046 0x126433b409b86fe) (w 0x4240858018838b 0x76c09a877e83b7 0x20b429142158212 0xdcc1bc8972846b)))))) (q (q (q (q (q (w 0xb2412d858a859b 0x2b60c080ad0c02 0x4420c0c61f0f39 0x6043cb42cf8646) (w 0xb2438281848627 0x60c14980b486c7 0x31c05683630602 0x1ac36f80ad8542)) (q (w 0x11c41d383f907f6 0x12c41a682cd08da 0x42449f845d079e 0x1e54223843b1092) (w 0x60e21888170f62 0xce43748859069d 0x12644a3897709a2 0x202419081830fee))) (q (q (w 0x1de43f388150f5e 0x8c10587110fbe 0xcfc32e85d90c4e 0x1ac05686f08307) (w 0xe9c27a83f907f6 0x130c166846d08e2 0x24343d081090962 0x212422387850fae)) (q (w 0x13e430f84310876 0x187c3b940ad8416 0x1e7c4bf40ad815a 0x1f2c3ee87c50faa) (w 0x60c056834f8c3e 0x8c18986270cba 0x4c1a040ad867e 0x12c4261845d002e)))) (q (q (q (w 0x1f5c48687a10212 0x60e21d84470f0a 0x10ec27c89130cc9 0x199445c898886c7) (w 0xd8e27c843b06c6 0x216442e87c711b1 0x1b9c37489190e9e 0xa1c19c85970dca)) (q (w 0x1ebc40483210ab6 0x1fdc40c87df0fce 0xa1c2cb808886df 0x1f543cf87310ab6) (w 0x1f2c3e887d90f8a 0xdbc30f836f09ba 0xc4c05683630113 0x1c441908110815b))) (q (q (w 0x4421b7c5d90fbe 0x187c1c4c7dd0e62 0xd0a1c7c65d06de 0x75447c43b181ee) (w 0x84c0ae815b00aa 0x43c0fc819911c2 0xddc02d84710a9a 0x1b943e986ad11fe)) (q (w 0x16f42df85c30dc2 0x156c14380a90672 0x1f543cf873109ba 0x1f7c3e887d90f8a) (w 0xb943d485ee87f7 0x15340af815b0b7a 0x203c26583770332 0x16c40087e711ae))))) (q (q (q (q (w 0x7f430f88090ab6 0xb440e381f903fe 0x1ab441888ff0e9e 0xce437086e50dce) (w 0x45c1908197050e 0x189c21d838f07f6 0xd3c1b7415f8626 0x2b40af80890cba)) (q (w 0x2b619f80230626 0x11b20afc43b1091 0xb320e3c37309de 0x2584238848506a6) (w 0x3dc09980cf08ba 0xb360af843b0542 0x57c166889d0de1 0xc4e3d087d70876))) (q (q (w 0x90c180829f0591 0xea414c8293017a 0x1bc403a810511a2 0xa6621887a10fae) (w 0xde41a7c06b074d 0xe9a14cc4310532 0x131c00683730836 0xc2c03a81050f5a)) (q (w 0x223c1b583a4820b 0x1bc41bc806b06df 0xa643328841020a 0xa663eb81b301e6) (w 0xe9420083490edd 0xddc301438f874e 0x874029838f08f7 0xa643c2849b01be)))) (q (q (q (w 0x1f7c3b983130f96 0x189c011820b09f2 0xd0210ec0ad067e 0x85422e8353077a) (w 0x11b423884ed0266 0x10ec0e3815f031e 0x76e07b81da842b 0x641a184b10779)) (q (w 0x3cc3c882cc8033 0xd4c00c4299802a 0x8540ed845d110a 0xa6421d81c702be) (w 0xa6630f86de842b 0x1b721c7c4710266 0x1322167c6df059e 0x22144b08485076a))) (q (q (w 0x3dc09980cf059a 0x13e416780150542 0x227410a817102be 0x246c1de40cf8876) (w 0x7361a38343039a 0x3dc166858f11c9 0x23040e680150542 0x71c44e838f019e)) (q (w 0x1de2067c43b02be 0x1d41d341c78c3e 0x9d447142158862 0x71a166c54b0a8e) (w 0x61210ac299042a 0x23440b482930602 0x1e5440b88cd0366 0xb430f84310016)))))))) (q (q (q (q (q (q (q (w 0x1d41d483570062 0xdcc14c81c70862 0x3cc4ae4185842a 0x13e43328185042b) (w 0x6cc4208104830b 0x187c3ca8779102e 0x197410a820b0532 0x223a082c627030a)) (q (w 0x3c3bc88cd00d6 0x1ac21883a6830b 0x13bc30f8184842b 0x4d444e84730882) (w 0x110c1c7418586f2 0x1a2c22842938532 0xd243b789868533 0x1d41d383a50802))) (q (q (w 0x187c1a642938526 0xe3e311880e86af 0x133e1bb83b58c3e 0x61408281c70526) (w 0x8c056821d019e 0x20a056c33f0c4e 0x106423883a70082 0x4e41b1818306e6)) (q (w 0x4160af843b0416 0x4141c4865d07f5 0x267404441058876 0x8c3cb81050f96) (w 0x2b4053833f0c4e 0xe9c4478438820b 0x11f420c84f48307 0x5a0c2c46d074e)))) (q (q (q (w 0x188c3c7880b0962 0x6141bb83730032 0x20c22e888506a6 0x82c27c813903b6) (w 0x660af843b014e 0x1040c2861f127d 0x13e400c837908e2 0x184a00cc43b088e)) (q (w 0xeec1dc81c78a3a 0xd4c0c284c906ee 0xa8407b845d110a 0x13e404182cf002a) (w 0x5c60b8815f0876 0xae41dd8483038d 0x17d444284f50a9a 0x12c1d381850832))) (q (q (w 0xde423684710082 0x4e432e801902e2 0x10ec053820b09f2 0xfbc1d340198c4e) (w 0x11b40c1c18302e3 0x23942c7851c830b 0xdcc0e682a101ee 0x57c041818506ee)) (q (w 0x6120e3c43b1182 0x71c1bc84710082 0x4e421d80190cca 0x29c313820b09f2) (w 0x20e041836e8033 0x6161d380290745 0x11cc22084f50832 0x20c004813708e2))))) (q (q (q (q (w 0x7361b583a2838f 0x110427a83af0832 0xdbc020847108e6 0x4e426781c7000e) (w 0x71e053820b09f2 0x640e380890301 0xcfc3138023020a 0x33c1894019815a)) (q (w 0x1c021836e8113 0x186c3e982cd0a96 0x8c10589850c1a 0x1f7c23d87cb0932) (w 0x8c19f865d0fba 0x182c45540cf80c2 0xc2c34486570002 0x1e143ee88d9019a))) (q (q (w 0x126424783e70b26 0x17bc2f8848d0936 0x1ccc3aa85030a0a 0x156c20a86970b2e) (w 0x1f2c14280cf0fb2 0x189c3e887c50faa 0x2240c780ad00c2 0x619f80230032)) (q (w 0x20743fb84991309 0x154c47040cd8c3e 0xd5a067c32303fe 0x108c03080cd0882) (w 0x4e404181850832 0xed2066c0a70416 0xdbc30680430a96 0x133c0668007113a)))) (q (q (q (w 0x7fc4a040cd8cba 0xb340a0880f0d3e 0x11b4239860d021e 0x20642ad81650996) (w 0x253c28141058416 0x1ba448c88590282 0x41419183390dca 0x4e404181850802)) (q (w 0x10540b240838416 0x2032082c0610ab6 0x152c0828819019e 0x11cc30680430996) (w 0x1c09a889d06de 0xa1403080a70106 0x406684cf067a 0x189c05680190112))) (q (q (w 0x1172000c33f0046 0x186c3ef401981ee 0x15bc041c3b50fa6 0x8c000862f0113) (w 0x641a14001867e 0x57c21d8379072e 0x40448628814f 0xd12000c33f0046)) (q (w 0x43e640238886 0x600088030c3e 0x22626e83290151 0x2b638286110591) (w 0x140a066c3f10ba9 0x33e201838b07c6 0x29e21d80a708d9 0xda2082c36d08d9)))))) (q (q (q (q (q (w 0x136c281415f87a2 0x6060d7854882cb 0x140a0c7c35903e5 0x197c31641c78822) (w 0xcb411e832e83b7 0xa4e25b8460843b 0x1c6a167c5a50ca1 0x2192189c4131186)) (q (w 0x10c3ba432d825e 0x1c60388158865f 0xe0a19ec4150be1 0x110c238846f07ea) (w 0xcc29781f2867f 0x54c020815886af 0x63e1ad818e86c7 0x7ca1c1c8370c85))) (q (q (w 0x14d21c4c2c70fe2 0x15221dac5a903d6 0x14d21dcc547003a 0x15d431543bb8a36) (w 0x158c28d853287c7 0x221223dc59307f7 0x1182267c62d0c9e 0x19741f1418f831e)) (q (w 0x13461a5875c87c7 0x13662b1851b0771 0x116226dc3770745 0xd6422c44fb8876) (w 0x163e031878a8a3b 0x11422cbc4b70cb1 0x1544292459d8696 0xbec124833a8b43)))) (q (q (q (w 0x170628d86128493 0x116a001c2f70005 0x4f2301c4590062 0x187c3f346378f02) (w 0x67c09b46798f8a 0xb1415080bc8d13 0x126c22840bd8596 0xd6c230445181be)) (q (w 0xfcc0d6468b820e 0x1a3607482ac87e7 0x1172347c25b03e1 0xddc1d2469786b2) (w 0x1b6e26286568d73 0xab20e6c1850399 0xb6443b46dd92fa 0x826104873c8deb))) (q (q (w 0x145a389c6250001 0x25f439e4517883a 0x11bc1fa84708e3f 0x1cd60db88ca8e4b) (w 0x18a23abc2d70589 0xf3c22e475d8ade 0x25a422d476d88b6 0x1dfe38f82aa8eeb)) (q (w 0x1e0617b81d9123e 0x1e1e1bb856f111d 0x18a23c5c5690c51 0x12d423047918ac6) (w 0x11b4026846e8f37 0x1e8e1e885b6809b 0x17523d2c43b0099 0x152c2a3820707f2))))) (q (q (q (q (w 0xfbc22080128f57 0xe9c447847108e6 0x18a23d6c0430096 0x11cc3d587c58cc6) (w 0x1eae1bf854b0096 0x7c23f1c04b08e1 0xaf429a45b38b66 0xa4c29686288fcb)) (q (w 0x193c16242939086 0x14b63c184610c22 0x22223fac43b1181 0x202e21d880181fa) (w 0x116a3dbc7b70cb1 0xd64230480d8972 0x20de21f845a9067 0x14da421c25f0b71))) (q (q (w 0x138c45448498a36 0x20604083a690ab 0xf3422c86090ca1 0xb5c316485d8792) (w 0xa2c20985ee90cb 0x21de2b8862e90db 0x190a441c2870bdd 0x18e4332488b85ee)) (q (w 0x223e2218860911b 0xddc16687ad0a95 0x224e28d87ad8ade 0x1974450c57f0c51) (w 0x22ce26585029157 0x11ba45ac35909f5 0x1a3c29948b98882 0x54a347c60d0a6e)))) (q (q (q (w 0x197431548c1837e 0x231e25b84589187 0x552465c103058d 0x13d2466c0290062) (w 0x15a446148d78766 0x236612c81f09187 0xdaa47bc2f70669 0x23e61d1818507a2)) (q (w 0x11cc237837f0045 0xdfc04f80508047 0x12f4049818680a3 0x244e13785d491fb) (w 0xf161e284770759 0x95c48cc03303e1 0x24a629a891f8a66 0x169443c86510c0e))) (q (q (w 0x3ac172492d8cba 0x110442a493381b6 0x108400948558956 0xae4152493f882e) (w 0xb941e242b9818a 0x18fc156863d003e 0x12d4434401f8556 0xc3a434c60d078b)) (q (w 0x1e7a187c239047a 0x171a3cfc7af0c3e 0xbf448145c78e8a 0x18740004745893e) (w 0xb1e30882c68f5f 0x1424a0c43b0d2d 0xf441b3405180d2 0x253e2088504928f))))))) (q (q (q (q (q (w 0x256e102837b0a95 0x25761ec825f0b6d 0x150a206c4970819 0xfbc28c4543851e) (w 0x129e1e084a692bf 0xaaa4b4c34907f5 0x223a4b9c6810da6 0xfc42eb488f8256)) (q (w 0xd9a2ffc5ff0c0a 0x12ec3db49778066 0x210e1ec88428f6f 0x14242ec3cb10b9) (w 0x70447e4051826a 0x1c6e2ac871a91fb 0x232219fc00f067d 0x156418948c98aba))) (q (q (w 0x25fe2bd884c8627 0x13ce27983b709ed 0x24b227bc43f1329 0xc41b7492d8aea) (w 0x30435b436f874a 0x123c24b83ac8d6f 0x25764ae818c9303 0x77c15749858cb2)) (q (w 0x240da816e83bf 0x1c140f9818b031a 0x18c4259888682df 0x261e1e8865883e7) (w 0x149a4c4c3cf12ed 0xda238fc2af0e3e 0xe0a4c8c0330a5e 0x26121c1c40f0b2a)))) (q (q (q (w 0x4ac36f4995897e 0x42c1d849998262 0x266e249844a8763 0x1c22d1c2650b45) (w 0x135c401407181fe 0x13543ce40ff89ba 0x22ea07fc0ff0f32 0x257c28a499d8c2e)) (q (w 0x267e25f865692bf 0x8a17dc2fb0c7d 0x5400484e90266 0x26961bb86a89347) (w 0x269e214841d0019 0x13fa4d4c1190281 0x199a1e0c5030782 0x1e7c33546678f3e))) (q (q (w 0xb963cf82e48cd7 0x17224a9c79f12a5 0x1e7c36245c98f3e 0x1b1e3cf86c68d8b) (w 0x19ca2fec79f0bf9 0x1e7c11b46738f3e 0x20ae3cf882a846f 0x262a43ec79f10f9)) (q (w 0x1e7c1a8498b8f3e 0x34e3cf80d286a3 0x1e9a002c79f0009 0x1e7c00f47a78f3e) (w 0x1e7e3cf8932803f 0xb92499c3290669 0x3640cc819b0076 0x66a073c0e702e6))))) (q (q (q (q (w 0x1e7c0b181990076 0x1c7407384a701b6 0xf841d6867f0d4e 0x162427f85030782) (w 0x1ba442c86e10d5a 0x123449887cc81cf 0xcd4374885909fe 0x187426e832901a2)) (q (w 0x58e19489230c3e 0x148c3e984d90fa1 0x8cc41585df0bba 0x11241f080e70462) (w 0x13fc28183c10932 0x1ba441688590f8e 0x16f419a89230dc6 0x187c30d865b0b12))) (q (q (w 0xca426e81630cf2 0x39e30f86150fb6 0xca407384e10ee1 0x96c128860081cf) (w 0x8c620785ee82c7 0x6860c581a10319 0x632119c3cf130d 0x25d212fc25f04ba)) (q (w 0xf862a683c18396 0x1126102837f0a95 0x129e26984cd0d61 0x13361ea83cd0a25) (w 0x1182270c2f50d19 0xba22c4c35b0202 0xe02174c6070c1e 0x76410c45dd808a)))) (q (q (q (w 0x2f430887828bbf 0x19fe0818363058a 0x1a360ab80c102b1 0x14922cdc59b10f9) (w 0x25cc10c42098412 0x14ca38ec1d90d4f 0x205a3b8c5351232 0xdb41c6479f8c3e)) (q (w 0x205e21d88c68fb7 0x20ae25b843b0c05 0xaaa3cfc79f0fad 0x1d423ebc6e31122) (w 0x19c470475183b2 0x496335812491c3 0x862335c4930c75 0x13c3f1491980ce))) (q (w 0xaa6154833a8fc7 0xcea05fc0e5017d 0x1d64011408b8116 0xb6a498c1b9025e) (w 0x44c09e49738002 0x16010800492eb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,563012082606710825),(2,207994783005536658841307095046),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,959382182505652371),(14,1121523314164293729),(15,517280375533227856185089708673299401293830),(17,8523395679379461947524),(38,122060220809351),(40,8523364128893101547655),(45,89464348029139843910148101),(56,6789217058628868120709),(64,8560226109437932544153),(65,230),(68,572017632325533727),(69,270242367599181832),(70,3579091732646768836616),(72,435807185773826451725500874887),(74,108313439240333),(77,1040449725516660871),(78,3416405),(80,67102393539577285327372433),(83,70428120315311907830931618),(84,572017632124321840),(85,1080989261941514281),(86,68916557090809215412502669),(94,7268863942938726662278),(95,1878047777884643353),(101,12081062043),(102,131957436063918),(103,106397573658627413702680644),(105,168797668150216573936684183442075429158916),(112,1261037034399662085),(115,572010483016966175),(119,1261054627659587589),(121,968373436358566035),(127,117658348167263),(130,122060220809287),(136,68725986803741),(146,212945635140021792123253735428),(147,68726725001276),(175,1067478469435760772),(176,122408425186410819356295234),(177,8892402627796626940069),(178,1585320400517718047),(182,1135011022027194523),(183,310374907631947240924395466014091417723028),(184,8560293666731079549064),(186,136901614051380),(191,138551150149788),(192,75264413966151874183225470),(193,594281344819665938696702656648),(194,1044949476249747589),(199,66498779297098099254927508),(203,16107044919),(208,67405731857672160349945996),(210,436899746759016496),(211,8191138083033805144206),(213,175925887311889),(215,1121523314164293758),(226,1878069770600489028),(227,1585320401457192977),(230,70126110207823587592184006),(237,139104932864184),(239,1387164214124249093),(240,136904768397465),(248,810742502202318980),(249,1153060607526084765),(250,1026919682362613892),(251,1026919682631049348),(256,163279154626568),(260,32644834507252272699064356),(262,31433842382079911780335624),(263,2287643984011888607240),(264,270242367599198216),(266,8892375589155761168519),(270,1564830),(277,70126220762169645747732615),(280,111225344864159682557190192),(281,1153060606586691772),(282,1878060425221546052),(283,1769972931565568044),(287,1121498024120844312),(288,180871340670984),(292,1711543788650594349),(293,1040449725718405270),(294,10367538587771379154952),(295,4612194980716792684617),(303,8744747577974843482260),(308,128452426897000134244352014),(309,279253416688271382),(312,1040442028196872247),(313,8302025743298779676831),(324,4169450589554852831249),(329,633901773859715322775500136596),(332,1589821251701473300),(338,102266662445202),(340,1441181021038223381),(344,2535551290036761647528482061975581),(346,208915598770229),(348,102266997989525),(355,950360688592978068),(358,8560329705973257404550),(359,9445872513900143747292),(368,1878035133500973082),(370,1842008532686258180),(371,131957435981998),(372,1022421581635739802),(381,208915598639149),(384,8633927506343123763357),(385,563012083076472873),(391,138551150149807),(392,118211795779732),(393,37783101282021519170609160),(394,175930249445405),(406,1013428127752511641),(407,1044962122310688903),(411,37783101282031964128772144),(414,111225344855152483302244369),(415,1035946125218201747),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,119860593524862),(423,8560226109437932347527),(424,119996218156275477900419097),(427,1049447026616762533),(432,68725181423645),(433,828750302635262087),(435,954875284611965060),(436,1026932878649892996),(437,1026937276964839556),(439,70126110207819738898407560),(440,12027736550504854511622),(448,963883583378350214),(449,37783101282034714921214012),(450,1035945575865442438),(452,68915560935102388437680260),(454,99136086627470547662479430),(455,15436070967),(458,1013431426488451100),(469,118211593429015),(470,15053020595190753755202),(472,7859209291242790887558),(474,8892375604550803300525),(476,9187550532977523703905),(477,1062977070912282788),(478,119860593524899),(480,8634116660276118233255),(482,1013427028241260745),(496,589330189420618157237992784041),(497,1139547611097505976),(501,124825649582289029129879566),(505,67103094659984316997820566),(509,1121526065091354820),(518,1585329197751640141),(527,8892371093253319286929),(546,2548009),(548,8560329705974398263431),(550,27917778992),(552,12544222866020157857817),(563,1711436585461653564),(564,1715930838636208196),(565,209460522156052),(573,1121523316177797229),(576,562996686692261913),(579,562996686692458525),(580,136904768299161),(595,119687567288493311217205314),(614,1067476821644779680),(615,76473745537565033214967956),(616,102762421323924269040902169),(620,1121527164602982497),(621,8560329699926614810820),(624,169330495365149),(632,89464347903039054343880729),(633,123160269340830),(635,1026937826452086931),(637,120960709206212),(651,9445746397715132317841),(654,1031445275242807497),(656,61150491679154695724429164440912732168),(662,636377652609971868687901335700),(664,89464679944432381115809817),(668,940903648719257717540706558012),(672,702608274738061333),(673,62870599741582824055120008),(674,1121528813870391480),(708,990909029500002437),(709,1135037413527748780),(710,13429788191944442740780),(711,99136086640974748669124625),(712,1121523316177813670),(715,9445872506202488479932),(717,20771479616327491572077834781940203566),(718,12544240884268099248148),(719,13429734148748914294828),(720,13134590746619634556964),(721,13503584176538181550119),(729,71637304344289428509073540),(730,9335097462319832473764),(731,1080994217999302828),(732,1135039063399170220),(733,131407076188334),(736,1126026915805282482),(739,14462751817976295047214),(740,1823994134176776196),(744,131957436235982),(745,131957436235950),(746,131957436039342),(747,131407076245678),(750,963883583378350217),(751,89464348029142593159110664),(766,1783483730447679532),(767,77380144848956866029813934),(769,120960574963845),(795,3394583752915957235732),(800,3481957),(803,1013428127752904902),(809,9445872513900143747260),(819,1751936540138848260),(820,11274739752),(821,1711436585126027349),(822,270245116378267668),(823,2793753),(824,154487088513044),(825,1751958533056086060),(826,1860020734991491098),(827,229254349103172),(828,67),(829,62870636653085369849487502),(830,169335864131637),(831,7859159753297432412313),(832,3481897),(833,2064508),(834,11843318661460032880688),(836,5940549733249736392838),(837,990909029500035205),(838,828750302635253896),(839,70126147096801536703266948),(841,887303695062114436),(842,8560320698775009263749),(843,1031441426750709908),(846,70730573144651400432124101),(848,3514649),(849,3547417),(850,579424855201015800836289790100),(851,31434285157986374970015752),(852,123709756727494),(853,3514653),(854,3383583),(855,3547423),(856,14610298737421724516418),(857,34088887427108),(859,118210788761747),(860,8560329699926145007752),(861,136904567234744),(862,3547433),(863,14499618272979467206722),(864,77380587498732848476881044),(865,68723637919780),(866,1819512527466643500),(867,1842030525603495980),(868,14942340130748496445506),(871,828761847171096613),(872,2150187984959095415146879673450502),(875,136904701452472),(876,1711436585461653596),(877,9335178530960543547549),(878,238048294379540),(879,80273342496894),(885,3547457),(886,138548934582326),(888,80273342496822),(889,107598382910851808959569961),(890,136902687924377),(892,3023177),(893,3481929),(894,1387164214594281513),(896,138548934582325),(897,1878056573977665577),(898,125355601207437),(899,1878060425221546020),(900,46732801343517),(901,77380587633869427754893516),(902,77380587588826834210037908),(903,6789217068524942598277),(904,1157562001888608368),(905,8412530502474114867225),(906,563000536660877337),(908,3449189),(909,13577366650332836864017),(910,31435797822528365793714184),(911,3837377668280903565332),(913,1026930674659663941),(914,118211594543254),(918,3023201),(919,9445746390018416705693),(920,516127),(922,7416307274094698725521),(923,9445746396066401747101),(924,846777897163235461),(927,1040453574143418569),(930,68725987065885),(932,9445872506201682968733),(935,3481969),(936,454896551270416425),(939,9187325324955051303060),(940,828750302635278469),(941,4624934140076169162931527503552660),(942,140754200355017),(943,136904701681848),(944,6936804533563037032601),(945,99136086640987943144554504),(950,117112082899092),(951,3579051200253008257049),(952,71335183677961894102401192),(954,76170591758968490734878868),(955,2531609),(959,196266852524068),(960,4612140922126490574889),(961,959382182505652377),(963,9187518998432538239112),(964,3394583752915957219336),(965,140754200436967),(968,140754200355045),(969,3579051193653321211912),(973,1013427027905642644),(975,235),(977,1080994217999245484),(978,122060220833927),(979,14647012062339038109700),(980,123314603042287727034376258),(981,75264192600716641195188359),(982,75264266387692935362191528),(983,8412530518969607856153),(986,968391031027835033),(987,9445872500153832145056),(990,99135754491495030840434705),(991,1080943083862237225),(992,228702579818544),(994,136905372795105),(995,1585320401255964703),(1003,176475643224100),(1005,99139259521503217662427209),(1008,3726481016211246317576),(1009,118211594215559),(1010,71335183677961894706487477),(1012,175929444237353),(1016,828761849185280148),(1018,1139528917520589001),(1021,77681785940469776760602760),(1024,1139527817807241369),(1027,1130506872711053460),(1029,1139528917520195737),(1030,1013427028240867476),(1032,208924121587772),(1033,1071984270167023814),(1035,1139534415213011140),(1039,175925887426591),(1040,77380587498728999045275796),(1041,2892057),(1042,3579091739243838619668),(1043,6936804533563372576901),(1044,180876173099088),(1045,1139534415213011077),(1046,3416421),(1047,1387155418501259289),(1048,3383607),(1049,1031445275242733716),(1050,3416445),(1051,120960574455955),(1052,7564052382712138514580),(1053,68725651243056),(1054,1261055728110739476),(1055,544759509646406076895413289100),(1056,1139531116677685405),(1057,138554573168781),(1058,3383679),(1059,3023129),(1060,1044962122512498852),(1061,1387141674135953433),(1062,136904768397481),(1063,3416349),(1064,990909030104211609),(1065,3121473),(1066,1139534415481462938),(1067,8560329705974398525606),(1068,3514721),(1069,23689936944),(1070,1153060607123661005),(1071,186926976639044),(1072,1040449725517078678),(1073,3449173),(1074,140754199945369),(1075,194067829268500),(1076,1022440824767094985),(1077,20737130544),(1078,13577312605488242302993),(1079,1585336894333083733),(1080,1261054626988498963),(1081,1139548157295566941),(1082,689132662241542196),(1083,136904701313193),(1084,9445872508951536042172),(1085,689132665060360244),(1086,262470492037476332793191841836),(1087,846777897163399315),(1088,959370087072440467),(1089,13577312605488242360361),(1090,120960709206164),(1091,9445872513898734067869),(1092,1139527817807241364),(1093,1711436585126035509),(1094,141303352131709),(1095,1040449724912705683),(1096,3416373),(1097,75264266387694584629633192),(1098,9445872508949925167261),(1099,2031736),(1100,382843355278901268),(1101,187473242849360),(1102,968389382095757447),(1103,1531279404348022804),(1104,140754200436937),(1105,3579082728199984545812),(1106,3514709),(1107,1153058409375244457),(1108,9335052421375286984858),(1109,139104932995273),(1110,59545574077252983581696132),(1111,1026932878649893029),(1112,990910129817165981),(1113,193529012559952),(1114,1031445275377049801),(1115,563000534983155732),(1116,122060489285782),(1117,14362288214),(1118,563003283292323869),(1119,4169419057209629024276),(1120,8301863581822666064020),(1121,1139547611097522360),(1122,238052790632479),(1123,1139534415078768836),(1124,99135643833552435346219033),(1125,7859141737249454194841),(1126,887310291930628229),(1127,138555311251631),(1128,62871559003799854209179781),(1129,1121498015665127448),(1130,1261048030589820950),(1131,1008928925903593630),(1132,810740302977540228),(1133,68725651259452),(1134,2531625),(1135,1878069771674361948),(1136,31434764813864688064708633),(1137,95668787273862),(1138,77682818980671849376399508),(1139,8560320698775009566884),(1140,1017933926738911410),(1141,4624934147632914851794182187778205),(1142,117112082825309),(1143,175930383663135),(1144,3449161),(1145,31435650401713008532815880),(1146,31435650401713008532832264),(1147,175930249560117),(1148,71637415128354257066598598),(1149,623994323983129723818510745796),(1150,8301958157414907936913),(1151,3449129),(1152,229256563753020),(1153,563003286044246076),(1154,563003285909930044),(1155,229256563884092),(1156,208915598639157),(1157,8153915797474005090377),(1158,8117535765863527268380),(1159,9335097462319832735940),(1160,9335097462319832735908),(1161,131957436039345),(1162,9335106447525364908189),(1163,109413085282471),(1164,89464347903039054343864345),(1165,1139534965237235890),(1166,8892371093253386739848),(1167,584377824689863841435209760933),(1168,563003285439946777),(1169,34088887427092),(1170,1585329197751697481),(1171,101716705206406),(1172,71335183677961894706446504),(1173,208915598762076),(1174,76473745654667421699965096),(1175,208915598639163),(1176,571996308418521753707340882073),(1177,175930383761439),(1178,3514697),(1179,2695465),(1180,1032279),(1181,87),(1182,1032313),(1183,8634089656273023344775),(1184,1031442526463664276),(1185,1531279404817883209),(1186,8892402629997260832849),(1187,1067469673342738564),(1188,31433842382078812268691464),(1189,1474612),(1190,1715922041267847188),(1191,1585320401322975249),(1192,175925082054687),(1193,1787965337157812228),(1194,68725651185684),(1195,139104932995304),(1196,99135643779503741924089881),(1197,8560329705973458739335),(1198,594282856124500891624589729940),(1199,1153045214430617760),(1200,122060220833942),(1201,14362329143),(1202,1753214),(1203,712758),(1204,1121526065091354693),(1205,1753142),(1206,14362337334),(1207,153941761531924),(1208,1026930671908069430),(1209,564556576932081191195186110489),(1210,1261038133911388179),(1211,954875284611965093),(1212,99136086609449551411879961),(1213,1387155418031357977),(1214,3547445),(1215,136904567070889),(1216,123314344747336099095494722),(1217,194065480204296),(1218,5192923328738667914020240177209492),(1220,995412079304810661),(1221,1819512527466668073),(1222,136905372786872),(1223,8412674679794329354372),(1224,1049450876786745509),(1225,2031742),(1226,5192923328738667936538238314061972),(1227,62870009391721022342922376),(1228,968358042658701438),(1229,1531292598890307652),(1230,1753209),(1231,9335178530961348853917),(1232,12101951378659562012680),(1233,1040455223410417811),(1234,1040455223679312073),(1235,8634089656273022886021),(1236,1261055726500126728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2380030,get4 s2380030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2380030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266a010c2f70df9 0xa0410c49878696 0x19c1c9499b83aa 0x17f40fe89528727) (w 0x26ae14385f083fb 0x14124d6c49f09fd 0xc7436249af892e 0xa40ac431d864e)) (q (w 0x26c60758952864f 0x18f2410c4bf1041 0xf942f349b385e2 0x124c35843dd87ba) (w 0xc942fe43e58942 0xac46c431b8636 0xc962b085328057 0xc922d8c5b103e1))) (q (q (w 0x1e7c12143258a36 0x23663cf89148487 0x23ea180c79f0601 0x1e7c00648fb8f3e) (w 0x4e3cf8012801b 0x1a9200bc79f002d 0x1e7c34e46a58f3e 0x1eb63cf87ac8d3b)) (q (w 0x24fa449c79f1125 0x1e7c4d349158f3e 0xf863cf83e0927f 0x1b121e0c79f0781) (w 0x5c378479f863e 0x105c1a649a7801a 0x16a429a44178842 0x1dea210c57703c6)))) (q (q (q (w 0x21222bbc7bb01ca 0xbcc36245a98ace 0x1ec0ac484985da 0x14a62ca8528936b) (w 0x8a414882970485 0x15043bd42918b06 0xbcc0ee82aa852f 0x150600989a683bb)) (q (w 0x160e06b80e305c9 0x18ba4d3c2e70a91 0x1cb42f749b78af6 0x1e5406f877c8e5b) (w 0xd2c031831281bf 0x26e6310880e8627 0x16d24dbc9b71011 0x17342a445b583c6))) (q (q (w 0x250c207889a9377 0x24603480909137 0x1bc23b0c30b0ec1 0x126c44d49bd8252) (w 0x26fe37587549137 0x14dc29a8031128d 0x2ee05d86f0928f 0x166a048c2950121)) (q (w 0x12f400b459b8b32 0x26fc19c49c1895a 0x93612681409387 0x26ea47dc36711f5) (w 0x18cc1e0c2430782 0xd7429d49c58c0e 0x26f24e3c57d03d2 0x4a436f49bd825a))))) (q (q (q (q (w 0x7444bd4129825a 0x1284249887c825b 0x179c1a4847a8927 0x18c145808a88f7) (w 0x11a623484668943 0x90a342c6850665 0x1e7a147c295051e 0x3a43ca42958632)) (q (w 0x7641a588988f3f 0xfe41fe81a69133 0x1d743e449c98b9e 0x10443de49cb8fa6) (w 0x27362bc86288f7b 0x112a382c705100d 0x172c2a6480792d2 0x14cc2d8853692d3))) (q (q (w 0x12e025854a8b63 0xd761ae81e90b51 0x25a22d4c7770565 0xd54487477786ea) (w 0x16ae2d5860486ab 0x90a302c5cb0699 0x12cc32b45ad8b5a 0xe3c3ef490f8c62)) (q (w 0x14d41198976871f 0x197432986070a66 0xeea329c5750b4a 0x9b414e43bb8ac2) (w 0x1f024b4c0b90162 0x8ec19547c18e06 0x16fc26c87d28477 0x1540a0432b8b7a)))) (q (q (q (w 0x25de09c82da80ab 0x1462385c3cd0e15 0x1c2c32849cf837e 0x27461b385b08e17) (w 0x19c04549d3800e 0x275613f88488117 0x1a4a49bc9370ec5 0x15ac3bb4693805a)) (q (w 0x24c627489308eef 0x21fa2cdc5870b35 0x6cc048487f8616 0x6ce32f875c8123) (w 0x5624ebc2d70dad 0xbac04549d9837a 0x277613f833893b7 0x195432c86330b59))) (q (q (w 0xb643bd45ad91b2 0x277e031814291b3 0x27863f985791011 0x862109c5570425) (w 0x96c0b74557926e 0x7cc32c86c10c66 0x7ce16b81da82df 0x3a63dd80e90f09)) (q (w 0x2a2319c79f0f85 0x5bc44340a98b86 0x267a0b7c30b097e 0x12fc4ae818d0e0a) (w 0x5be0b786610616 0xeea2e1c65d0f15 0x1952330c51b123e 0x2a436247058c0e)))))) (q (q (q (q (q (w 0x275417682f3063a 0x1e7e32f86288153 0x96c325802f031d 0x239c31485330b62) (w 0xdb44d0418f86b2 0x1cb639685028b63 0x1eee07a843f1111 0x46428188230279)) (q (w 0x103c046411989ae 0xbc23044d780ce 0xcd44ea83389047 0x15944734887863a) (w 0xa0c18e491f8a36 0x146c0f48694863b 0xbbc17c86c4926f 0xcd418e833a85df))) (q (q (w 0xc741178848863b 0x91c19d422f910e 0x1162123c2f30566 0x5c1a0431d887e) (w 0xd941af83bd0026 0x15608e8054910f 0x257632f87910e19 0x1ba4154c2a90431)) (q (w 0x50434f86a10d02 0x156c3f6499f850e 0xd0a055c0ab0fde 0xd4c21f843d077a) (w 0x116c1ba837b06b6 0x1fb62b783a70752 0x152c19781cb0689 0xa41cc860d087e)))) (q (q (q (w 0x15bc3f6845b08c2 0x1fb62e1895c8397 0x1fbe033855f133d 0xaa637586bd0551) (w 0x1ccc4bc84650a05 0xa1c3f782a90dfe 0x11962af8067081e 0x19e4333869101d9)) (q (w 0x101e20386c881db 0x199e1e483f10025 0xaca348c369118d 0x21da3f7c21911ba) (w 0x10f422c48dd85b2 0x19b24bcc4af12bb 0x1584330466d81ba 0x267e17a87848cc3))) (q (q (w 0x4c1a2810d08bd 0x221c1de8017001a 0x16a40a143bd8b5e 0xe4222fc2f501ba) (w 0xbd433642418482 0x16a6260834c8723 0x19b625b86030d21 0x432040c5730101)) (q (w 0x181c3f246918182 0xb3c1f18879125a 0x19b21f1c5750b4a 0x182446347e58c12) (w 0x57e2cb865502be 0x12dc385885d0fc9 0xa4e25b82928fcb 0x217620484030759))))) (q (q (q (q (w 0x129e27f8409094d 0x1276204849d0a09 0xa52129c2530539 0xa7619d83350506) (w 0x2b647580ad0319 0xa0617c82810675 0xbe6212841b0699 0x140c27f84910f51)) (q (w 0x1b24424829c884b 0x1ea604f86de8923 0x14ca2bec57d11cd 0x10d621a83cd0792) (w 0x7260e481cf0af9 0x1a3a0e7c5c905dd 0x21ec3be42ef8202 0x18342b9895a8afb))) (q (q (w 0x5be0e0816e90f3 0x1aca463c64d1251 0x19cc36548e785ea 0xa1c29087628d97) (w 0x1d3c37d8681081e 0x23ae17a87508a43 0x18443c1876d115d 0x1d5e08182cb0eae)) (q (w 0x118430883571195 0x1d5c184864f10a2 0xc8c3d947578206 0x1d5c0f048af8f72) (w 0x15cc2a5475785ae 0xbdc093457386ee 0x256e21d846c9253 0x24a2409c5cb1025)))) (q (q (q (w 0xca432d49298652 0x2756072813c9343 0x13224f1c56f0a8d 0x183421e85330b4e) (w 0x1a5e1ac869708c2 0xebc21185d702c5 0xb6c31741638472 0x25842e083848baf)) (q (w 0x13241db847d08fe 0x10fc06080c508b2 0xea403c80450686 0xd642fd85a70746) (w 0x7260e486630d2e 0x5c1c2847d08dd 0xe941d483ed0846 0x434111800f0182))) (q (q (w 0x79c31786f508b2 0xfec299853b0c1a 0x1a5c1ac81c9138e 0x1c0415940178cc6) (w 0x1404399897d047e 0x187c40240ff81fe 0x69c07f87cf0393 0xde4024840108fa)) (q (w 0xd1c1d283a90992 0x5340a2823902c6 0x7c409c80f10296 0x1164160848d0bae) (w 0x18340e8802f0c5e 0xd641fd85330a76 0x5c331869701a2 0x3fe0fd81fc802f))))))) (q (q (q (q (q (q (w 0x85c2ed85e107d5 0xdc01d803f09be 0x8dc2cd89530e42 0x176c134403f8bfa) (w 0x49401b803b042e 0x187c1688625007e 0x12540b9867501fe 0x1b9c33c82b50c7e)) (q (w 0x23fc41a86e11062 0xaac0eb81d30dca 0x1b8c44882ad01b2 0xad201bc2870666) (w 0x1e3c28d85350b26 0x20440e880370f1a 0x22443e086270556 0xccc31186e3106a))) (q (q (w 0x207201bc701050e 0x4e401b803b8c3e 0x9a42fe403782ea 0x7c33a83e701fe) (w 0xaac0eb895303a6 0x48409181950326 0xf9424a80ec803f 0xfe33c89530d62)) (q (w 0x2640c886750d89 0x2640b9819a8133 0x18fc2cc801f007e 0x48c09085c9056a) (w 0x1b8435686e70cf2 0x75c0e982ad106a 0xccc37188910556 0x574170401f850e)))) (q (q (q (w 0x7c06c82d101fe 0x74c0eb861f0f2a 0xec15582ad1022 0x20c44488835006e) (w 0xa1c19986e10dc6 0x5d438081390cf2 0x7243318196803f 0x7e16c8669003e)) (q (w 0xde27284a90a25 0x51407887a90359 0x10f4289845b086e 0xd7c1b2888709ca) (w 0x116201fc1b906b2 0xf6c01f85330c1a 0x1254251859b0fee 0x164c40c8679091a))) (q (q (w 0x200c306832c8133 0xaac0e886250a6a 0x26431f876b12fa 0xc6418f83170b26) (w 0xc40483210f3a 0x258204cc3231032 0x1894401812f09d2 0x1e744be84e10fee)) (q (w 0xfa06cc3210646 0x34443e853907b6 0xaac15681d103a6 0x116201fc8150cf2) (w 0xfa076c46105de 0x125425187f710d6 0x1dac321848d094a 0xc404809901b2))))) (q (q (q (q (w 0x1e743318819050e 0x1e544578805103a 0xc8c190831f0632 0x189c16c801f062e) (w 0x144a00fc1750e02 0x22b201fc4eb07e6 0x6b422d84370186 0x139421e85130352)) (q (w 0xd7c1ac803f110e 0x8e411d403f86ca 0x146c15a85930ee2 0x186c37187d3106a) (w 0xa1c3ef83170666 0x2663d980030fa2 0x30e0dc803f01d9 0x26f206cc4870f09))) (q (q (w 0x30e07680c306ca 0x1f2c061848d1075 0xa1c3d0870101b2 0x1f743ec80030fa2) (w 0x1eac37840c38f66 0x221428d810101e2 0x1f343e587d3091a 0x1874384861b11b6)) (q (w 0x26406187970e62 0x1f6414380030fa2 0x1f743e786630fbe 0xb6400f87b30f0a) (w 0x5d438082d70c4e 0x26614388ea803f 0xe0a043c3c7010d 0x156c2f440c3893e)))) (q (q (q (w 0x245c2a340d98b2a 0x5ec0b540ed8a92 0x19540cf80c705c6 0x22e2090c8551172) (w 0x24ec3ff8855033e 0x255a091c4ab0a2a 0x17b2092c4370bf2 0x2734385415d937e)) (q (w 0xedc0928163885a 0x18c425586510766 0x6ec2888123024b 0x22ea091c4ab0a2a) (w 0x67c09186171172 0x22ea0b5c4ab0a2a 0x48c30b816b10aa 0x145431881208247))) (q (q (w 0x5ce4ce816b8956 0x24ca092c4330249 0x16fc2f387550dd6 0x1e443fc88030aaa) (w 0x97409285b70ffa 0x195432882eb0b26 0x5ac3ff87990fd6 0x144420086310766)) (q (w 0x5cc49d81230956 0x58c09087fe8247 0x144428a86310246 0x4860b9893b0956) (w 0x48e3ce881f0fbd 0x496273837308d9 0x4820b1c4e70a2d 0x19c4c1412189c6)))))) (q (q (q (q (q (w 0x5ce17f884a82d7 0x7a429b80290451 0x146c2b185468053 0x6462b689c482f7) (w 0x11b20c9c6110ed9 0x16320cac343068a 0x39a0cbc6c70e86 0x158c29b419b85ea)) (q (w 0x69e17b80e6833f 0x1e2a0d4c2f70665 0x187c37841ad8cc6 0x5400580110373) (w 0x269c2c8400b8f62 0x16941dd40118ac6 0x72606d89b0802b 0x22ca082c4cb0209))) (q (q (w 0x270c11841d390b2 0x7f614c84fc83af 0x18f211dc0e51131 0x1614426423f88d6) (w 0xa66143894884d3 0x43428c817d02bd 0x57e25b870d0fca 0x22c20bec28b0675)) (q (w 0x6e436f42e18972 0x151c13a85d48373 0x19bc44f42e38a96 0xc8e273804c85df) (w 0x50a026c4e30099 0x1b42002c141000a 0xe343b183dd0072 0xd2c24b848f081e)))) (q (q (q (w 0x40e08182c48073 0x15fc4f080031031 0x18844014347870e 0xdd41b9880f06cb) (w 0xdce25484b5069a 0xde632188530fd1 0xdd40e6438585fa 0x6b440743b78ade)) (q (w 0xeee2ad85531032 0xf1e3b6899108b9 0x10a41a642cb8596 0xa4c38643dd883a) (w 0x182c32482c48527 0x784113815487cf 0x200c4cc899305a6 0xffa0f2c1e51276))) (q (q (w 0x2664094804709e6 0x12bc00985d302aa 0x275c1ce83970742 0x1d5c32b80bd0326) (w 0x8e4184825b0fe2 0x14b41ab80330a5e 0x21941f3865d03c2 0x11e16b81db03ca)) (q (w 0x15fc05ec50f0cc9 0x184431788510596 0x11c16b867f0206 0x26344dc410390ca) (w 0x143c3da86651006 0xb5c1c4870f0066 0x40c15d8865008e 0x15d405e836282ab))))) (q (q (q (q (w 0x2f621f862f0dbe 0x1e0c0c9c3570c5d 0xb5c0aa81ef017a 0x40c12b8865008e) (w 0x2f40c98460817b 0x2f616b810304ae 0x199438d81c30ef1 0x1494416874b0c5a)) (q (w 0x20643f981590b2a 0x153c2c08585044e 0x2f40f3880903c2 0x21ec16b8047103a) (w 0x11e3e187f703a2 0xe3a05ec43b06c9 0x55616a810390ee 0x1f0a034c0690455))) (q (q (w 0x206a0aac81b02aa 0xaf438981e58ebe 0x1c1c37141e78f72 0x207440c87e90b2a) (w 0x79c40287ed0a8a 0x157416182eb03a2 0x202440d86d70fe6 0x1f7c3dc82bd03ca)) (q (w 0x2f422e41e58efa 0x95c15e82c30326 0x2f640d81e5101e 0x204a0c9c2010431) (w 0x221c40781e586fa 0x239423f81ff0cca 0x19c3148613041e 0x11743f983570a56)))) (q (q (q (w 0x221421d81eb1282 0x1cc431288030002 0x11c3be87f7022e 0xb0415b84f90f72) (w 0x1b7a0f3c7c30fbe 0x221c07984ef0f4a 0x184c472847f0eea 0x11741ab852b0c52)) (q (w 0x221421d81eb03de 0x13e43dc88030002 0x94412d85fe81e7 0x189407941eb8472) (w 0x1e743ef82b70582 0x1f0c023877d03ce 0x132c26b40f38fee 0x1b7c40c80d10f4a))) (q (q (w 0x1aec2ba82cb13c2 0x18bc21d851f03de 0x24e444088030002 0x2f407987b90efa) (w 0x206c3e1804702aa 0x7fc10440f38fee 0x64e033819283cf 0x1b5c2ca81e7101d)) (q (w 0x47c0c987f313c2 0x138c1a641938a9e 0x1ec409280a7078a 0x1b9c3f440a78876) (w 0x8643ca868105fa 0x1fcc16580670212 0x64c401843b014e 0x198c40c82870fbe)))))))) (q (q (q (q (q (q (q (w 0x1ee40ed881d0c5a 0x10ec4b140a78a9e 0x64e1c383c7024b 0xa1c40e859503cd) (w 0x15fc40788190526 0x64c3f989e10eba 0x29c16086270fbe 0x29e3dc81d10a9e)) (q (w 0x12e40c9c3850f29 0x10f420b4201891a 0x203c100845b0396 0xa1c1dd859503ce) (w 0x14341b983a283cf 0x79c404883306b2 0x18a440e86631032 0x74416087df0f3e))) (q (q (w 0x1df4053862f0f72 0x2541ee851283cf 0xfc0b481a304b2 0x6240c68461015a) (w 0x1e743ca81b50972 0x1fa418b873105fa 0x86434086e70672 0x198c40c82870abe)) (q (w 0xb043cf8629103a 0x79c3f980670c5e 0x2f40798805014e 0x11c3be81550f72) (w 0x206c0e887b10f86 0xbdc35340478fee 0x206440e82870abe 0x1fba04ac6630cbe)))) (q (q (q (w 0x207440c82f7050e 0x18a42cb854f0aea 0x157c17b87ee814f 0x197c40c881d050e) (w 0x96c12b80a70cc6 0x34401781f503e2 0x29e3dc82a703a2 0x7d204ac0670129)) (q (w 0x1e5205ec0330a5e 0x2f423084b908be 0x19c05380950c52 0x2563dc82a703a2) (w 0x1184419803303e9 0xd64347851c814f 0x29c01781f50af2 0x6141ac81f4814f))) (q (q (w 0x1ee41a383730746 0x12dc40e84a9082e 0x1df404a87f3014e 0x22fc3884095854e) (w 0x18bc316834713c2 0x1fa438840f3870e 0x278445f881882ab 0x6261c386291142)) (q (w 0x1a1c0fa801b010d 0x206416f8673002e 0xcd431c859304fa 0x6ac19d82810fd2) (w 0x62431381551116 0x1ee4153881501e6 0x25f43b588910dc6 0x1b54355817902ee))))) (q (q (q (q (w 0x37417a81d10566 0x175a00bc77d0f2a 0x5c262881d068e 0x5e24687b9054e) (w 0x11c44b083f50699 0x1e5408784b10986 0x1a6c21d845f0282 0xbdc480401b80ce)) (q (w 0x117c3ca84c5103a 0x12340e8801b010f 0x5c3f987b900ce 0x21a00dc81b0efa) (w 0x1ee403381d1091a 0x206c3be80170fe6 0x254c2538504810f 0x50407080d5023a))) (q (q (w 0x21c34d87290286 0x1f9c40a801b1006 0x1fcc3dc8067091a 0x254402877d002e) (w 0x34414c40179036 0x119414c401b910a 0x20142af806703a2 0x21e3be87b9012a)) (q (w 0x157c043801b1005 0x1df43dc81d100ce 0x208a00dc0171036 0xa9c16d40878066) (w 0x6c40c85750c5e 0x21c0fa80a70fe6 0x5e40d82a7002e 0x259200dc57503d5)))) (q (q (q (w 0xcc04ac45d0876 0x11f42d440a78202 0x15d41fa84590cca 0x18bc2388961017a) (w 0x25940fa89990876 0x18b415384f9014e 0x20743a48794814f 0x95c33e82f705ea)) (q (w 0x2f615381f104b6 0x6c40c82870425 0x7fc05e86d30d02 0x1ee40e88791101e) (w 0x6e15381f103ea 0x1ea205ec1b10319 0x6dc0a880af01e2 0x177427688b8815f))) (q (q (w 0xcbc4e482cd110e 0x3561ac851b029e 0x17643ca88bd0e21 0x27240a885d501fa) (w 0xbd43eb81aa81c3 0x1de407081b10f2a 0x189c3dc80d5015e 0x157c0eb40af89b2)) (q (w 0x1cc43618711050e 0x1e7409480ae81ab 0x16f41ac87f301aa 0x188c40784d907f6) (w 0x94412d82590036 0x7440fa81f10472 0x29c3ef87b9054e 0xcc092845c814f)))))) (q (q (q (q (q (w 0x29e3ef80a70202 0x197c25b80870035 0x21a00dc0a7100a 0x2be08080270ff6) (w 0x6b440c82870351 0x1cc43718623101e 0xcb4155879d1122 0x207440182f70876)) (q (w 0x20143ef801b0c4a 0x7443dc8017014e 0xb6408140179036 0x29e39886c28037) (w 0x6e00b801b1035 0x35631482250c59 0x201425c827312c5 0x1b7c026896281c3))) (q (q (w 0x116422d803f0182 0x1ec428683dd087a 0xfe40281bb0cc6 0x1a4c36f83d70639) (w 0x2e4070809f012e 0x6ec0fb803f016e 0x119c404403f900a 0x5f43bc803f03c6)) (q (w 0x25f418b86e30ed6 0x1f7c15586b31122 0xa9c0e882230442 0x207417b86631032) (w 0xfe06a88050cbe 0x26dc2ca877f0b41 0x25e17b8877101e 0x25f42ca876b1115)))) (q (q (q (w 0x21c1558809091a 0xbdc04b803f03d2 0x198c32f8819103a 0xfe06a81d1100a) (w 0x1fdc019802f0129 0xd244768504812b 0x15442d085270bca 0x1b5442c86d30c82)) (q (w 0x25842658424812f 0x1eec09986c70f2a 0x1443ef86df0632 0x1f9c40a8097101e) (w 0xa0c13f86d510b2 0x25449d88030876 0xcec19a817d0ef2 0x199444886e303a2))) (q (q (w 0x35401f84f90bb2 0x1fdc40d8047002e 0x1fcc4ef8778812b 0x7dc36f889d0122) (w 0x221404387bb01a2 0x1e544b284c50876 0x1764332809505ea 0x13e43be80d5054e)) (q (w 0x206c00b801b007e 0x1a8402388090fee 0x4d436f40878daa 0x71c3f940918266) (w 0x2444b088610996 0x91411b86cd051a 0x25621d881503ee 0x10ec019802f08b9))))) (q (q (q (q (w 0x16ec4a28502812f 0x96c4b084710996 0x7dc04880950472 0x10ec3ef8319012e) (w 0x160410582a712ca 0xcec131827b1032 0x21c38882f711ee 0x1b5444888590dc6)) (q (w 0x11c00b803f01aa 0x1e5201fc7f71036 0xbd4068881d1112 0x74415582af05ee) (w 0x207436d8794810f 0x182415582f705ea 0x7dc12d8257010e 0x1182043c2a703a2))) (q (q (w 0xbd440e8795098a 0xcc01782ab05ee 0x11c0e8803f010e 0x2444b140338fee) (w 0x11f4277834c807f 0x10ec44289610eda 0xea41fd833e810f 0x130c1e583d5021a)) (q (w 0x13b41a6888708b2 0x2584043822309de 0x1894401843b0c5e 0x15ec00d82a7007e) (w 0x5c01981e90fbe 0xce40d87f7008e 0x22d440485510e3d 0x11641a4888501a2)))) (q (q (q (w 0xeac1c5403f8876 0x1cac35188f1027a 0x155420785030e66 0x2214068803f0fe6) (w 0xfe21d84590692 0xfe4043c2390ba9 0xdfc2c8854d03ee 0x132c01f880f0ae2)) (q (w 0x1eec36f87a50fc6 0x24e4401843b012e 0x197c32e8711100a 0x131431c82a703a2) (w 0x5c40d80d50efa 0x29c40e40178036 0x5e3ce81d1002e 0xacc44886e30245))) (q (q (w 0x1df406e81d105ea 0x6c01980170f2a 0x5e49e87f7008e 0x11c423e83f5110d) (w 0x11b200dc43b0046 0x11ca019c54707f2 0x1e5201fc3f707f2 0x12c16640478962)) (q (w 0x130c258800c8097 0x2561be8646801b 0x6204fc0b30ef1 0xc643654019887e) (w 0x5b40c640a7851a 0x76438f40b7830e 0x15c419f815e81ab 0xb6c32f86290b02))))))) (q (q (q (q (q (q (w 0x67a070c82b05ba 0x200440e40f38a36 0x40e17b82f50f2a 0x43621f80f708b5) (w 0x47628d818102f5 0x180c22e850f064d 0x3241e388ca8247 0xd8c0ac83410742)) (q (w 0x116c3c1850f02a6 0xd5c2878460824b 0xd143f888cb06c6 0x4960928611087e) (w 0x49405782c70245 0x21f44c58950815f 0x1f1c20484030d92 0x1ccc49782490a0a))) (q (q (w 0x1a8435188350dd2 0x167a091c4990d36 0x1ac44c3863b05f6 0x1264204840f0806) (w 0x49641a809d0e82 0x1bac124831b0671 0x262c09285050e66 0x49624c8835125e)) (q (w 0x1ca428287c710b9 0x4542e482e5024a 0xd4443880ef11aa 0x11c2077c4990246) (w 0xfc41db41238256 0x4964f182e3075e 0x1e6a094c16b0a05 0x5d4316414f86be)))) (q (q (q (w 0x51c1f6847282a7 0x556273895f0a22 0x16aa0b5c0670f25 0x13bc09b416d8856) (w 0x4d40998194826f 0x4bc16d41758046 0x57c07a869082f3 0x197c41580e10526)) (q (w 0x70428c40e183b6 0x5ee251838482bf 0x26aa0c0c5810f89 0x164c3b841898df2) (w 0x15240278926832b 0x120c309404f8a8e 0x67e06080c508de 0x11fc00d80c90c25))) (q (q (w 0x10ec0cf845b08ba 0x169c192401b8a36 0x17402b89528193 0x68e0f48174833f) (w 0xbec11b859b0b8d 0xfa4133892f0c76 0x21140ce865b0c36 0x1ca439386af106a)) (q (w 0x137419485010e66 0x6de09788b8833b 0x19c02a80050725 0x15626e89a0800b) (w 0x152a0e3c12f0e69 0xddc28d856504ea 0x235a0f3c5d10baa 0x15840f241eb875e))))) (q (q (q (q (w 0x146c2b3844883cb 0xdb426588f483eb 0x1d2a0fbc47108de 0x3041a141ff846a) (w 0x8064ad87a512c2 0x82621d8603110a 0x1d2a0b2c40302c9 0x16542ac85e7120e)) (q (w 0x84e13b85d4841f 0x89628d85670b69 0x89e01683d306cd 0x61a115c09d113d) (w 0x110c35b8471018e 0x152c1cc80f2818f 0x146c2bc821f0446 0x8de220891a830f))) (q (q (w 0x28e051841d0165 0x3ca122c8870a65 0x146c44382450b66 0xf4c1fd42578ac6) (w 0xf0c43e425987b2 0xcec19a864304c6 0x52124c249125e 0x562d283251312)) (q (w 0x24da08ec5630239 0x13b40db42638ace 0x136220804c836f 0x48a133c65f0525) (w 0x161c0cb41238886 0xce1be8032832f 0xeda008c51b0021 0x4240564273875e)))) (q (q (q (w 0x9d62ae8520815b 0x292124c92b0491 0x29605c80b104da 0x2c6421825f016d) (w 0xe8a12fc4770c7d 0xee41ba85cf019a 0x46c2c1426d8ade 0x26ba08dc1430282)) (q (w 0x34c09e42778812 0x46c02e80570f4e 0x123c24c86b1075a 0x160c4ba40d3892e) (w 0x46c02e805705ca 0x2400780848237 0x146c2b28856810b 0xa4e07a8836851b))) (q (q (w 0x21da14cc5750f89 0x67c2fe42bb85aa 0xb1e27482088587 0x26d2169c57f0f89) (w 0x15742ef42dd8386 0xbee0c488c885cb 0xb42184c14b0a31 0x1ad2168c531088a)) (q (w 0xc5e2ae89190456 0x5a60b484ad0915 0xb341d7800711f5 0x1d6a18cc51b05c6) (w 0x78c05b431b891a 0x2c41fd8535044e 0xbac18d40b78a36 0xc7627481748637)))))) (q (q (q (q (q (w 0xbbe03382ef0285 0x229435f87690cd5 0x14fc1b8889f0dde 0x25642058405007a) (w 0x17c427885e9027e 0x1a6c35a86f70e96 0x15741158595050e 0x119a01ec0670696)) (q (w 0xd3a09fc6410ece 0x124c225432586f6 0x1cec09f88a505e2 0x266c06c82650a46) (w 0x156c35a874b09e2 0x36603382870b2a 0x3ca09fc56f09b5 0x7e40e885910b62))) (q (q (w 0x23c447f82171232 0x8044c7421780ce 0xbf406142018876 0xbf424f81a48187) (w 0x220c10b874c834b 0xa1c20784d90b7a 0x4542c142658abe 0x1ac40cf81430282)) (q (w 0x9dc0b28871075a 0x92428241158f8e 0x34a0b2c49f05fa 0x10841e040cf819e) (w 0x4a0cfc51b0c6a 0x19b2009c04d0646 0x13940b442498876 0x15ac1bb818482d3)))) (q (q (q (w 0x1f7424c81fc84ef 0x1f143e7892d0822 0x8c3b984cb0baa 0x52c0a681450172) (w 0xebc1e783c905b6 0x3b4299834906ce 0x7c411c825104b6 0x1f244a3802f0056)) (q (w 0x158c28d80d11126 0x1e12011c7cb0f42 0x1f2c4a383610162 0x10bc28683810412) (w 0x28c05c82e30a12 0x1bac0be87730376 0x1e5c102821f0ed6 0x19944948011056a))) (q (q (w 0x8e43c887a10fbe 0x164c21088430fb2 0xbdc0f1853504aa 0x158c28d85b50fba) (w 0x463af82d51296 0x3cc29a835f0b71 0x25b2015c5630a36 0xae42e088cf0412)) (q (w 0x1e84254843d08b6 0x158c2a482e7047a 0x199410d85910a36 0x28e3ef875f0f22) (w 0x53c2c980d1047d 0xbdc0518541048a 0x252c3c887dd0cca 0x16441fb81d105aa))))) (q (q (q (q (w 0x158c3af821b0a92 0xf541de40a38a36 0x6c3dd8541048a 0x24ec3e684490372) (w 0x16442a483f70146 0x1e842b1851b0436 0x98c3af82d505b2 0x6e406286128147)) (q (w 0x1f34224843b110a 0xac322864b1276 0x146c13180a30a6a 0xae00887910ac6) (w 0x79c221817108d9 0xd9c0dc818706ee 0x158c28d84490ebe 0x1504344803e8147))) (q (q (w 0x62c0c680cb046e 0x1f24207876f0f0a 0x24018835d005a 0x1f3c22483b90146) (w 0x197c4b5864d0c96 0x14d41a483d10b72 0x1e442b1851b01e6 0x1f6400888d905b2)) (q (w 0x1d7c16a802b0f96 0x22a40e986d48147 0x150430980cb055e 0x252c2d786450c96) (w 0x21240b0808c818b 0x2cc3b984a100c6 0x14cc1b38227077e 0x10d4221840f018a)))) (q (q (q (w 0x11242b981b90f92 0x19e432f896b0f9e 0x1f6446c87910faa 0x1f2c16c85770fbe) (w 0x74416a894b0056 0xfdc110822303d2 0x1644173827904c2 0x1d7c051821b0a92)) (q (w 0x1f32062c51b0ac6 0x24cc3cb861d063a 0xbdc15988910dc6 0x7a406287dd0cca) (w 0x1f2c2bb80a303a2 0x1e443d087df0056 0x1d7c16a894b05b2 0x1bc41bf896c8057))) (q (q (w 0x10f42c886130546 0x914131821b033e 0x17cc2e587cb0a6a 0x1f743e783b91242) (w 0x197433183c10fbe 0x23644a580110056 0x1e842b1851b05aa 0x19ea008c75f0f22)) (q (w 0x8e406685d507fa 0x28e33287908057 0x3161bf804b0135 0x1504443801904ad) (w 0xcc3d086f10036 0x158c008843b018a 0x25c34a401b8a36 0x6e2b1851b0036))))))))) (q (q (q (q (q (q (q (q (w 0x198c2f983b90f9d 0x3b2019c5630a36 0xcc2dc82390baa 0x1e44079853507a2) (w 0x158c00382cd06fa 0x3164b580110a36 0x164c01983030fb1 0x7bc0f6894b0ee2)) (q (w 0x1e442b1851b018a 0xce3ee80110f66 0x6540d488530569 0x1cc447088d3054e) (w 0x268c2af82870f2e 0x81c33186f10fb2 0x15243e7823903f2 0x158c28d83b901da))) (q (q (w 0x1f743d9875f0f22 0x444b588930f92 0x270405840c58066 0x8e400f8771037e) (w 0xdfc17384f90de2 0x146c18c866506fa 0xcc44987910ac6 0x25ac00d8023018a)) (q (w 0x7e3af801105b6 0x85c3cb86e511dd 0xa9c0dc88d31346 0xc64332801f06fe) (w 0x1d7c3c885630fbe 0x157c2ec80330036 0x25ac44987c90f66 0x443d982870022)))) (q (q (q (w 0x2c60d08174803f 0x1e5c3c282c1057a 0x4e4077816b05b6 0x1ecc3ea87a10cf2) (w 0x1e5c05887848197 0x69c1b080230cc2 0xf3c06588d3054e 0x14d41a4822706ce)) (q (w 0x17cc3ef87cf0a66 0x31400f87d90cc6 0x1f2400d87cb0066 0x146c3ee896b1126) (w 0x1d7c3c887a10ac6 0x131c05e401f8022 0xfc2a0878504b2 0x6dc2708023118e))) (q (q (w 0x1dec4be82a7025e 0x8c4132875511a6 0x25ac44987c90abe 0x1e5c28d83b9088e) (w 0x443d982870112 0x1f3c32e87d90656 0x1f7c3c8875f0cbe 0x1cb2011c563003e)) (q (w 0x63c3e4855f081e 0xa1c28d88d3054e 0x1f6419580110f66 0x1f3426a875f0cba) (w 0x1f3c01187cb0036 0x7c3ef87910cbe 0x25e42a0401b8ac6 0x146c1ac835504da))))) (q (q (q (q (w 0x197c3e785630cba 0x8c3e58791003e 0x1f24132801a8047 0x197c3ec87cf0046) (w 0x443d9801f0cba 0xa9411b40118f22 0x64400a82ce8037 0x541f1401f844a)) (q (w 0x8e0ae833a802b 0x1d8a019c1671071 0x16f4207855f08f6 0xfe2b1851b0772) (w 0x22620782870045 0x482058c5b90ee1 0x8e417340bd8cbe 0x32e17b8382818b))) (q (q (w 0x21fc18588270371 0x58411740ed85aa 0x48411586e28243 0xd2c20788a3092e) (w 0x140c11587288243 0x15dc3ef840f0242 0x1f443ea86791296 0x23743bd41218022)) (q (w 0x21bc20385028297 0x1ba4399822f081a 0x132c09e86a10d46 0x1834430846d021e) (w 0x23642bb894b024a 0x1bd43ef826906ee 0x15c4008896b10ee 0x1f3c3ec87d50cf2)))) (q (q (q (w 0xb54090414f888e 0x93a090c87711ba 0x4843e4415d8932 0x4863e787d9029e) (w 0x140c1a482350e51 0x82421d84cb08b2 0x17740248996829f 0x16f42a687970ee6)) (q (w 0xf2410281190942 0x6e4068820f075e 0x180c22d836907a6 0xa4c207838708b2) (w 0x1f343e880c30f0a 0xee42de820e8093 0x12340a780490c1a 0x1f742ca82f70196))) (q (q (w 0x21dc16a894b0016 0x4843e584890ef6 0x443e885590ae2 0x1263e787d9081e) (w 0x8bc02880bb0b91 0x15c02e86eb0ee6 0x23cc0f5873300c6 0x132c1a483690a06)) (q (w 0x19e410484590c06 0x21dc16a894b0faa 0x15c4244877b070e 0x103c00887d10ab2) (w 0x14621d87df0f9e 0x1c9406e86a312dd 0x24942a087850e66 0x123426084c5095e)))))) (q (q (q (q (q (w 0x259c3e6843b00a2 0x1dec3ec800b0092 0x252c3e785710912 0x4843e5887705aa) (w 0x37444487848093 0x1fc3b9405181a2 0x2ee2008415074e 0x15343cb85bd00a9)) (q (w 0x1adc0dc8205113a 0x140424688850c06 0x1a6435188450e66 0x2ec39f84cb0876) (w 0x21c3d1405586ee 0xbac102890f0a9a 0x1a4435b80e70372 0x12bc27688850f2e))) (q (q (w 0xe9c1ad83ef0a82 0x15409d80530d72 0x1fd439f810f00a2 0x1f3412583770876) (w 0x1f64008893b0fbe 0x1f3c2b884890ef6 0x1f2c43b82d51296 0x199402487c90242)) (q (w 0xdaa024c5710c52 0xb41e98343087e 0x10bc1d383a90172 0x113a02ac87900fe) (w 0x1f2c043c57712e2 0x2ee30e87cd0876 0x150c1d382e7009d 0x2ec03f842f00aa)))) (q (q (q (w 0x218c0be87730376 0x1dac3b287970dd6 0x165417b82b51252 0x197c3ef894b0fba) (w 0x21dc31488dd05aa 0x1f442b8800b0c1a 0x15602487d90022 0xf4c4e0829306d5)) (q (w 0x10bc46880b90686 0x23f442f87ca8173 0x181c0b4854110d2 0x2e4147804f02ce) (w 0xd241ba83250376 0x1fc21783a70752 0xf1401b8540809f 0x13c3c284810f96))) (q (q (w 0x150c1d3837505ce 0x1dcc0dd807f085e 0x1e5c375886302fa 0x119c494876b0eca) (w 0x165402a85710016 0xbdc3ec80110fa2 0x6cc3ee82d51296 0x15c431787df0092)) (q (w 0x20343c240378296 0x1f2c156817301a2 0x1d944be8863010e 0x165417b82b50ed6) (w 0x252c314865f0fba 0x21dc16a82d911b2 0x1f640248055006e 0xde00885710fa2))))) (q (q (q (q (w 0x1184175834908d1 0x1e5c0da8109015a 0x1a8c18a89a90f0a 0x1f442ca855b0dd6) (w 0x1ecc1438067070e 0x424376808a8093 0x148c1a4846101a2 0x18e42ad80490e7a)) (q (w 0x1ecc14387d10b2a 0x1bb439881268093 0x1f3416382e10f2e 0x1f442ca86390092) (w 0x12e41c287848093 0x16543d98049091a 0x23c400240498fa2 0x9d44d5869f0e9a))) (q (q (w 0x156c000840f0186 0x1615380670b2a 0x25dc00280490f9d 0x111c3d987d10cf2) (w 0x119c4298314809f 0x13a02ac6ed0f0a 0x443ec80370016 0x1a2c14981b8809f)) (q (w 0x1f24446875c80ff 0x2452043c4f9009e 0x1fc22d81cb087a 0x15403fc1090972) (w 0x21c3e782db050e 0x1f4431c804f0f92 0xdc3d987d90022 0x1ebc16d404f8272)))) (q (q (q (w 0x1ecc0d987cf0fbe 0x1f7409c8011006e 0xafc1194055809e 0x197c1338249102e) (w 0xb6c3e680010f9e 0xdc3d980551276 0x13c3ee81390022 0x202c04c8784809f)) (q (w 0x1f443ec80030fba 0x1dec46989670f9a 0xdc3d98011009e 0xbac4858984809f) (w 0x103c44c80e90ea2 0x1f6400187dd050e 0x267a02ac7cb0fa2 0x1502043c2eb132a))) (q (q (w 0x58c49f80a5011e 0x1ad417280650ee6 0x1f3c05e80870e06 0x5140a481b900aa) (w 0x4c40bc812b028e 0x189c4e5828705ae 0x1ecc3ec80030fba 0x1f4409c88d3006e)) (q (w 0x156008804f0a7a 0x150425d84290a31 0x1962043c1c302c6 0xbac4cf8593097e) (w 0x1ad441687030de6 0x21c3b980650432 0x1bfa043c1d9017a 0x22e03287bd0552))))))) (q (q (q (q (q (q (w 0x6f40a880530aad 0x344074808b0ee6 0x15404387cf1132 0x189c2b789cb12e2) (w 0x13c3e5855b0a7a 0x1f7414381d905ae 0xdc3d987d90006 0x443e8813911a6)) (q (w 0x137405480e680ab 0x5442e481790f2e 0x6f42ab805300b2 0x34406d80eb01d2) (w 0x19e43e489711132 0x7643e5855b0faa 0x21e3d982870fa2 0x149c3cb88c50e79))) (q (q (w 0xe941b78349038e 0x156c043837700fa 0x1f7c14381d905ae 0x1f74314865f0f9e) (w 0x4e446987b30006 0x60a043c0110fa2 0x183423684710292 0x155a045c7ad06ee)) (q (w 0x22c3e4897100ca 0x197c3e780870ee6 0xa1c3ee80550c52 0x4e446981d90006) (w 0x1f6401b87b30ab6 0x13c3e580110fa2 0xa5c0e8882080ab 0x1af44ef891901a2)))) (q (q (q (w 0x1f7437f865f0d46 0x252c2ad83130b1e 0x21e143877b0476 0x1e2424689db0d81) (w 0x252c033816f052e 0xa1c3e8877b0476 0x19c40a1408b8f66 0x74418b408f81a2)) (q (w 0x23c0b7808b052e 0x1dcc143894b00ce 0x1ecc3bd823b010e 0x10a4397408b8fa2) (w 0x7040b187370a82 0x22c3ee803d052e 0x1dcc3e687d50cf2 0x252c00087cf010e))) (q (q (w 0x1f244b8877b0476 0x25a2045c7d10f66 0x13a4183883f010a 0x24c25e8513031a) (w 0x12a042c1c10852 0x139c04a84730c1a 0x2142a0408f86fa 0x25642008188810b)) (q (w 0x1aa4271836d0a26 0x7040478085095a 0x165401e80d1052e 0x22c32f86270fba) (w 0x43e780870ee6 0x1f244b8823b1296 0x1ecc2ad87d50cf2 0x443e887d9006e))))) (q (q (q (q (w 0x1543bd804f0f96 0x31c3c240858f9a 0x1041e981b902f6 0xe9c09f81850b2a) (w 0x141c28487dd0a82 0x6cc4d2808f0a16 0x15bc3d980110fa2 0x18341bb847108da)) (q (w 0x1f3a043c7ad0eba 0x1dec042808712e6 0xdc3d987cd00aa 0x13c3e580110fb2) (w 0x1562ad82fa809f 0xc6a027c967009d 0x19dc0e0863d01a2 0x3643c288350456))) (q (q (w 0x1f5433c859502f6 0x1f4411d894b0696 0x103c3e784050f66 0x1f72042c4130ee6) (w 0x103c3e7808503b6 0x43e740858022 0x152043c93b03b6 0x21404387dd0b2a)) (q (w 0x443e8823b1296 0x1b5c3e440858f66 0x13c3ec8037010a 0x21e001894a810b) (w 0x3ec3ad82eb024d 0x12342518785037e 0x1b62045c7d10b2a 0x252c398808b129a)))) (q (q (q (w 0x76c3ee87b30006 0x1b3c29440938fa2 0x1d9437587190666 0xa1c04586d90ed6) (w 0x1f443d9855b0e62 0x24c06881db0fba 0x24c43ee8797010e 0x1f643e8800b03b6)) (q (w 0x25c4042877b0f66 0x13c4b387cd0dae 0x1e5a043c011006e 0x3e40dc408b825e) (w 0x11c40ac80938262 0x1dcc1b681bd0246 0x1d8c3de838d00a6 0x11ba052c40f0ab6))) (q (q (w 0x20a426584dd0116 0x103c44d8785014a 0x6c43ac81748117 0x132c26e8797025e) (w 0x5640498156814b 0x1ef40298773037a 0x1e1405288290ec6 0x1f7c04584431136)) (q (w 0x25c404387cf081e 0x259c3e686d70f92 0x156c00580850ef6 0x1f443ec80370f66) (w 0x1992042c04f0022 0x66c4a540879016 0x1b643ee84cf0596 0x20d404387850fbe)))))) (q (q (q (q (q (w 0x180c24685010e52 0x4bc37887970202 0x443e881310256 0x1f243ec87cf081e) (w 0x13c316862f0dae 0x21e04287cb0876 0x10ec4c780f10de1 0x233408083108117)) (q (w 0x1b5c008809b0116 0x13743ef40938876 0x24c09780870f2e 0x13c04287cb0f9e) (w 0x144a5408792d6 0x1ecc3e886790006 0x24e09a809a800b 0x21c3bd80050f91))) (q (q (w 0x1f6402786d70f9e 0x160428011006e 0x252c34f80510285 0x143ee800104ea) (w 0x1f4449d87cd0876 0x1ecc03387d90022 0x1f24043877b006e 0x13c04287cb0dae)) (q (w 0x2c02440058f9e 0xc4a586d70f92 0x1f7401b87b30fb2 0x2143e5800503b6) (w 0x12600887d1009e 0x1243bd8875015d 0x18bc3ee80031296 0x1f2c00281db0c5a)))) (q (q (q (w 0x1f643d9804f010a 0xdc00580110fa2 0x22943b4863c800b 0x1b72005c595113e) (w 0x250a01bc2ff01ba 0x12636a88a50932 0x13e2b783770249 0x43c09481050481)) (q (w 0x11c2028c06703ee 0x57440e4085803a 0x6b400240878fe6 0x2a60ec82b0814b) (w 0x20243f9823b0ef9 0x2943e740ad8f72 0x109c25e89ce814b 0x784000877a815f))) (q (q (w 0xbdc4a5861d0173 0x112c45287690c7e 0x29424c80050ad2 0x443e887cb0696) (w 0x40404540bb8fbe 0x6dc04d87250d4a 0xb6c0d3879702f2 0x1f34317843b0fbe)) (q (w 0x15a400882a712ce 0x82c1c380a5000a 0x2e44a5408b8176 0x15a4045801112ce) (w 0x1eca045c0a5000a 0x1eca05dc08b0296 0x1e12061c08b10ee 0x1bc426580f50e8a))))) (q (q (q (q (w 0x24c3d08175131e 0x1cc11440938876 0x256c3b9801d0536 0x240c48284cb0822) (w 0x24c3018097091a 0x10ec3ef81a70f2e 0x24843e589670f9a 0x30c16a894b05ee)) (q (w 0xe1c04587b30176 0x4405280050ad2 0x10642118540803b 0x1ecc05c82da80e7) (w 0x5242a08777043e 0x1cc09f891d06a6 0x15a431780a50022 0x1f343e4824b000a))) (q (q (w 0x444486894a8117 0x13b43cb8731034e 0x111c39f808b08fa 0x1f243e687df014a) (w 0x43c0ce408b803a 0x73443087970802 0x11d41d9844109da 0x12641bb87d50cf2)) (q (w 0x4cc37840938f96 0xcbc37840978082 0x25c238860d0886 0x247413b827309ea) (w 0x15a4008809300e6 0x1f7c1bb80a509f2 0x1400e87c90f9a 0x87c48e40118116)))) (q (q (q (w 0x1104025857300e6 0x11cc236862f0c1a 0x15a43e683770022 0x259c00e87c9000a) (w 0xec40a682da8023 0x170c3ee401d808a 0x1894002c0050022 0x332022c8030023)) (q (w 0x472025c3a70bea 0xd2439180c90c0a 0x1cdc057834c80e7 0x20642b48663011e) (w 0x19044028529037e 0x1141a586d30092 0x2b405487950042 0x147c2ae834b03b2))) (q (q (w 0x16e2010c20b0fe6 0xf442f98319018a 0xaac0e880f30a6a 0x82c223879105ee) (w 0x4742b1851b0c72 0x201a024c0211012 0x126408e87910be6 0x844048299100a)) (q (w 0x22e02486d5114a 0x1efc3bc84130bd5 0x3cc0f880270166 0x9642c983d1079a) (w 0x9bc13c80b10ee2 0xc64173855f0472 0x1b4c3a7808b1032 0x158c08e85bd0092)))))))) (q (q (q (q (q (w 0x18e401088090a36 0x82c15387f3088e 0xd34004801a8043 0x173c3b885af13a2) (w 0x6e28d8239047a 0x175416683af13a5 0x52013c51b05ce 0x47400d80270cba)) (q (w 0x5602284470ac6 0x9ac2d185c51091 0x1e7419081d70f82 0x1d1c0a8810f025e) (w 0x1de40e485c9037a 0x16406880db0c66 0x2264029806500be 0xa9c40a86790aae))) (q (q (w 0x6e14381d90aba 0x1de417580650e39 0x273c1a683dd0f6e 0x157425f81bf02aa) (w 0x9e0ed865f017a 0x201401386330e3d 0x170c40c82870036 0x1c8c056855d03b2)) (q (w 0x8440e80151012 0x1fcc022853d0416 0x1ee200ac005054e 0x2a00dc01511ba) (w 0x68a005c0e505ee 0x2dc3ce894709d2 0x146c37181c1103e 0x12343ca88910ef2)))) (q (q (q (w 0xd8415684a11012 0x1a0c17b800b0e2a 0x6c3be80e50f3e 0x1fcc02284470f62) (w 0x1ee42b88005054e 0x202200dc5d9002a 0x20142ec80870146 0x216406740218036)) (q (w 0x1d343a986a311e2 0x1de2013c6790eaa 0x44c16140498942 0xce409e8143063e) (w 0xbb417986eb0d46 0x19e42f680230eaa 0x277c04f4023881e 0xf2417386a104f2))) (q (q (w 0x25ec1b385910daa 0x7a4110821b0446 0xfec29a822703a2 0x15c43f984470a36) (w 0x1ee446e877d01ca 0x9c2f74059802a 0x202439185591146 0x103c40a85bd00b2)) (q (w 0x39400285d90fe6 0x6c40288dd0efa 0x17e00a87b910ee 0x195c17580bf0899) (w 0x1c8c30388a3091a 0x15c402f84d90772 0x1df407287f3081e 0x8400d880511ba))))) (q (q (q (q (w 0x17c2010c0150f72 0x1c8c2ac88a3004e 0x8c2de84d91012 0x1df407280210b26) (w 0x6c402840f11ba 0x1ee43f98815000a 0x24d401c401b802a 0x228c29180270e76)) (q (w 0x136440487230ab2 0x118c40a86790a7a 0x1fcc2078005008a 0x9c2f3402181ca) (w 0x103c1a585591146 0x84c05085d48047 0x43c1ed879d0996 0x4f406981150a06))) (q (q (w 0x205433c86a110b2 0xd9a013c49b0f2a 0x3cc48881af0052 0x25ec1ed81d105c6) (w 0x9c37486d50922 0x111c33c8497091e 0x176400a87b90ae2 0xa2c3bc827f04f6)) (q (w 0x248440e840f0036 0x16f401188090a36 0x20543f980e50042 0x4b40794029800a) (w 0x228c399834912fa 0x8c4048029124a 0x1440a80210b7a 0x8607287f3081e)))) (q (q (q (w 0xa61a483fb0e45 0x1e9c11480530499 0x65c2fe820303be 0xf6c0e882ed0baa) (w 0x1b54248897b055a 0x205433c80270dd2 0x123c24b89210bb2 0x9e20780e51146)) (q (w 0x2fc1f086f70fb5 0x195c1758305061a 0x13641dc88090c0e 0x1dbc2468795004e) (w 0x164c2f180291146 0x394490881d0042 0x9ec00a87b90ae2 0x1de4141827f000a))) (q (q (w 0x1fcc207801b0516 0x9e46e877c8043 0x8600a87b90042 0x8b4346802f0371) (w 0x1ec0e182dd00d2 0x1332017c57105b2 0x207c2dc879d09d2 0x1b8c0e0802b00b2)) (q (w 0x22443ca811d0ebe 0x2c41783611012 0x1a0c17b802f0efa 0x1de401088050f3e) (w 0x143f980450516 0x176400a87b90ae2 0x5c01b04f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,563012082606710825),(2,16711999542),(5,75264155567561922228953141),(6,995412629462950021),(8,16711999575),(9,1013428127752880263),(10,75264155567561920349642793),(11,11073994836),(12,117111143178387),(14,64382642531878640867778697),(15,5192923329041010089933933198516386),(17,153825908923968939090362652776610345984020),(19,1121523312150691864),(20,75264340174654930575597637),(25,61964717119194331721474196),(27,1950127361685168153),(29,16912449591),(30,170159960956095201538446178750666138394644),(31,61151141053020091380794047054001545224),(34,136904701558910),(35,995415928467341340),(36,43525978594580119190446100),(37,77682302498852785398071432),(38,123709756727431),(39,616566683636718961678343635145),(40,532377689335602946719101558809),(42,279807093602250689957939453977),(45,89464348029139843910148101),(56,6789217058628868120709),(57,616566985868128815039738716229),(63,75264155680199747575390365),(64,8523332621290513440921),(65,230),(66,75264155635162099752288353),(67,76169705900866804061577301),(68,34156213174251581256204329),(70,3579091732646768836616),(71,8560329705424642760872),(72,968361341193584766),(74,1040455223410835663),(76,508962286787174429),(77,1040449725516660871),(78,3416405),(83,2271892337939926609580561772380176),(85,1080989268317118505),(95,1878047777884643353),(99,66498853070556997402910860),(100,1085494519158907076),(102,131957436063918),(106,3837377668280903606292),(108,4638725161255325708640665357180290271344402457),(111,702645113209921557),(112,42041886280969409677222251162068484248),(118,9335173997121393369222),(119,2535563673064374704558032568967193),(121,1121523316177797284),(127,2150098843603716459575852614696964),(129,7859258815443112534069),(134,120960574726291),(141,123622995615123215393153049),(142,1121527164602982526),(155,67405547475795967481102470),(159,9187518998432739565764),(169,140754199715892),(175,9445746396615687774353),(178,7708187255893969360900892949757981),(182,77380587593332631518183569),(189,4612194984564613259293),(191,138551150149788),(192,136905372737705),(194,1044949476249747589),(195,75264155698207547941265545),(201,47152756107489195697340457),(210,563003285104361501),(213,175925887311889),(214,136905372786913),(217,1139547610426384585),(220,9798992004),(226,1878069770600489028),(229,75264155657681749908463764),(231,262463237855234218179547938820),(237,139104932864184),(238,169331569106989),(240,136904768397465),(242,1085494519158989007),(245,123160269267102),(249,1139547610023370905),(250,1040457422433755271),(255,1661887643107762244),(256,68916963040793621295284356),(260,999920077985456290),(262,31433842382079911780335624),(264,270242367599198216),(266,8892375589155761168519),(267,8539511007100832527803783011704857),(270,1564830),(275,116561655931021),(289,102266259734690),(291,1441321209106374676),(293,1040449725718405270),(297,1080967826297438376),(303,1711436584253612092),(306,616563963479319867582683881497),(307,9335174029560744943764),(310,616566683636709944032788775009),(312,1040442028196872247),(320,175924880678941),(324,4169450589554852831249),(326,1040457422434017446),(328,596747854320938922644857962632),(330,1819512527802261548),(334,14906410425567597264951),(349,136904701288617),(355,8302025743299115237535),(360,2292093043198753985496359578574870),(361,136905372737737),(369,8855482117502896029894),(371,131957435981998),(372,1022421581635739802),(375,3726625148992582000660),(380,981899631221940350),(384,851279847053607069),(388,77379554481075716126613653),(391,138551150149807),(392,118211795779732),(394,175930249445405),(396,5111761501465298894218081173291176),(402,8560329696077853892743),(407,1044962122310688903),(411,37783101282031964128772144),(414,111225344855152483302244369),(418,950348591616016516),(422,119860593524862),(432,68725181423645),(444,4612194984565083177001),(456,29139004497942),(458,1013431426488451100),(474,8892375604550803300525),(476,9187550532977523703905),(498,119688268305299409180672066),(509,1121526065091354820),(523,1013429776953188478),(527,8892371093253319286929),(548,8560329705974398263431),(552,12544222866020157857817),(580,136904768299161),(590,1585320400316342301),(616,102762421323924269040902169),(635,1026937826452086931),(637,120960709206212),(660,107599010140684363212816420),(683,2292169806059954773563903186337800),(702,671105619348324376),(708,990909029500002437),(709,1135037413527748780),(712,1121523316177813670),(718,12544240884268099248148),(726,77380587593326032367927453),(732,1135039063399170220),(740,1823994134176776196),(746,131957436039342),(770,8892407130847169839230),(795,3394583752915957235732),(809,76473745654667421163258044),(819,1076480171736342663),(827,229254349103172),(828,67),(832,3481897),(834,34156139369251541321482288),(846,8412697195593711812805),(848,3514649),(849,3547417),(850,68916815457832183499653268),(854,3383583),(857,34088887427108),(859,118210788761747),(860,8560329699926145007752),(861,136904567234744),(865,68723637919780),(868,14942340130748496445506),(875,136904701452472),(879,80273342496894),(885,3547457),(893,3481929),(894,1387164214594281513),(898,1153060608063275196),(904,1157562001888608368),(905,8412530502474114867225),(913,1026930674659663941),(914,118211594543254),(924,846777897163235461),(927,1040453574143418569),(935,3481969),(942,140754200355017),(943,136904701681848),(944,9334881263145278742681),(945,99136086640987943144554504),(950,117112082899092),(955,1085494517682479270),(960,4612140922126490574889),(963,9187518998432538239112),(964,3394583752915957219336),(965,140754200436967),(968,140754200355045),(969,3579051193653321211912),(975,139104932921569),(979,14647012062339038109700),(982,9187519004480523280552),(1008,3726481016211246317576),(1039,175925887426591),(1042,3579091739243838619668),(1046,3416421),(1047,1387155418501259289),(1050,3416445),(1054,1261055728110739476),(1056,1139531116677685405),(1057,138554573168781),(1059,3023129),(1060,1819512527668027438),(1063,3416349),(1068,3514721),(1069,23689936944),(1072,1040449725517078678),(1075,194067829268500),(1078,13577312605488242302993),(1081,1139548157295566941),(1086,262470492037476332793191841836),(1090,120960709206164),(1091,1031444175731146949),(1095,1040449724912705683),(1096,3416373),(1097,9187519006129790722216),(1098,9445872508949925167261),(1099,2031736),(1101,4169419077552741883933),(1105,3579082728199984545812),(1106,3514709),(1107,1153058409375244457),(1109,139104932995273),(1115,563000534983155732),(1120,8301863581822666064020),(1121,1139547611097522360),(1134,136904701190297),(1135,1878069771674361948),(1137,95668787273862),(1139,34088417525789),(1140,1017933926738911410),(1147,175930249560117),(1148,71637415128354257066598598),(1156,208915598639157),(1161,131957436039345),(1167,1040457422299799716),(1168,563003285439946777),(1169,34088887427092),(1170,1585329197751697481),(1171,101716705206406),(1176,69823768085953089964859545),(1181,87),(1189,1474612),(1191,1585320401322975249),(1194,68725651185684),(1197,122060220833990),(1198,120960977641668),(1200,122060220833942),(1201,14362329143),(1202,1753214),(1209,564556576932081191195186110489),(1212,139102919499972),(1214,3547445),(1215,136904567070889),(1216,123314344747336099095494722),(1219,12544348975607361216585),(1222,136905372786872),(1223,8412674679794329354372),(1228,968358042658701438),(1233,1040455223410417811),(1234,1040455223679312073),(1237,13577312604388730732585),(1238,1585335794821480477),(1241,208915598770235),(1245,8892375605650314879142),(1254,140754200338633),(1258,1261054628464893974),(1260,6789108968389184987272),(1262,175929444253743),(1263,1261048029516038161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2380030 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1e74420841f0699 0x18dc03181170ef2 0x80c4dd401b8f12 0x6c24685ad0e0a) (w 0xbac17a8795112a 0xd3200dc0e50f62 0x5b43ce83db1082 0x45c4c087950536)) (q (w 0x46c2ce84510ef2 0x1a6c45289df027a 0x6c41780bf0daa 0x1c4400f88090e46) (w 0x19e40728921103a 0x11422388150f62 0x1ee400588190ae2 0x6e00287f3002a))) (q (q (w 0x253c3bc807b13b1 0x7143ca80d10e52 0xbdc24c8361116e 0x230c3af881d0e46) (w 0x1fcc00d877d05b2 0x2c40c80150f72 0x6c0c088048037 0x543dc800b1032)) (q (w 0x1e9c14a82d08017 0xf9436481d501fe 0x19dc4c385291366 0x36404e882d106a) (w 0x38c06b84050816 0x15642ca803d00aa 0x205433c88090e46 0x2d200ac7f3050e)))) (q (q (q (w 0x1de40e083fb044e 0x9e43ca84010b26 0xc542f785e910da 0x244c372874d05ce) (w 0x85c18c808f0b7a 0x207400a8563023a 0x157c1438463088e 0x6b440c82bb0f72)) (q (w 0x114005894b000a 0x12fc0af40158fe6 0x4e406f82ee8037 0x1de4200801a803f) (w 0x19642c9828900aa 0x1c8c00f84bf0616 0x5432f87911012 0x6b440c82bb0f72))) (q (q (w 0x563f9800b1296 0xbac3bc84130d09 0x5644cc873900e2 0xb5c07d81bf1182) (w 0x128c17e83368037 0x1654190801b0f2a 0x24c440e88090f3a 0x1df416b81f30ebe)) (q (w 0x1ee4143855f002a 0x140d688190576 0x252c3f980450f62 0x6f43bc40158016) (w 0x155c029806502b2 0x1e543b080fb03a2 0x206404382871136 0x15a43dc88090e46))))) (q (q (q (q (w 0x78446e875f0a9e 0x2014005894b05ae 0x206200dc7f3002a 0xca00fc80504ca) (w 0x3243c4879d01a2 0xd34039849901de 0x194c14f88e9103a 0x7942e683010486)) (q (w 0x1ec433c801f076a 0x1fcc0338447102a 0x408e85630a36 0x114231801b0efa) (w 0x54402800b1296 0x8c43988a28043 0x153416285bd01a2 0x202439186070c1e))) (q (q (w 0x7d4102844906fe 0x199420780ed0616 0x1fcc02288151032 0x2c4a588a705aa) (w 0x1401087b90ae2 0x6c3be8015100a 0x8c16a898c8047 0x843dc800b1296)) (q (w 0x17cc01f88188043 0x23a41214023823a 0xadc00f85cd00e6 0x1bec3a780230c56) (w 0xa434f80f304b6 0x19c3c981430692 0x158c08e897f0f72 0x252c02287b10a36)))) (q (q (q (w 0x1e5406f87f30016 0x1df400a88050042 0x97c0b240298036 0x13fc388840305fa) (w 0x15c445389250a0a 0x1ca43b480010f72 0x1c5c04e88a50dd6 0x126c014880909a2)) (q (w 0x6c3be80210f2a 0x2c4a58015100a 0x11423186790fe6 0x176449087108017) (w 0x100447c8656802b 0x13fc28182eb091a 0x1a8c4488733105e 0x43c26589d50d36))) (q (q (w 0x1834332886108da 0x111c00a804f0c0e 0x252c27c83770ade 0x1d74022800b0576) (w 0x4ea00ac0270016 0x268c350879d022e 0x20bc07286df0daa 0xbdc3be805300de)) (q (w 0x20740408185074e 0x20144d281b3082e 0x1415d894b002a 0x11400583770ade) (w 0x5ec0638794802b 0x16541e980410dbe 0x206409f8185074e 0x142c284881d069a)))))) (q (q (q (q (q (w 0x6cc04782d30a0e 0x1ee4404856f134a 0x183423688610eba 0x2c1bb80150f5a) (w 0x4e44b9401b808a 0x12cc0c640218f72 0xd343ca881d05d6 0xb447386c30d66)) (q (w 0x1ae40ec832107de 0x252c3ce81eb030a 0x26640a281470292 0x843be82d7025e) (w 0x2184236801b100a 0x1ee436b87ad0c1a 0x118c0028809002a 0x11400583770ade))) (q (q (w 0x61c101804a802b 0x273435d8893051a 0x15bc1bb8015023a 0x244a005c0450016) (w 0xba4114854d0522 0x6e417582050892 0x221406886b71246 0x1e7423e84850642)) (q (w 0xfbc048834d043a 0x1ae43c383a706b6 0x252c002856f0f62 0x92c39f80170576) (w 0x561bb800b0fee 0x116c3b6847d0699 0x1b7c2a686b707f2 0x540378079043e)))) (q (q (q (w 0x18bc39f843b06ee 0x258c00587f70ade 0x3c416d4015800a 0x6e21f810d08b6) (w 0x8616d888f12c5 0x9e03082850421 0x1de2014c25d0b15 0x4218811f004e)) (q (w 0xae28688050cca 0x193c0158271074d 0x3dc3be82c905d6 0x6c01081e10542) (w 0x5c48f80150f72 0x1fdc3ae856f0c5e 0x94a010c0050016 0x249c2a685f704de))) (q (q (w 0x165403f81928057 0x20243ae88190cca 0x543dc8017123e 0xb600587f7103a) (w 0x1ccc4d684d302c9 0x1a8435188350dd2 0x47c0a087950d36 0x1814000830108ea)) (q (w 0x6b430088050b9a 0xe64014802b005a 0x643be876d073e 0x1ec433c81e101ee) (w 0x14c246843f001e 0x6c327881d0042 0x15bc31780150f72 0x5c48f875d000a))))) (q (q (q (q (w 0xd32014c00b0fee 0x12c426188190eee 0xc3c0bf800311c6 0x193c40e80291296) (w 0x543dc801b001e 0x18bc00b891f1012 0x2c3fb875d0ade 0xa8407b82c8801f)) (q (w 0x224437181aa8037 0x40c03e86fd0ef2 0x20242b7862f05b6 0x10fc00a87b9123e) (w 0x3c00d894b0042 0x3e00587f7002e 0x6e03a806b0dbd 0x164c41e88471355))) (q (q (w 0x15f415f80010cae 0x116c06880d51296 0x19942ad8607095e 0xd24171843d100a) (w 0x106c17c842f1032 0xc9410a83a50802 0x18bc3ae800506f6 0x5c48f88090ade)) (q (w 0x543dc800b0fee 0x10bc4bc86648043 0xd6c1d4843105f2 0x1d742b780210372) (w 0x86007800b0fee 0x1624230810b05b5 0x10040d288048053 0x25e440e850d0057)))) (q (q (q (w 0x341e58795069a 0xdec1ba81b90052 0x1de414283a9074a 0xac023400d8f72) (w 0x20743328419069a 0x2644a5402d8a1a 0x1e541dc860f0592 0x131432787110cce)) (q (w 0x20140168639095e 0x247c404850d08ae 0x1ee43bc8285002e 0x6e41bd83a706a6) (w 0x54010800d06b6 0x15bc007875d0c5e 0x832017c00b0fee 0x3542be811f00c2))) (q (q (w 0x18340fc845b01a2 0x1cfc1dc854d1006 0x10e42ad83ef07e2 0x202431c88ab0e22) (w 0x1ee41428017123e 0xdec1d383530692 0x54006835b0372 0x3c002875d0c5e)) (q (w 0xbc00587f70ade 0xce0108779100a 0x116c07e810905b5 0xd34015843d0f2a) (w 0xcc40e86650832 0xd4c3dc8779050a 0xd6c0dc837b074e 0x18bc00a8021001a))))))) (q (q (q (q (q (q (w 0x1fdc2b7800f0eba 0x26aa015c02f0016 0x20642ad859503fe 0xac0d981ad0076) (w 0x6e41bd83a70802 0x84006834906b6 0x1d742b7862f000a 0x1fdc00b891f1012)) (q (w 0x3c00a87b90016 0x14344ae8416801b 0x183419783448043 0x15bc31784590052) (w 0x10c01286de8053 0xfc4306854d08ba 0xb4455843904da 0x8440280290796))) (q (q (w 0x1d743d8839b073e 0xa1400587f70ade 0x3c006801b0ef2 0x9a010c0150f72) (w 0x47c012c2c905d6 0x1dc308877d05b6 0xdec00e86df08ba 0x1409f83a31006)) (q (w 0x15bc31780170f62 0x543dc800b0fee 0x3c006801b0ef2 0x115c012401d8042) (w 0x5416d87b9002e 0x15bc197860f0c5e 0x200c08f801b0ef2 0x1b43be80410496)))) (q (q (q (w 0x1fdc00e835b0dbe 0x14006800f0016 0x20142c9833c804b 0x1c440d986570ab6) (w 0x1d3c3748315103a 0x4ec3ca869f0d42 0x72c06882bf0212 0x92c401811f004a)) (q (w 0x1043be82db0c0e 0xd6c36f806d065e 0x1de41428021003a 0x3c00680530036) (w 0x247c40480150f72 0x142b7875d0c5e 0x3600587f7002e 0x206400f80ab0ec5))) (q (q (w 0x201400687f300ce 0x11e416f887c801f 0xcd413e850507be 0xc5424f89ad02ee) (w 0x17643c5871105fa 0x1ccc140849d001e 0x1a8c42786fb0dd2 0x50c34d869f0d42)) (q (w 0x4242be879500ce 0x1fdc40a8679054e 0x201400687f30016 0x1d7c404401581a2) (w 0x4e403382db0fc2 0x252c105800d0fe6 0x1fcc2ae80d48037 0x22440c401d801a))))) (q (q (q (q (w 0x14d42de85930be6 0x146c2b1811d0f22 0x1df4081801d1012 0x5c00a894b0036) (w 0x343f9800b0fee 0x8a200ac0d1100a 0x47c13d8803010a 0x4f419d8053021e)) (q (w 0x224435086e30286 0x5c17b82ad0daa 0x1df415d894b000a 0x6e00585710912) (w 0xa74424829513b9 0x4f412381130b92 0x15c37586a312fa 0x140c046873300ba))) (q (q (w 0x103c40182090996 0x1df400d87111276 0xaec24486291296 0x115400a87b90ae2) (w 0x1ec4002867901a2 0x1fcc00587f7102a 0x564028349001a 0x5400ec88512c5)) (q (w 0x5600587f7000a 0x1fdc00ec01d0009 0x56c0e7401f8016 0x1ba40cc805b0662) (w 0x1a840fd86ad0d02 0x4ec16886990d3e 0x221c08783211012 0x13404d84cb0f3a)))) (q (q (q (w 0x200c10482c7012a 0x1e5403380351276 0xc4084857d0dbe 0xa1c00f80d108aa) (w 0xaec08687b90abe 0x1ec40028679054e 0x206400687f3102a 0x2c3fb8015035a)) (q (w 0x197c18480e0803f 0xf24001881d03b6 0x138c443869d1012 0x343d88209012a) (w 0x252c00a81ad1032 0x2c3fb8455003e 0xb1c4b1402192ca 0x2244371881f0f3a))) (q (q (w 0x1e7c40e82f7055a 0x34401087b90ae2 0x5400587f70f62 0x74002801f1296) (w 0x216a00ac00b0fee 0x132c3ce85010642 0xdf4392895b025e 0x103c33284af0d4a)) (q (w 0x123400687f309f2 0x1fdc00a845708a6 0x206414380050016 0x12a404a86a4803b) (w 0x74028877c803f 0x201420788090ab2 0x115c00f87f31032 0x1fdc00a800d08a6)))))) (q (q (q (q (q (w 0x122409b401d8016 0x1c943dc895b0ae2 0x12bc352801d06fa 0x1c004801f0cca) (w 0x114c0068457131e 0x1e00587f7002a 0x207433282fd0729 0x1e00389648013)) (q (w 0x1fdc3dc800906f1 0x207440c848d0016 0x240598048803b 0x74244821f0efa) (w 0xb9c2ea859107fa 0x16e411c8255019a 0x14d42c9864b1086 0x146c2b1811d0ebe))) (q (q (w 0x343f98017000e 0x541e7800b0fee 0xe5400740099032 0x1b8c37b877d062a) (w 0xc4a588df05ae 0xd2400587f7050e 0xe40c8015091a 0x1443be809902a5)) (q (w 0x20143ca8803081e 0x207413384c51276 0x20243dc80038006 0x18b43c8854f0ae2) (w 0x1fcc40c80090c52 0x5422b8453001a 0x14d2004c00b0fee 0x1d3c389851b0046)))) (q (q (q (w 0x19c0a1869f0df6 0x25544a582d70efa 0x2014388801b0f72 0x15a40d6878b0c5e) (w 0x5c00280090bb2 0x114c246800d0fe6 0x2600587f7002a 0x146c08e85f30a69)) (q (w 0x3e2b4800b002e 0x252c16b87130ef9 0x29a00dc8090f02 0xcec0ee894f063e) (w 0x1bac4be885911ee 0xbdc484876b0ed2 0x6c3dc82bb1296 0x2014388800f1012))) (q (q (w 0x15a40d6878b0c5e 0x1fcc40a80050bb2 0x542468349001a 0xe52003c007001f) (w 0x1df44a5866501ba 0x192c00e84890576 0x146c2b185350b26 0x2c3fb8017000e)) (q (w 0x1e0078009002a 0x114c00680030fe5 0x153c007881908ae 0x1ee43c888090c5a) (w 0x5400386290ae2 0x4a001c00b0fee 0x42c40286df096a 0x4e416d80010032))))) (q (q (q (q (w 0x63dc88030876 0x4044cc809b0dbd 0x43be800781e2 0x18a431684fb0ae2) (w 0x44401843b0622 0x5c00180f30fee 0x10ec00340018016 0x26c0878824800f)) (q (w 0x132c24680d10876 0x427d8507100a 0xc18880070efa 0x1cca004c00b0fee) (w 0x130427f881d006e 0x252c3928795069a 0x1b7c27b80c101ea 0x11f428388050012))) (q (q (w 0x343d882010996 0x10ec000801701e6 0x1c3be84fb091a 0x2c3fb80030622) (w 0x13fc17f88668013 0xd3440284c1103a 0x2584265847d0a0e 0x36246843b0e4a)) (q (w 0x1e54006810f0721 0x24085894b020e 0xc4406880070efa 0x1fdc000800309f6) (w 0x1430f80450016 0x1864000c8970106 0x630a80008007 0x80030fbd)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h91 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2380030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,Z2011,Z2908⟩,⟨Z187,(R u32 Z1193 32),(R u101 Z2313 101),Z3335⟩,⟨Z500,Z1532,(R (R Z2459 u16 16) u64 64),Z3661⟩,⟨Z713,Z1813,Z2691,Z3942⟩⟩,⟨⟨(R u1 Z44 1),Z1026,Z2048,(R u59 (R u57 Z3013 57) 59)⟩,⟨Z334,(R u121 Z1271 121),Z2346,Z3437⟩,⟨Z524,(R u32 Z1559 32),Z2560,Z3752⟩,⟨Z754,Z1860,Z2777,(R Z3986 u91 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1073 85),(R u121 Z2102 121),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z434 65),Z1328,Z2372,Z3519⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z2630,Z3813⟩,⟨Z818,(R u37 Z1907 37),Z2814,Z4048⟩⟩,⟨⟨Z158,Z1129,(R (R Z2169 u108 108) u122 122),Z3304⟩,⟨Z473,(R (R Z1470 u25 25) u61 61),Z2408,Z3614⟩,⟨(R Z639 u5 5),Z1756,Z2674,Z3874⟩,⟨Z904,(R u37 Z1961 37),Z2871,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u91 91),Z2022,(R u121 Z2940 121)⟩,⟨(R Z271 u5 5),Z1201,(R u101 Z2322 101),Z3380⟩,⟨Z504,Z1544,Z2469,Z3668⟩,⟨Z720,Z1837,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨(R u65 Z65 65),Z1038,Z2052,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R Z378 u16 16),Z1305,Z2356,Z3452⟩,⟨Z539,(R u32 Z1563 32),(R Z2567 u58 58),Z3759⟩,⟨Z773,(R Z1870 u108 108),Z2792,Z4009⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),Z2135,Z3188⟩,⟨(R u65 Z446 65),(R Z1339 u122 122),Z2379,Z3540⟩,⟨Z599,Z1712,(R Z2642 u123 123),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z2832,(R Z4053 u91 91)⟩⟩,⟨⟨Z173,Z1154,Z2207,Z3318⟩,⟨Z478,Z1496,Z2415,Z3618⟩,⟨Z648,Z1761,Z2678,Z3878⟩,⟨Z925,(R u37 Z1974 37),(R Z2881 u64 64),(R Z4102 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1010 u28 28),Z2029,(R u121 Z2944 121)⟩,⟨Z287,Z1215,Z2333,Z3412⟩,⟨Z513,(R Z1549 u96 96),(R Z2482 u108 108),Z3710⟩,⟨Z735,(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101),Z3956⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1046 21),Z2056,(R u121 Z3137 121)⟩,⟨Z401,(R (R Z1313 u25 25) u58 58),Z2362,Z3488⟩,⟨Z547,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2586,Z3763⟩,⟨Z804,(R u101 Z1890 101),Z2797,(R Z4016 u127 127)⟩⟩,⟨⟨Z139,(R u85 Z1103 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨Z459,(R (R Z1362 u25 25) u28 28),Z2386,Z3566⟩,⟨(R Z613 u108 108),Z1732,Z2648,Z3830⟩,⟨Z883,(R u101 Z1937 101),(R Z2853 u127 127),(R Z4057 u91 91)⟩⟩,⟨⟨Z178,(R u85 Z1166 85),(R (R Z2220 u108 108) u123 123),Z3322⟩,⟨Z489,(R u32 Z1504 32),(R Z2429 u127 127),Z3645⟩,⟨Z671,Z1791,Z2682,Z3886⟩,⟨Z930,(R u101 Z1987 101),(R Z2885 u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4164 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1015 u28 28),Z2043,(R u59 (R u57 Z3003 57) 59)⟩,⟨Z320,Z1224,Z2341,Z3432⟩,⟨Z519,(R u32 Z1554 32),(R Z2487 u108 108),Z3716⟩,⟨(R Z747 u16 16),Z1848,Z2767,Z3971⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1060 85),Z2061,Z3158⟩,⟨Z405,Z1317,Z2368,Z3512⟩,⟨Z565,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2592 u122 122),Z3780⟩,⟨Z810,(R u101 Z1898 101),Z2803,(R Z4033 u127 127)⟩⟩,⟨⟨Z151,(R u85 Z1108 85),(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨Z465,Z1440,Z2390,Z3572⟩,⟨(R Z617 u108 108),Z1752,Z2659,Z3861⟩,⟨Z898,(R u101 Z1941 101),Z2859,(R Z4061 u91 91)⟩⟩,⟨⟨Z183,(R u85 Z1171 85),(R u37 Z2291 37),Z3328⟩,⟨Z496,(R u32 Z1514 32),Z2435,Z3654⟩,⟨(R Z697 u16 16),Z1800,Z2687,(R Z3917 u127 127)⟩,⟨Z936,(R u101 Z1998 101),Z2897,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4132 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,Z969,Z2016,Z2910⟩,⟨Z188,(R u32 Z1197 32),(R u101 Z2316 101),Z3337⟩,⟨Z501,Z1533,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩,⟨Z717,Z1814,Z2692,Z3944⟩⟩,⟨⟨Z61,Z1029,Z2049,(R u59 (R u57 Z3014 57) 59)⟩,⟨Z335,(R u121 Z1280 121),Z2348,Z3439⟩,⟨Z529,(R u32 Z1560 32),(R (R Z2562 u49 49) u58 58),Z3756⟩,⟨Z763,(R Z1865 u108 108),Z2778,Z3992⟩⟩,⟨⟨(R u65 Z117 65),(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z437 65),Z1331,Z2373,Z3521⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2636,Z3817⟩,⟨Z821,(R u37 Z1908 37),Z2815,(R Z4049 u127 127)⟩⟩,⟨⟨Z159,(R u21 Z1131 21),Z2170,Z3307⟩,⟨Z474,(R u85 Z1481 85),Z2409,Z3615⟩,⟨(R Z643 u5 5),Z1757,Z2675,Z3875⟩,⟨Z922,(R u37 Z1969 37),Z2872,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,Z2023,(R u121 Z2941 121)⟩,⟨(R Z272 u5 5),(R u32 Z1202 32),Z2325,Z3384⟩,⟨Z505,Z1545,Z2471,Z3670⟩,⟨Z722,(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3951⟩⟩,⟨⟨(R u65 Z67 65),Z1040,Z2053,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z379 u16 16),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2358,Z3456⟩,⟨Z542,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2577,Z3760⟩,⟨Z774,(R u37 Z1880 37),Z2793,Z4010⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3198⟩,⟨(R u65 Z449 65),(R Z1340 u122 122),Z2382,Z3545⟩,⟨Z603,Z1726,(R Z2644 u123 123),Z3827⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2838,(R Z4054 u91 91)⟩⟩,⟨⟨Z174,(R u85 Z1156 85),Z2214,Z3319⟩,⟨Z479,Z1500,Z2417,Z3619⟩,⟨(R Z665 u69 69),Z1763,Z2679,Z3879⟩,⟨Z927,Z1983,Z2882,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1011 u28 28),Z2030,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z288,Z1218,Z2335,Z3417⟩,⟨Z515,(R Z1550 u96 96),(R Z2483 u108 108),Z3712⟩,⟨Z737,(R Z1844 u44 44),Z2753,Z3959⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1050 21),Z2057,(R u121 Z3138 121)⟩,⟨Z402,(R (R Z1314 u28 28) u58 58),Z2365,Z3508⟩,⟨Z551,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2588 u122 122),Z3764⟩,⟨Z805,(R u101 Z1891 101),Z2798,(R Z4018 u91 91)⟩⟩,⟨⟨Z141,(R u85 Z1104 85),Z2148,(R Z3206 u122 122)⟩,⟨Z460,Z1434,Z2387,Z3568⟩,⟨(R Z614 u108 108),Z1749,Z2651,Z3831⟩,⟨Z894,(R u101 Z1938 101),(R Z2854 u127 127),(R Z4058 u91 91)⟩⟩,⟨⟨Z179,(R u85 Z1167 85),(R (R Z2221 u108 108) u123 123),Z3323⟩,⟨Z491,(R u32 Z1511 32),(R Z2431 u127 127),Z3649⟩,⟨Z678,Z1796,Z2683,(R Z3902 u91 91)⟩,⟨Z932,(R u101 Z1988 101),Z2887,(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4166 u127 127),Z35,Z35⟩,Z1017,Z2044,(R u59 (R u57 Z3010 57) 59)⟩,⟨(R Z323 u5 5),Z1227,Z2342,Z3433⟩,⟨Z520,(R u32 Z1556 32),(R u121 Z2516 121),Z3733⟩,⟨(R Z748 u16 16),Z1851,Z2768,Z3977⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1062 85),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z406,Z1319,Z2369,Z3514⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2593 u122 122),Z3782⟩,⟨Z812,(R u101 Z1901 101),Z2804,(R Z4034 u91 91)⟩⟩,⟨⟨Z155,(R u85 Z1109 85),(R (R Z2166 u108 108) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨Z469,(R (R Z1441 u91 91) u96 96),Z2391,Z3589⟩,⟨Z619,Z1753,Z2660,Z3866⟩,⟨Z899,Z1958,Z2860,(R Z4062 u91 91)⟩⟩,⟨⟨Z184,Z1182,(R (R Z2299 u41 41) u61 61),Z3331⟩,⟨Z497,(R u32 Z1515 32),Z2437,Z3656⟩,⟨Z700,Z1801,Z2688,(R Z3924 u91 91)⟩,⟨Z941,(R u101 Z1999 101),Z2899,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4140 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,Z2017,Z2911⟩,⟨Z191,(R u32 Z1199 32),(R u101 Z2317 101),Z3339⟩,⟨Z502,Z1536,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩,⟨Z718,Z1817,Z2693,(R Z3945 u91 91)⟩⟩,⟨⟨(R u65 Z63 65),Z1030,Z2050,(R u59 (R u57 Z3015 57) 59)⟩,⟨(R Z352 u69 69),(R Z1282 u91 91),Z2349,Z3447⟩,⟨Z534,(R u32 Z1561 32),(R (R Z2563 u49 49) u58 58),Z3757⟩,⟨Z771,(R Z1868 u108 108),Z2790,Z4002⟩⟩,⟨⟨(R u65 Z118 65),Z1076,Z2112,Z3186⟩,⟨(R u65 Z440 65),(R Z1337 u122 122),Z2374,Z3524⟩,⟨Z594,(R u101 (R u65 Z1703 65) 101),Z2639,Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z2816,(R Z4051 u91 91)⟩⟩,⟨⟨Z160,(R u21 Z1142 21),Z2188,(R (R Z3314 u96 96) u127 127)⟩,⟨Z475,(R u85 Z1487 85),Z2412,Z3616⟩,⟨Z645,Z1758,Z2676,Z3876⟩,⟨Z923,(R u37 Z1970 37),Z2875,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,Z2025,(R u121 Z2942 121)⟩,⟨Z284,Z1205,Z2329,Z3388⟩,⟨Z506,Z1546,Z2475,Z3680⟩,⟨Z723,(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3953⟩⟩,⟨⟨(R u65 Z68 65),Z1041,Z2054,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z396,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2359,Z3460⟩,⟨Z543,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2579,Z3761⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),Z2794,Z4014⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1084 21),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3199⟩,⟨(R u65 Z450 65),Z1358,Z2383,Z3546⟩,⟨Z605,Z1728,(R Z2645 u123 123),Z3828⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2839,(R Z4055 u91 91)⟩⟩,⟨⟨Z176,(R u85 Z1158 85),(R (R Z2217 u108 108) u123 123),Z3320⟩,⟨Z481,(R u32 Z1501 32),Z2421,Z3620⟩,⟨(R Z669 u69 69),Z1765,Z2680,Z3880⟩,⟨Z928,(R u101 Z1985 101),(R Z2883 u64 64),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1013 u28 28),Z2031,(R u59 (R u57 Z3000 57) 59)⟩,⟨(R Z296 u69 69),Z1220,Z2339,Z3424⟩,⟨Z517,(R Z1552 u96 96),(R Z2484 u108 108),Z3713⟩,⟨Z742,Z1845,Z2764,(R Z3960 u127 127)⟩⟩,⟨⟨Z88,(R u21 Z1057 21),Z2058,(R u121 Z3150 121)⟩,⟨Z403,Z1315,Z2366,Z3509⟩,⟨Z556,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2589 u122 122),Z3776⟩,⟨Z807,(R u101 Z1892 101),Z2799,Z4024⟩⟩,⟨⟨Z149,(R u85 Z1106 85),Z2152,(R Z3207 u122 122)⟩,⟨Z462,Z1435,Z2388,Z3569⟩,⟨(R Z615 u108 108),Z1750,Z2653,Z3832⟩,⟨Z896,(R u101 Z1939 101),(R Z2856 u127 127),(R Z4059 u91 91)⟩⟩,⟨⟨Z180,(R u85 Z1168 85),Z2276,Z3325⟩,⟨Z492,(R u32 Z1512 32),(R Z2432 u127 127),Z3651⟩,⟨(R Z692 u16 16),Z1797,Z2684,Z3906⟩,⟨Z933,(R u101 Z1995 101),Z2893,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4167 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,Z2046,(R u59 (R u57 Z3011 57) 59)⟩,⟨(R Z326 u5 5),(R Z1230 u96 96),Z2344,Z3434⟩,⟨Z521,(R u32 Z1557 32),Z2537,Z3742⟩,⟨(R Z749 u16 16),Z1856,Z2771,(R Z3980 u127 127)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1066 85),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z408 1),Z1325,Z2370,Z3515⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2594,Z3783⟩,⟨Z814,(R u101 (R Z1904 u69 69) 101),Z2806,Z4040⟩⟩,⟨⟨Z156,(R u85 Z1111 85),(R (R Z2167 u108 108) u122 122),Z3301⟩,⟨Z471,(R (R Z1443 u91 91) u96 96),Z2392,Z3591⟩,⟨Z621,Z1754,Z2663,Z3868⟩,⟨Z901,(R u37 Z1959 37),Z2862,(R Z4063 u91 91)⟩⟩,⟨⟨Z185,(R u32 Z1187 32),(R u101 Z2304 101),Z3333⟩,⟨Z498,(R u32 Z1516 32),(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨Z709,Z1808,Z2689,(R Z3939 u127 127)⟩,⟨Z944,(R u101 Z2000 101),Z2900,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,Z2019,(R u121 Z2939 121)⟩,⟨(R Z270 u5 5),(R u32 Z1200 32),(R u101 Z2320 101),Z3372⟩,⟨Z503,Z1543,Z2464,Z3666⟩,⟨Z719,Z1818,(R u37 (R u21 Z2710 21) 37),Z3947⟩⟩,⟨⟨(R u65 Z64 65),Z1031,Z2051,Z3096⟩,⟨Z353,Z1288,Z2354,Z3449⟩,⟨Z538,(R u32 Z1562 32),(R (R Z2565 u49 49) u58 58),Z3758⟩,⟨Z772,(R Z1869 u108 108),Z2791,Z4008⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1077 21),Z2117,Z3187⟩,⟨(R u65 Z443 65),(R Z1338 u122 122),Z2375,Z3525⟩,⟨Z597,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3821⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1915 37),Z2829,(R Z4052 u91 91)⟩⟩,⟨⟨Z161,(R u21 Z1145 21),(R (R Z2192 u41 41) u44 44),Z3317⟩,⟨Z476,(R u85 Z1490 85),Z2413,Z3617⟩,⟨Z647,Z1760,Z2677,Z3877⟩,⟨Z924,(R u37 Z1972 37),(R Z2880 u64 64),(R Z4101 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4153 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z996,Z2028,(R u121 Z2943 121)⟩,⟨Z286,Z1214,Z2330,Z3394⟩,⟨Z512,(R Z1548 u96 96),Z2477,Z3708⟩,⟨Z724,(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101),Z3954⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1044 21),Z2055,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z400,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2361,Z3467⟩,⟨Z545,(R (R (R Z1604 u91 91) u96 96) u127 127),Z2583,Z3762⟩,⟨Z776,(R u101 Z1889 101),Z2796,(R Z4015 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1085 21),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3200⟩,⟨Z455,(R u59 Z1361 59),Z2385,Z3564⟩,⟨Z608,Z1729,Z2647,Z3829⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z2851,(R Z4056 u91 91)⟩⟩,⟨⟨Z177,(R u85 Z1159 85),(R (R Z2219 u108 108) u123 123),Z3321⟩,⟨Z484,(R u32 Z1503 32),Z2426,Z3644⟩,⟨(R Z670 u69 69),Z1775,Z2681,Z3881⟩,⟨Z929,(R u101 Z1986 101),(R Z2884 u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4161 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),Z2042,(R u59 (R u57 Z3002 57) 59)⟩,⟨(R Z298 u69 69),Z1221,Z2340,Z3427⟩,⟨Z518,Z1553,(R Z2486 u108 108),Z3715⟩,⟨Z743,Z1847,Z2765,(R Z3965 u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 (R Z1059 u5 5) 21),Z2060,(R Z3155 u127 127)⟩,⟨Z404,Z1316,Z2367,Z3510⟩,⟨(R Z559 u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2591 u122 122),Z3778⟩,⟨Z808,(R u101 Z1895 101),Z2802,Z4029⟩⟩,⟨⟨Z150,(R u85 Z1107 85),Z2161,(R Z3209 u122 122)⟩,⟨Z463,Z1436,Z2389,Z3570⟩,⟨(R Z616 u108 108),Z1751,Z2654,Z3854⟩,⟨Z897,(R u101 Z1940 101),(R Z2858 u127 127),(R Z4060 u91 91)⟩⟩,⟨⟨Z182,(R u85 Z1170 85),(R u37 Z2278 37),Z3327⟩,⟨Z495,(R u32 Z1513 32),(R Z2433 u127 127),Z3653⟩,⟨(R Z694 u16 16),Z1799,Z2686,Z3914⟩,⟨Z934,(R u101 Z1996 101),Z2894,(R Z4123 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1023,Z2047,(R u59 (R u57 Z3012 57) 59)⟩,⟨Z331,(R u121 Z1268 121),Z2345,Z3436⟩,⟨Z522,(R u32 Z1558 32),Z2541,Z3746⟩,⟨Z751,Z1857,Z2776,(R Z3985 u91 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1068 85),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z417 1),Z1326,Z2371,Z3517⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2613,Z3810⟩,⟨Z816,Z1905,Z2811,Z4045⟩⟩,⟨⟨Z157,(R u85 Z1112 85),(R Z2168 u122 122),Z3302⟩,⟨Z472,(R u21 Z1461 21),Z2405,Z3613⟩,⟨Z622,Z1755,Z2666,Z3873⟩,⟨Z903,(R u37 Z1960 37),Z2865,(R (R Z4064 u91 91) u127 127)⟩⟩,⟨⟨Z186,(R u32 Z1191 32),(R u101 Z2310 101),Z3334⟩,⟨Z499,Z1519,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3660⟩,⟨Z712,Z1811,Z2690,Z3940⟩,⟨Z945,Z2009,Z2907,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
