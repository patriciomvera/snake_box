import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376291) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 127007486173319) (lf 17248952497)) (node (node (lf 110512261177481) (lf 123158187999296) (lf 110512261177481) (lf 110512261177481)) (lf 91277957943850287122137102) (lf 101553310987325458780586000) (lf 3449251)) (node (node (lf 17044108140563) (lf 15772467302) (lf 17044108140563) (lf 17044108140563)) (lf 104465887019158) (lf 16980385949) (lf 3293515)) (node (lf 10478020867438799962124) (lf 106115691372703) (lf 15504023721) (lf 126453501706256))) (node (node (node (lf 10000343173) (lf 12215189558) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 1679555) (lf 17114833147)) (node (node (lf 96217938927759) (lf 15302418532) (lf 96217938927759) (lf 96217938927759)) (lf 62125695672337) (lf 1794259) (lf 3424537)) (node (node (lf 100615985504407) (lf 16912449656) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 69825364451415) (lf 3391845)) (node (lf 105014032031887) (lf 11806208975238779568176) (lf 1925347) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 1941709) (lf 210015244632126)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 119311441649815) (lf 3260715)) (node (lf 7896026205551422750854) (lf 68723570745373) (lf 140202699514015) (lf 3482023)) (node (lf 18143888220177) (lf 565315) (lf 9298226494919463764140) (lf 105563585773596))) (node (node (node (lf 9739988966106397196292) (lf 13087719478) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11611185293) (lf 13893165199) (lf 141304358772929)) (node (node (lf 10268876947) (lf 125359358771296) (lf 10268876947) (lf 10268876947)) (lf 103366241173652) (lf 1008925627905540248) (lf 3408193)) (node (lf 972865490711134344) (lf 1564735) (lf 1876069) (lf 3473791)) (node (lf 106113677910161) (lf 1630279) (lf 140203773452495) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 1646665) (lf 2056371)) (node (node (lf 9887797121270329483268) (lf 15772155968) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 123709085573265) (lf 3178761)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 16980222109) (lf 3424599)) (node (lf 10805813397) (lf 140200686117023) (lf 16175112393) (lf 9664659472))) (node (node (node (lf 11074117765) (lf 13423149128) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 1794255) (lf 9372081034554964132026)) (node (node (lf 113811198828687) (lf 1925315) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 14698569875) (lf 3391773)) (node (lf 118209782161559) (lf 12550824091) (lf 123710025195735) (lf 3506535)) (node (lf 8191210140627843104918) (lf 11806208974138999439392) (lf 62129722662989) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 5436465223) (lf 140204578824415)) (node (node (lf 14161191059) (lf 13422755912) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3522863)) (node (lf 18143619768329) (lf 103916399665309) (lf 1843297) (lf 3424633)) (node (lf 53328528777233) (lf 1728707) (lf 62129856897071) (lf 117658213859356))) (node (node (node (lf 110510650499207) (lf 125356540198966) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 8781650092566125265038) (lf 1157564759124345056)) (node (node (lf 86321931657349) (lf 131956428636256) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 16846119067) (lf 3547567)) (node (lf 87421711769747) (lf 35738356211743) (lf 1062975421309026468) (lf 85771570872336)) (node (lf 106113677893777) (lf 56629748359175) (lf 8855513644349823500462) (lf 13087522846)))) (node (node (node (node (lf 106662426886276) (lf 15301640227) (lf 106662426886276) (lf 106662426886276)) (lf 125906229436549) (lf 1477220814650114056) (lf 137454121795762)) (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 132505178579089) (lf 3178765)) (node (node (lf 47832446984211) (lf 1925240) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023607) (lf 69825498701915) (lf 3318163)) (node (lf 1302559) (lf 105015642808479) (lf 131956832239816) (lf 86871619387416))) (node (node (node (lf 7231862348606289805445) (lf 15436415078) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035927981531652230) (lf 1053962173398220994) (lf 16980599021)) (node (node (lf 82209907429036952849072136) (lf 1597560) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607919) (lf 1613973) (lf 3227941)) (node (lf 100615985488007) (lf 35738222026781) (lf 140202833862863) (lf 3342701)) (node (lf 18144022470673) (lf 141300197728433) (lf 139104396091621) (lf 10201530392))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 5302181903) (lf 1153061709118423230)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 14564384969) (lf 3424565)) (node (lf 10330428900450345598984) (lf 139101174472885) (lf 193520556818464) (lf 3539321)) (node (lf 53330676293657) (lf 11953940561512599404548) (lf 69826438291503) (lf 10469859356))) (node (node (node (lf 84122371432581) (lf 131953610063926) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 53331750395977) (lf 3187075)) (node (node (lf 10268876933) (lf 126459138850916) (lf 10268876933) (lf 10268876933)) (lf 34638307581975) (lf 2072795) (lf 3293511)) (node (lf 120409073901723) (lf 69823216705591) (lf 196819964190758) (lf 98965710602256)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 62129856716849) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 983075) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 14564335817) (lf 1024101)) (node (node (lf 9961593097067841052678) (lf 14362894422) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 35737416622097) (lf 8265082710607389065360) (lf 3277077)) (node (node (lf 87421443301523) (lf 17047576702) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119897) (lf 53332690001951) (lf 3473761)) (node (lf 105014166282391) (lf 7084410014100092207262) (lf 893035) (lf 100065759117336))) (node (node (node (lf 4764803079) (lf 1376376) (lf 4764803079) (lf 4764803079)) (lf 11342749833) (lf 1712333) (lf 1153060609606910140)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 188022797295638) (lf 3326247)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 140202699612319) (lf 3342703)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 139104127590573) (lf 10469269532))) (node (node (node (lf 13745036271621) (lf 138550545711156) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 16040730831) (lf 141304359002337)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 119311441666201) (lf 3522871)) (node (lf 720660063086346376) (lf 103915996946589) (lf 17248821409) (lf 3416479)) (node (lf 106113677910173) (lf 15369609413) (lf 140203907735783) (lf 138548935098396))) (node (node (node (lf 110511187370117) (lf 12885450816) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 62128917192777) (lf 3260675)) (node (node (lf 12147990677) (lf 15301804132) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835849238) (lf 2072801) (lf 3490121)) (node (lf 1286173) (lf 106115691405495) (lf 131407143297191) (lf 109960827043856)) (node (lf 303139) (lf 127008023060679) (lf 1657386792527724592) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 127008023044231) (lf 9445818464107209818288)) (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 123709085573321) (lf 3514795)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 100617260679318) (lf 2072781) (lf 3342667)) (node (lf 10478020867438799912972) (lf 140200686117047) (lf 16175128777) (lf 9664552976))) (node (node (node (lf 11074084997) (lf 12886278208) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 1794253) (lf 16980598971)) (node (node (lf 113810124972175) (lf 15436636262) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 1728659) (lf 3490073)) (node (node (lf 118208171548823) (lf 17046683768) (lf 118208171548823) (lf 118208171548823)) (lf 16845873339) (lf 69825364418639) (lf 3359079)) (node (lf 105014031999119) (lf 11806208975238779568160) (lf 2056427) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 1679501) (lf 210015244501054)) (node (node (lf 1812111379) (lf 13422649416) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 122609976533143) (lf 3309867)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 9371954918371161194702) (lf 3506545)) (node (lf 35736342732825) (lf 581699) (lf 1957999) (lf 10469531676))) (node (node (node (lf 9740205138888510980100) (lf 109963377180726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906218149) (lf 16040845519) (lf 141304224686273)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 99517749035156) (lf 1827035) (lf 3440961)) (node (lf 972865490711117960) (lf 35738356244535) (lf 1603340847750348836) (lf 3506559)) (node (lf 123708011454623) (lf 47834058006599) (lf 140203773452463) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 13422362659) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 44535120453641) (lf 1859795)) (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 132505178595473) (lf 3211529)) (node (node (lf 47830836387863) (lf 16107044971) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 1135030266031079580) (lf 3473751)) (node (lf 12684894365) (lf 105015911309471) (lf 16175112361) (lf 138548129792016))) (node (node (node (lf 11074183301) (lf 14362673238) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1925327) (lf 2072701)) (node (node (lf 927837190414786694) (lf 16107044931) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524493969) (lf 1777861) (lf 3440925)) (node (lf 100615985488019) (lf 16845856923) (lf 123710025162959) (lf 3539303)) (node (lf 8191210140627843072142) (lf 106115691421873) (lf 68727060930637) (lf 10201423896))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 1925307) (lf 7449747535) (lf 140203773386943)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320592) (lf 999917878962077846) (lf 3178801)) (node (lf 10330320810210796666888) (lf 139100906021045) (lf 53332689952801) (lf 3449251)) (node (lf 53330676293661) (lf 1859779) (lf 69826572574799) (lf 123155772080156))) (node (node (node (lf 92919001325703) (lf 126456051843126) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 1712209) (lf 1157564758318907584)) (node (node (lf 99516339658901) (lf 15033368672) (lf 99516339658901) (lf 99516339658901)) (lf 34638441930791) (lf 1843419) (lf 3178821)) (node (lf 102815008792731) (lf 69823350956087) (lf 1892455) (lf 86871082516496)) (node (lf 106113677861009) (lf 56630687948871) (lf 9372026984762365821102) (lf 109961766567966)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 1026915284316102788) (lf 1477224663142154248) (lf 1024121)) (node (node (lf 112711552835717) (lf 13422362691) (lf 112711552835717) (lf 112711552835717)) (lf 16040452239) (lf 132505178546321) (lf 3211535)) (node (node (lf 47832447049751) (lf 16912449643) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 53332690034719) (lf 3375457)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 131956832239784) (lf 10200834072))) (node (node (node (lf 1105927) (lf 1376363) (lf 1105927) (lf 1105927)) (lf 97318121824421) (lf 1679437) (lf 17249050861)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 118761350267028) (lf 3211559)) (node (lf 118208171532423) (lf 68723839311931) (lf 140202833862815) (lf 3211631)) (node (lf 35736342749213) (lf 869299194305052832) (lf 139104396091597) (lf 138548666662936))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 7449862223) (lf 1153061708313116862)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 14564384921) (lf 3522869)) (node (lf 10330428900450345582600) (lf 106115557073053) (lf 1585320401457250336) (lf 3187075)) (node (lf 53330676293649) (lf 13758963909) (lf 110620845065368920025317422) (lf 15771861020))) (node (node (node (lf 92918464454789) (lf 12214796342) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 62127843418185) (lf 3195139)) (node (node (lf 12147957909) (lf 15301697636) (lf 12147957909) (lf 12147957909)) (lf 1396149973103861798) (lf 1794205) (lf 3342663)) (node (lf 981886983952629915) (lf 69823216672815) (lf 196819494158374) (lf 100065222246416)) (node (lf 7084274890716363292816) (lf 98531217821735768159698950) (lf 1657386792662171728) (lf 126454441230366)))) (node (node (node (node (lf 2483134469) (lf 16912449571) (lf 2483134469) (lf 2483134469)) (lf 10846928735012479320070) (lf 7969930299079227113608) (lf 1024053)) (node (node (lf 9961593105863934074886) (lf 15033172035) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446959) (lf 8855446076609906933904) (lf 3277079)) (node (node (lf 100615582834835) (lf 16107110512) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 69825498701903) (lf 3490145)) (node (lf 122606352326807) (lf 9371810785588751548590) (lf 909419) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 16912810108) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 15906513101) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 117661166649416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 188022327394326) (lf 3162411)) (node (lf 7895918115861830975622) (lf 35738221912093) (lf 140202699579599) (lf 3375473)) (node (lf 35736342749201) (lf 1153027620231053472) (lf 130307497500845) (lf 11275567132))) (node (node (node (lf 40133315338245) (lf 139650057355316) (lf 40133315338245) (lf 40133315338245)) (lf 11879686285) (lf 14027448463) (lf 141304359002305)) (node (node (lf 10182836931262867980292) (lf 14362280022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11363464596172608667668) (lf 15101272217) (lf 3277117)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 9445746397715736690848) (lf 3359103)) (node (lf 88521357598865) (lf 13758931077) (lf 140203907735759) (lf 139648446742556))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 53331750363153) (lf 3293443)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 1396149973036613654) (lf 1843357) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 106115691405471) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 319523) (lf 118210990497927) (lf 132507192107185) (lf 10604183582))))) (node (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (lf 125905692598437) (lf 7896134315035445444742) (lf 2056419)) (node (node (lf 7379454317793297612932) (lf 126456722931776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819243183) (lf 114912858284177) (lf 3547567)) (node (node (lf 47830433718291) (lf 15436021862) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 1679517) (lf 3178833)) (node (lf 86322065875085) (lf 106115691307167) (lf 16175128745) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 1376323) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 1925325) (lf 17114816731)) (node (node (lf 113811198713999) (lf 1925187) (lf 113811198713999) (lf 113811198713999)) (lf 11215908654132681342992) (lf 14698602707) (lf 3522841)) (node (node (lf 100615582834823) (lf 139654889193596) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 69825364418591) (lf 3424615)) (node (lf 7010483411371519295630) (lf 11806208975238779502624) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 15906480269) (lf 1720444884026638398)) (node (node (lf 1812127763) (lf 15772221512) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 999917878962176198) (lf 3326251)) (node (lf 18143619768341) (lf 106115557187765) (lf 8265145767599913156766) (lf 3252619)) (node (lf 53328528777241) (lf 1614019) (lf 69826572574823) (lf 13087506460))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 14966972559) (lf 141304224555201)) (node (node (lf 10537312403) (lf 15033262176) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 2056411) (lf 3506497)) (node (lf 32437673631771) (lf 69823350956091) (lf 15369543845) (lf 3539327)) (node (lf 88521223381137) (lf 56630687899719) (lf 131407143362735) (lf 105563719991326)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 44535120437257) (lf 1859763)) (node (node (lf 95117487743109) (lf 12885884992) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 123709085556937) (lf 3227913)) (node (node (lf 30238247673863) (lf 16108052592) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136309) (lf 1826911) (lf 3539287)) (node (lf 10537312397) (lf 140200551866551) (lf 15369576617) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 15033761888) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 1794243) (lf 8389500989)) (node (node (lf 927837191354310790) (lf 16107724912) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849705) (lf 1777813) (lf 3522845)) (node (lf 118208171532435) (lf 9224227824150620029082) (lf 140202833862871) (lf 3178861)) (node (lf 8191210140077751713934) (lf 141300197744801) (lf 68727060930605) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 128655344124076) (lf 6375989319) (lf 1153061709118554334)) (node (node (lf 12013723795) (lf 139651399532616) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 999917328870719638) (lf 3211569)) (node (lf 10330428900450345598996) (lf 106115557138605) (lf 193520556818512) (lf 3473785)) (node (lf 35736342700049) (lf 1613893) (lf 69826572574767) (lf 125354795368476))) (node (node (node (lf 110511187370119) (lf 12214689846) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 53331750412361) (lf 1157563658807279808)) (node (node (lf 10537345173) (lf 138553498501216) (lf 10537345173) (lf 10537345173)) (lf 34638441930775) (lf 16980386011) (lf 3227973)) (node (lf 120407194837147) (lf 69823350956079) (lf 61029808136231) (lf 9663963152)) (node (lf 123705863905425) (lf 56630687883271) (lf 9372022478413690945710) (lf 117658348077086)))) (node (node (node (node (lf 872488965) (lf 1925155) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 1477224663142137864) (lf 991333)) (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 132506252353681) (lf 3522833)) (node (node (lf 47832446984199) (lf 16913358972) (lf 47832446984199) (lf 47832446984199)) (lf 35737953542169) (lf 53332690001999) (lf 3408225)) (node (lf 86441664369572614550765582) (lf 140200551833759) (lf 131956697792680) (lf 11275534360))) (node (node (node (lf 1543577607) (lf 1925288) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 7315529805) (lf 17249050813)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 1761367) (lf 3227943)) (node (lf 118209782210711) (lf 35738221977645) (lf 140202699612375) (lf 3244399)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 139104396091565) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 14027448519) (lf 1148555359906676926)) (node (node (lf 15944596496389) (lf 14362173526) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 123709622509769) (lf 3359031)) (node (lf 88520954929289) (lf 139101174472877) (lf 1585320401457250336) (lf 3219847)) (node (lf 88521357631641) (lf 15369576645) (lf 110621361578709332567638062) (lf 131951865233436))) (node (node (node (lf 110510650499205) (lf 138550679928886) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 62128917192781) (lf 3227907)) (node (node (lf 99516339626117) (lf 15772450916) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973103861782) (lf 16980336797) (lf 3375433)) (node (lf 981886983818403986) (lf 69823216672799) (lf 1612349146650951718) (lf 105562780467216)) (node (lf 8264866511433774596240) (lf 118211393167559) (lf 1657386792662171696) (lf 10604077086)))) (node (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 827445)) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 8855446076609772716176) (lf 3375385)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 4228358203) (lf 53332689936415) (lf 3514795)) (node (lf 87421577519247) (lf 9371810785588751483038) (lf 1941739) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 17047027838) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 14027432077) (lf 69826438225983)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 1540282755446259734) (lf 3195179)) (node (lf 7896026205551489900690) (lf 68723839311917) (lf 122609976598687) (lf 3441009)) (node (lf 53328528793617) (lf 1153027620096835744) (lf 8855504637150434525356) (lf 98966515908636))) (node (node (node (lf 40133852209157) (lf 105565330604086) (lf 40133852209157) (lf 40133852209157)) (lf 15906250925) (lf 14966972615) (lf 141304358904033)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 103915996995749) (lf 14564270233) (lf 3350935)) (node (lf 972865490711134356) (lf 139100905971869) (lf 15504023779) (lf 3383707)) (node (lf 106113677910169) (lf 15369543813) (lf 140203907735727) (lf 10603487262))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 62127843385361) (lf 3326211)) (node (node (lf 6641530511650192507012) (lf 139653278580836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642742935) (lf 16980385997) (lf 3195211)) (node (lf 10477894764999764770828) (lf 140200686117051) (lf 16175128805) (lf 123154966773776)) (node (lf 1351717) (lf 127008023109831) (lf 17248952559) (lf 138549069316126))))) (node (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 8486430125394151096454) (lf 2056403)) (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 132506252353743) (lf 3383707)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 855784546461073558) (lf 2072733) (lf 3359063)) (node (lf 10537361549) (lf 140200686117039) (lf 15503794345) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 1597608) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 1695939) (lf 17114816699)) (node (node (lf 113810124955783) (lf 1597547) (lf 113810124955783) (lf 113810124955783)) (lf 11216124826914795126800) (lf 14430134419) (lf 3375389)) (node (lf 118207768879239) (lf 16845889723) (lf 105785658223678075989245982) (lf 3457383)) (node (lf 8191075032088930599054) (lf 11806208975238511067168) (lf 68727060930661) (lf 125354526933016))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 1695823) (lf 141304358756543)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 999917878962176150) (lf 3457327)) (node (lf 13745439023113) (lf 139101174472891) (lf 9371954918371161129118) (lf 3375481)) (node (lf 35736342732817) (lf 1630403) (lf 62129856897103) (lf 109961632350236))) (node (node (node (lf 92918464454791) (lf 123157516910646) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 16040714383) (lf 141303419248833)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 103366241058964) (lf 1794203) (lf 3522881)) (node (lf 50029859676187) (lf 35738356211759) (lf 130307497435301) (lf 83572547584016)) (node (lf 106113677893785) (lf 47833655336967) (lf 140203773255855) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 1477224663142154308) (lf 1728691)) (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 114912724066449) (lf 3326217)) (node (node (lf 47832447000599) (lf 983147) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 53332690034775) (lf 3211615)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 16174882985) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 15302197348) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487942) (lf 1925339) (lf 208915598770236)) (node (node (lf 1187857) (lf 983107) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 14564237461) (lf 3522847)) (node (lf 118209782145171) (lf 1548349) (lf 123710025162911) (lf 3309933)) (node (lf 1318945) (lf 106115557105825) (lf 110016824868412175078228012) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 7449731143) (lf 1153061709118554302)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 15101272279) (lf 3391797)) (node (lf 10330428896601853558792) (lf 106115557138589) (lf 1585320401457250336) (lf 3506553)) (node (lf 53328528744465) (lf 55530236715013) (lf 69826438291535) (lf 126454307012636))) (node (node (node (lf 110512261111943) (lf 15772074038) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 62128917192783) (lf 3162371)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (lf 31339772698647) (lf 15101288605) (lf 3227975)) (node (lf 102815008776339) (lf 69823350956063) (lf 196819964190790) (lf 11275468816)) (node (lf 123708011454617) (lf 98530627489893313900199942) (lf 1974385) (lf 123155906297886)))) (node (node (node (node (lf 1409359877) (lf 16107044899) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 14564270279) (lf 991285)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 8855446076609906966728) (lf 3227925)) (node (node (lf 84023517546408279781031942) (lf 17046683755) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023605) (lf 69825498701911) (lf 3440993)) (node (lf 88521357615255) (lf 140200551768223) (lf 1925227) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 16107503728) (lf 2617319431) (lf 2617319431)) (lf 11879653541) (lf 7315497029) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 188022797295686) (lf 3309863)) (node (lf 118209782145159) (lf 35738221977629) (lf 122610245099679) (lf 3285391)) (node (lf 35736342749209) (lf 1153027620231151776) (lf 139104127590605) (lf 86871887822876))) (node (node (node (lf 40133852209159) (lf 12080578612) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 14966989007) (lf 141304359002353)) (node (node (lf 29139004497941) (lf 15772336214) (lf 29139004497941) (lf 29139004497941)) (lf 837769598330101906) (lf 123709622509721) (lf 3424567)) (node (lf 119307280507017) (lf 139101174472861) (lf 193520556703776) (lf 3391869)) (node (lf 88521357631633) (lf 13490495621) (lf 110621361574202983892762670) (lf 10469965852))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 53331750395921) (lf 3252619)) (node (node (lf 10537312389) (lf 131956697071716) (lf 10537312389) (lf 10537312389)) (lf 1396146674501730326) (lf 1843405) (lf 3424585)) (node (lf 981886983952621714) (lf 69823216607263) (lf 15503777959) (lf 13087408144)) (node (lf 8265006124671624773776) (lf 113812943986823) (lf 1657386792661942320) (lf 15771877406)))) (node (node (node (node (lf 9463472261) (lf 12080971828) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 1695949) (lf 25233924152)) (node (node (lf 113809185431687) (lf 15301640259) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 1761491) (lf 3408153)) (node (node (lf 87421443301511) (lf 139654083887216) (lf 87421443301511) (lf 87421443301511)) (lf 4228341787) (lf 69825498701855) (lf 3539297)) (node (lf 105014032031895) (lf 1581121) (lf 1958123) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1679557) (lf 210015244632158)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 1540282755446259734) (lf 3244331)) (node (lf 7896026205551489900678) (lf 68723839311901) (lf 140202699579551) (lf 3457393)) (node (lf 53330676293663) (lf 1597507) (lf 9298240007368015970476) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 12684992677) (lf 16040714439) (lf 141304358904001)) (node (node (lf 99516071190675) (lf 139652339056726) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173668) (lf 123709622395033) (lf 3375425)) (node (lf 972861642219094152) (lf 9298023808194401632412) (lf 1053968771944571074) (lf 3441023)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 132507191861423) (lf 11275583518))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 7449468943) (lf 62128917192721) (lf 3350935)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 104465887019174) (lf 15101173917) (lf 3244363)) (node (lf 10478020867438799962132) (lf 106115691372719) (lf 15504023753) (lf 125353990062096)) (node (lf 10773348923200854310916) (lf 118211393151111) (lf 17248952529) (lf 139648580960286))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8a20cc419092d 0x2082493c1b306d2 0xf9425b49298622 0x1a843a587169257) (w 0x8341ac82e6925b 0xb34180420d81ea 0x3d410382e6925f 0x24ce1ba86429263)) (q (w 0x24d61be83870499 0x12f2390c7590e41 0x14ec26249378a32 0x24ee3ae87069273) (w 0x1a7449ec75d0da9 0x24ca49fc14d05ea 0x1d643ab49418a3e 0x250e087814c8eaf))) (q (q (w 0x1a724a2c5c50c81 0x252625c89479276 0x1c24340875f0c85 0x252e08982f48d03) (w 0x1d6a4a6c123098d 0x47c008494f8eba 0x1a0425c49518232 0x2556089852512a7)) (q (w 0x255e07d83d70965 0x256616a82d302e9 0x1ff249bc10b126d 0x256e476888f03c6) (w 0x25761bd83850499 0x23224afc1dd02c1 0x258e3d8896189ba 0x2232354c7590d51)))) (q (q (q (w 0x259647587fb03c6 0x1a4c4b3c7550df9 0x1d743894969883a 0x15544b6c75b12d7) (w 0x1b463a586d092df 0x15524b8c7130aa9 0x1b94341c6830e36 0x248c32d888c92e7)) (q (w 0x1d0438549759242 0xe5418249778e4e 0x25ee1ca830092f3 0x1c1a4bec4dd10f9) (w 0x1c4c2ab497f92d6 0x1a1c38384b69303 0x26164bf84b69307 0x1b9438dc71d0e35))) (q (q (w 0x25ce4b983a4930f 0x190a4c4c3f90991 0x188431c498b92de 0x263e1fd84ca931b) (w 0x80410488f50499 0x264e26e88629323 0xbca4cac36b0c85 0x1d7436f49978622)) (q (w 0x266e49e86de9333 0x1ef24cec2010499 0xad4126499f81e6 0x9ec13b82f29343) (w 0x9ee16183bc84ef 0x207a4d1c1d5034d 0x3cc42349a581e6 0x1cee3ae873a934f))))) (q (q (q (q (w 0x215a4d4c0f3107d 0x182431c49ab81e6 0x26be079885a935b 0x1c024d8c0f310a9) (w 0x8fc20e86c30e22 0x26d611283029367 0x39c4dbc2d105c1 0x26ee16183b49373)) (q (w 0xb9a4dec3fb0021 0xe241dd49bf8402 0x19fc36249c183ba 0x89418246c5847e) (w 0xed24e2c3811387 0x271e1a88201126a 0x267a4a6c53f1299 0xb34170499f81da))) (q (q (w 0x272e12b824c9393 0x42367c7590d9d 0xfec26447599162 0x27361ae82e09163) (w 0x87c18249cf81f2 0x274e1c6824c93a3 0x26f24ccc9990eb5 0x1d2c3a449bd878e)) (q (w 0xef24eac6e30e93 0x1c8a4ebc2c30cc6 0x183c18147238eba 0x1b0e361823e8ebb) (w 0x17dc39dc73b0eb5 0x25123adc5c50c8a 0x1c1c25c49d99332 0x276e38987078d0e)))) (q (q (q (w 0x1fa400849dd8aaa 0x48c093811d0fd3 0x22644a887ec93bf 0xb344e6495193be) (w 0x277e28b89dc939b 0x27860f383570779 0x56a4f1c4e50c21 0x7242a949e580fe)) (q (w 0x27a61b582f293cf 0x1e424f5c0e902c5 0x1d2c38449ed837e 0x12dc4f7c75f0e13) (w 0x1bde3a586f693e3 0x27d620989f38e2e 0x1b5a4fbc6210c99 0x27e63af86d78e96))) (q (q (w 0x9324fdc64305e6 0x18d417349fd86b6 0x27f61a589fc93ff 0x15544b5c96b0da9) (w 0x6fc1b4851905f6 0x26764ce82e29403 0x12da501c2cd05c5 0x25b43214a058a2e)) (q (w 0xdbc28f898a940f 0x69c192839a9317 0x19fc33e4a098356 0x19fe16880ce8cfb) (w 0xb841c5825f0499 0x282e166892f05c6 0x1532506c2d30c21 0x28463b18a0f8e36)))))) (q (q (q (q (q (w 0x26da4a0c9410a3e 0xd8432149b781c6 0x2856169824c9427 0x154450bc9870745) (w 0x26164c285509433 0x155a50dc1d10aa1 0x189c1264a1d88f2 0x1be638e86f8943f)) (q (w 0x2572352c6850d49 0x7641de83bb06a6 0x288e07f81509443 0x155a512c47f0aa9) (w 0x19d40014a2788d6 0x5ac0d446758cee 0x28a607f814c8cef 0x1b62515c2cd05bd))) (q (q (w 0xc3c4f446d98d0a 0x1a1634286d2945b 0x28aa369c2c10765 0x27cc2ab4a2f841e) (w 0x28ce23c88369463 0x8fa51ac479081d 0x1bfc20e46bf8d7e 0x28de1a2824c8dff)) (q (w 0xd261ac83490499 0x168c30483231339 0x1cfe3a0873e933b 0x155c2fc8a398e32) (w 0x28f615b824c9477 0x1de251fc25f05c1 0x1dba520c47908fe 0x24b42ab4a4380be)))) (q (q (q (w 0x7440e287c0948b 0x19c43378002948f 0x19c61c083b28cdf 0x43c4a189470975) (w 0x292e0e285509493 0x287a526c3830c9d 0x1d2c3504a1f8b46 0x293e310864e8d43)) (q (w 0x1552528c05d02a5 0x1c4c2a84a538be2 0x295e1ca865494ab 0x1a1e34386d505ed) (w 0x155236ac08f0171 0x6aa52cc4bd12fe 0x145c41e4a5b8702 0xb543084a5d9056))) (q (q (w 0x5a40674a5f8946 0x128c16a8a6181ca 0x299650e885494c7 0x155a533c4790a99) (w 0x29a61d38987930e 0x2d2535c47914b1 0x1f405d4a6d80e2 0x25561ba895494df)) (q (w 0x1842538c49f098d 0x1c3a194c32b0652 0xcae293841d12ce 0x29b2293c28b0165) (w 0x20c0b1470f8116 0x29b615183a492cf 0xd7a51bc34d146d 0xb14537425f84be))))) (q (q (q (q (w 0x29ce24f84b294df 0x190a53ac4a70c21 0x2b253bc52506de 0xabc51b40ad8516) (w 0x24d253cc3bb076e 0x29ee1db83bd0576 0x2ea53ec47d0825 0x171431f4a7f8142)) (q (w 0x2a0e3a5875e9503 0x2a1600380050275 0x1312543c5e30499 0x129c2644a898a56) (w 0x2a3609787589517 0x2a3e1de825705cd 0x2a461a88915146d 0x2a4e2ba89770975))) (q (q (w 0x90c167821305bd 0x13c0288302952b 0x2a660178212952f 0x3bc0b1802305c5) (w 0x2a7615883ba9537 0x2572541ca830e49 0x2a7e1db83bd057a 0x156a393c7410e4d)) (q (w 0x8ba243c4870a56 0xbfc1808283024a 0x170c1f0857a9543 0xb84190825e9547) (w 0x3ac173425f85c6 0x2a9e027857a954b 0x28dc4ae82830775 0xaec4ae4aa9869a)))) (q (q (q (w 0xa52555c3b7077a 0x2aa44ae82af0142 0x2aa6555834d146e 0xde41bf82bd0499) (w 0xbfa556c3b7077a 0x24ec3a3422b8456 0x932558c4b9155f 0x5ac1964ab386f2)) (q (w 0x27be4f784b8956b 0x29c255bc38305fd 0x16c431c4ab9899e 0x272e14289ca9577) (w 0x272a547c34d151d 0xef417082e7059e 0x2afe07984b2957b 0x1052560c60d05bd))) (q (q (w 0x18341714ac388fa 0x2b1e24f8abe958b 0xc0a33ec67d0005 0xf942ba4ac9845a) (w 0x2b3605081aa9597 0x274a1cec3210739 0x91c1af49d38726 0x2b4610882e2959f)) (q (w 0x193c569c28d05fd 0xc0a56ac6210726 0x2b5e166892f0512 0xe7256cc623049a) (w 0xb8a1cec92f15ae 0x140a04a3f947e 0x17142fa4adb800e 0x2b7e2e1865495bb))))))) (q (q (q (q (q (q (w 0x24ba373c6e90dcd 0xf942b94ae193a6 0x14944f78a7695c7 0x2b5c505839c95cb) (w 0x24ba1cec2cd05c2 0xf945494a0b8706 0x2b544fe4a938b8a 0x287c3274ae7859a)) (q (w 0x12cc1ea821295d3 0x1240594aeb85c6 0x2c09e4aed8086 0x25741dd413d827e) (w 0x1d2c392413f83c6 0xd541a3824c8e4b 0x1d2c1438a4e8e97 0x2bc601284b295df))) (q (q (w 0x1aba579c3810609 0x27541d346af8dd2 0x19442ee8a1e95eb 0x4844bd4af78ca6) (w 0xaf41de4af9859a 0xe3c3284afb869a 0x18e257eca1f049a 0xb8455e86090b3a)) (q (w 0x84a55ec351076e 0x2b257fc02904c2 0x168c31440498092 0x17b62cf85ec815b) (w 0x101a2f4c59f0bd1 0xf2c2af4407878e 0x10161e384048abf 0x17aa1efc3c507bd)))) (q (q (q (w 0x16742de45eb8b3e 0x16fe2ce85be8b7b 0x2b1a2e0c59d0b81 0x16642d7462989a6) (w 0x86e0fd821a8b5f 0xf4210ec1fb0439 0xf0c1f743d18782 0xfce1e183f287df)) (q (w 0x17521f8c3c307e1 0x166c2eb45d58b36 0x174e2cd85d28baf 0x27120fcc1f903fd) (w 0x79438741ff8262 0x27160f08aaa8e1f 0x2aa21d8c3b115dd 0x19ec0014aa983c2))) (q (q (w 0x19ce33980028cf7 0x8fa001c6790005 0x1af411f46798d76 0x8fe360823e8d77) (w 0xa0235ec6c70501 0x1bec20e42818d92 0x1b1e37e841c8d83 0x1072364c7010839)) (q (w 0x1d0435e441d8e06 0x1a8e38e86a28d7b 0x1a52356c6e90d59 0x1ba414046958dd2) (w 0x19e63a986788503 0x19ca360c7530d81 0x1d5435d46738eaa 0x1b1e3aa86c68d77))))) (q (q (q (q (w 0x1a5a346c7450d19 0x1d1435846978e8a 0x1ad63a286b48d63 0x1bba374c7450dd9) (w 0x1cdc00146ed8e8a 0x8fe39b823e8007 0x19ea377c7110de1 0x1c44364467b8e22)) (q (w 0x1ae636e86b88d93 0x42347c6dd0d1d 0x109c00846dd9152 0xf261e48010884f) (w 0x421e2c3c50021 0x229c00846f19012 0xefe1df80108df7 0x421e3c3c70021))) (q (q (w 0x108400843cb8796 0x10b621680108843 0x4237ec8270021 0x225400847019142) (w 0x1c4643d80108e07 0x4238ec8b50021 0x22b400847379172 0x1d1644c80108e83)) (q (w 0x423a9c8610021 0x1e7c00847559146 0x202644e80108f3f 0x42413c8450021) (w 0x1f1400847778eee 0x3e00784308023 0x10c2004c0090861 0x6fc4c5400d801a)))) (q (q (q (w 0xeae1d583b08863 0x1f621d8c1131401 0x84a19cc3370672 0x1f161718a3f0046) (w 0x24006800f0eb1 0x46c3ac48459222 0xda44a54861824a 0x1d9436c82f490f7)) (q (w 0x28fc1af82e0912b 0xb8a44cc6090c4e 0x2286104889d85a2 0x1bf2451c9d30601) (w 0x213a453c0e101e2 0xe62454c84707ca 0x18844fb86510522 0x21542e2884e915b))) (q (q (w 0x22e610382e2916b 0x8941e4494b859a 0x185447d498b8eba 0x2132555c6131403) (w 0x1bf2563c6150c2e 0xeea577c1250236 0xeae3a583ab070e 0xedc15782bb1565)) (q (w 0xdfc1dd4ab3877a 0xeae1d583b69603 0x12ca581c1d11439 0xa3c0594b0589a2) (w 0xac16f4b07850a 0x2a5654a82cf1613 0x1052585c4790829 0x98c2de4a319462)))))) (q (q (q (q (q (w 0x18843284b0d8882 0xb3c54a82e0961f 0xaec157824c952b 0x2c4608186748577) (w 0x1072589c5110c85 0x17ca58ac46f08ea 0x144c2a84b178b52 0x2ad61678ab49633)) (q (w 0xb44253812d019d 0x1a6a58dc0e302d2 0x16ba08bc1170006 0x154234dc6c90e5e) (w 0x40c17a472f92da 0x2c7e1c08300963b 0x2c8e1668b21826a 0x2c3a592c5110aa1))) (q (q (w 0xe243f14b278a7e 0xe0c3ff4b2990ee 0x16f2594cb290702 0x14d44224b2b8882) (w 0x2cbe143824c965b 0x8fe1a1823f0db5 0x196c29f8389161d 0xe00186988687)) (q (w 0x15c234cc2570425 0x147c32246db8b8a 0x3ec1df4b3186ea 0xfdc20d4b3381ce) (w 0x2cde1fa8938966b 0x110459cc4f11089 0x140c59c4b3b931a 0x127c2688b371673)))) (q (q (q (w 0x2cfe069867a967b 0x1c425a0c5c50add 0x2d0e004800d001e 0x1cda5a2c08b0179) (w 0x2d1e48c8009001a 0x2ca5a4c65b161d 0x17ca5a5c09d011e 0x2c425a6c5990b36)) (q (w 0x4cc4c74b11821a 0x2d3e4a78642931f 0x132a458c1331161 0x4cc3ac4b518a7a) (w 0x4dc5464b53825a 0x9c41398640951b 0x2d5e32d898c96ab 0x1312382c6c10e09))) (q (q (w 0x134426343f987f2 0x195c4fb4b59893e 0x2d761ca8b0e96b7 0x2d7e2cf828d13f9) (w 0x2d8609b812f0e39 0x2d8e138826f05f1 0x2242001c00301b5 0x15ba5b2c7e50a7e)) (q (w 0x1f62226c44d08a6 0x2722229c351069e 0x1a943a84b6786a2 0x2dae1a88a2a96d3) (w 0x18fa5b6c3830769 0xd943214b6f8b36 0x2dce5b4861e96e3 0xa5bac3650745))))) (q (q (q (q (w 0xbc1e24b778182 0x2dee23d841496f3 0x24007800d0e01 0x19542ec866c96fb) (w 0x13444c44b7f8ca2 0x3ec38e4b81893e 0x2e1637c874e9707 0xea44eac9d50c3d)) (q (w 0x2e2602884cc970f 0x190a5a1c8891685 0x42417b4b8b8a36 0x12cc21f850a971b) (w 0x2e462da898c971f 0x141c3c54b9386b6 0x3c1e34b958ed2 0x2dd61998b74972f))) (q (q (w 0x1d125ccc6571725 0x235c0078009001a 0x2e761bf83b49737 0x2baa5cfc3810769) (w 0x255c16880e7147e 0xfec09b84c895d7 0x2e8e24f84cc9743 0xbd24fac9f50aad)) (q (w 0x24d457b4ba5927a 0x24d45744af78cbe 0x2ba632f82bd0562 0xee25d3c3fd0af5) (w 0xfe25d4c2c703c2 0x132a1fcc4d1093e 0x10fc1ef4bab87c2 0x1c0738bad8966)))) (q (q (q (w 0x2ec63118638975f 0x2bf2397c72f0c85 0x2e4c58789f70522 0x27f42da86389767) (w 0x14443644bb5849a 0x144437f4bb78a36 0x3c5a34bb98a36 0x14fc3f54b479232)) (q (w 0x117c32a4bbb919a 0x2efe22a8496977b 0x2aa453c8291146d 0x155a554c1e1138a) (w 0xac4126447788ee 0x2e4c49a42bd857a 0x2f0630482e29727 0x13325e1c2bd0769))) (q (q (w 0x2f1e07f8bc587c2 0x2f2607c80fb0021 0xef25e5c34f05cd 0xfec5cb4bcd858e) (w 0xacc05c43fb87ea 0x3c0068740972f 0x2e9436f4bcf921a 0x2f4e07383c697a3)) (q (w 0x2f225eac49f12ad 0xdac5d24bc981ce 0x157e2d0855e97af 0xdac5eb86df074d) (w 0x2f6e07384b297b3 0x17a2584cb0905c1 0x2c3c4fb8bdd8522 0x2f86020841a97bf)))))))) (q (q (q (q (q (q (q (w 0xf224ecc9d9074d 0x25b431f4be3894e 0x2f962e2896d8aa2 0x2f9e15980a10171) (w 0x2fa607c834905c1 0x2f0a5f5c4b105c9 0x17c5bd4bc3952a 0x2fb602b815096f7)) (q (w 0x2fbe084836905e9 0xfba226c44d0aa9 0x85c179403f807e 0x11242b74bf186ce) (w 0x1752224c44d0896 0x7c05c444b8e66 0x14742aa444d8176 0x2fd610f82fe97e7))) (q (q (w 0x10125fbc5350989 0x130e027845d0986 0x15445fcc71b0e9d 0x2ff608984b897f7) (w 0x2ffe0e7847b0aa9 0x2e405d801f012d 0x300607f8304803f 0x25a601c0970179)) (q (w 0x96c0138443031a 0x20ba013c0b50176 0x2a3c49a418d8c2a 0x184c41d4a8f8cc2) (w 0x20e4603c4f9180b 0x302e3328abc9813 0xb82606c6131071 0x149425c4c0f934a)))) (q (q (q (w 0x304616683028a4b 0x2c021d5c3830755 0x2ab41a3874b057a 0x304e30b8838955b) (w 0x2afa60ac73f0be5 0x2a6c0128c178c1e 0x2ba62ec8ae89537 0x20da60ccc0d1075)) (q (w 0x1542084c1b9682 0x307e4b78644983b 0x1eea4eec47913b9 0x276c2a84c218a0e) (w 0x30961f289849847 0x15c2613c96f1661 0x30a6322875f0e4a 0x1552615c129098d))) (q (q (w 0x17ec5ab4c2d97f2 0x293c2ee874b076a 0xeae32d83aa8bf7 0x2ab2617c65b149d) (w 0x1c40b14aad8cc6 0x30ce49d892a9863 0x253c25c82ed0c85 0x11fc2fc4c359276)) (q (w 0x28ee23f8a3a986f 0x2b445774c398546 0x29746114aef859a 0x30f61f28a589877) (w 0x101a61fc4790a32 0x1c437e4c4188ba 0x5740b18119023e 0x47c0b04c4383b6))))) (q (q (q (q (w 0x1912622c06503b6 0x37c37e4c478b8a 0x310e6228c4301de 0x31262fb8a390aad) (w 0xeda60acc150e31 0x1dba625cafb126a 0x6bc0f582971476 0x1dba51dc3b7076a)) (q (w 0x6d40e487df1886 0x4a461d882a9887 0xb3456a8ad701fe 0x208c3dd81cb1252) (w 0x20d41a8835d13fa 0x207c41c8c09105a 0x159c54c4ad59826 0x183c31c8abf04c6))) (q (q (w 0x2b5417082e70c12 0x98e609881f01e6 0x20dc3b7847f13bd 0x196c33181eb107a) (w 0x2a6624280b68acf 0x11c415856703ee 0x58c07f811f024e 0xf7c12b806d02be)) (q (w 0xbc4168aff0426 0x1eec0068c430aca 0x141c5bc84f10a06 0xb9c30782d1157e) (w 0x3024416883505c2 0x98c609881f01e6 0xbe60282630c6a 0x98e0ae804102c5)))) (q (q (q (w 0x1374017c02f1071 0x159e30b881e8acb 0x185c40f89a516cd 0x301256acc191072) (w 0x2cbc32a4aff86a2 0xb9c12b8609059e 0x3cc57f83b305c2 0x208441a830d103e)) (q (w 0x7741c4883915aa 0x20b441585190fbe 0xbc269850d1812 0x95c2698a5c84af) (w 0x95e0178c09105a 0x3062597cc350e25 0xc3441c4c1386a2 0x2b544108c13103e))) (q (q (w 0x20dc49a8a3a9827 0x185441785b10b72 0x188431c85a5106a 0x20b4606883b0cb6) (w 0x28ee41c8c131812 0x1dbc41b81eb1799 0x1f7a5e6c47b08f2 0x1c4c4a781dd1266)) (q (w 0x284c1db49338a9a 0x1534389894f1266 0x20a4604882d179a 0x2b5441082570aca) (w 0x24ce51d883d1826 0x1c4c61a84d31055 0x198c41b84790a9a 0x15944148c09105a)))))) (q (q (q (q (q (w 0xbc56a882104ae 0x28ec41e89331832 0x207c1668c0e805f 0x208c41c83171252) (w 0x2cbc2aa4257805e 0x6fc28c85548acb 0x284e1f08a049267 0x27f456b8aef0319)) (q (w 0xc5c494881f134a 0xbc41188351072 0x2ca017cc1904ae 0x12e212bc0a10506) (w 0xa44569492981fe 0x2b4e24f84c89477 0xbc3ca831b1071 0x2bbe271854495ab))) (q (q (w 0x180a2fdcb930bf5 0xf9425e4b2f88d6 0x31c02686fc979b 0x303e166830105fe) (w 0xde4126820f0319 0x2dac5848c0f06fe 0x2b54411883516ce 0x207c1898821059a)) (q (w 0x301401787950632 0xc6440f8aff1072 0x208c01787951072 0x9741da402f95aa) (w 0x25de4bb857295ab 0x2a0239dc73b0be5 0x28ec50f4a119422 0x2bfe4e986530ca2)))) (q (q (q (w 0x303e0f082bb0765 0x1f7a609c3710c81 0xe0c1c0883d0a3e 0x6ac0ec81749833) (w 0x24ec25d4c35835a 0x310e1f284ba9877 0x1902117c283045d 0xd645174c4d9506)) (q (w 0x314607a8ad0989f 0x308a629c13715a5 0x7ec1794c558a1e 0x316608784ba98af) (w 0x27aa62dc93d0e8d 0x7142ab49eb80ee 0xb841688b7898bb 0x35c0a64c5f85ce))) (q (q (w 0xc3c0e8814c98c3 0x319618783a698c7 0x1a0628b836b0d01 0x194a633c3c318b1) (w 0xa4c0d54c698bba 0xf0c51a4c6b8ca6 0x185444f43c18782 0x2abe557861e946b)) (q (w 0x8241734c6d98b2 0x31c62ec864c98df 0x253624f84d31299 0xefa298c5310ca5) (w 0x22ca1dfc00f0012 0x572639c61309f2 0x20c0af4c7583ba 0x31e65c2861e98ef))))) (q (q (q (q (w 0x194a63dc3d50965 0x316263ec5db0a82 0x18e263fc7471276 0x32062dc862106aa) (w 0x532641c7490c3d 0x11742644947928e 0xda43974c85898e 0x76c4f24c8783a2)) (q (w 0x12fe4a384be93cb 0x4244a3c30b05e9 0x76c03e81589913 0x323621f84b29917) (w 0xe8a647c3fd1271 0x6fc2a84bd197a2 0x324e0dc85509923 0x131a64ac36b1289))) (q (q (w 0x132a64bc4c5009e 0x326e0998c9987fe 0x54264ec1330999 0x2f743284c9f80be) (w 0x145c4ca4bdd8c9a 0xf5424f8b049943 0x328e30a889f160b 0x13321e0cc790781)) (q (w 0x25741d94c7987fe 0x329e0d78550994b 0x31ba654c7470c3d 0x1854459889f06a2) (w 0x320c38b4cab8c26 0x263a657c313195b 0x6dc1d14cb18a7a 0x162c4124cb386d2)))) (q (q (q (w 0xb4425380ce996b 0xaf2067c11d01be 0x341df4cb78c46 0x2ec62d88bb0877f) (w 0x180a1dfc8a5077d 0x49c64c4cb9850a 0x32ee2c688249933 0x31ea134c2690b7d)) (q (w 0x11643294c7b8946 0x11f42fb4cbd88ae 0x99c2df4cbf8546 0x330e2528c969983) (w 0x22ba662c6f70dc5 0x129c4c44c7398e6 0x26261b58640894f 0x1f12663c0ff05e9))) (q (q (w 0x32d444f4cc98106 0x22ba665c8af0c2a 0x27541d14ccd8c26 0x2ece32b8bb293ab) (w 0xf546578a270835 0x12b428387c3038a 0x185c4218b3307ee 0x22cc28184f1077e)) (q (w 0x22ac1e08893199a 0x226c42f83131996 0x20921dfc8af18e6 0x224c59983bf00de) (w 0xc4c66588ab0782 0x22bc30b884310be 0x319a1dfcc731136 0xefc6518897155e))))))) (q (q (q (q (q (q (w 0x332c45583c11126 0x31cc44d885f0626 0xefe4578a35115e 0x227a3e1c615115d) (w 0xf0444987c31976 0xf064578c731136 0xf061e08cb51155 0xf061e087c3113d)) (q (w 0x19323e1c1cb0745 0x3cc655489388be 0xc3441288791086 0x217c45783c10622) (w 0x106a1dfc3bf0f3a 0x132c03683c188ae 0x14642a8485f824e 0x225e20384c490f3))) (q (q (w 0x131a455ccbd0c05 0x37c4504a27894a 0x2abe0708c7a946b 0x2cce092806d02c1) (w 0xc12633c1d3170d 0x183c1804c738706 0x328e113830298f7 0x57a655c0f305c5)) (q (w 0x32aa016c025005a 0x2094657c2cd0412 0x185c30a8843113e 0x3cc5b3489f877e) (w 0x2b5656a898c996b 0x58244fc89f115d 0x33240af4cbb8106 0x3326296864c997b)))) (q (q (q (w 0x280a0b7c16f0659 0x1d420d4ccb8412 0x2ad61c78ab480eb 0x132c263840317c5) (w 0x82416782de97c7 0x268615489a0999b 0x333e1b883731365 0x86a668c35d0f81)) (q (w 0x334e2b7857304f2 0x52620981490aa9 0x33560e981bf0ed5 0x1e7a4f6c1d113d9) (w 0x1eb4004800d001e 0x128c073867e99af 0xc9619281748cff 0x120e241848d0019))) (q (q (w 0xbd2246c9d3149d 0x1f5266cc93d021e 0x245e74cdb8a0e 0x12945fb4bcf921a) (w 0xc9619281a6894b 0x2fde04184dd02c5 0x337623d81bd0aa9 0x17a266fc5bb0ad1)) (q (w 0x12e2149c29308ce 0x76c0ac4ce18a2e 0x1db403e880099c7 0x253c53b4ce58546) (w 0x33a628b8c2299cf 0x1542675c3610e5d 0x2fd2676c1d10a2e 0x147c2a84cef86fe))))) (q (q (q (q (w 0x33ce0fd8ae299e3 0x162c40b86db1025 0x1c8c0fd88010b02 0x3ec45c46db8e8e) (w 0x33d609b89b49173 0x20625eac4d117a9 0x18544084cf78c26 0x206c5b5820919f3)) (q (w 0x33e267dc81919ee 0x1db267ec8190b16 0xa5c151823d00ce 0x1bc418d8b870442) (w 0x39c3c9832f13fa 0x8246658cab05be 0x1ee40e586151022 0xb3440a89cf1172))) (q (q (w 0x201c67b881b1032 0x200467e881719f6 0x33ee67d8800939f 0x2b9a67ec61f1031) (w 0x1b6c16f881d0cb2 0x206c16688150412 0x33e44e7880f19ee 0x273e400881919fa)) (q (w 0x33e2573c0ef1295 0x3cc40c88011996 0x201c4e7831b0f26 0x1bc24e7c81919f6) (w 0x2b9267dc0df01de 0x32c09d4cff8216 0x1bb439a4d01844a 0x12540f680ba9a07)))) (q (q (q (w 0x341e2b888129a0b 0x32a2684c60f05c5 0x34364f48d0b927a 0x2c9a687c1dd076d) (w 0x2e3462b87dd06c2 0x17645274b8d83f6 0x33cc2c7880a9a23 0x203440087470e46)) (q (w 0x20741b487dd164e 0x202e4e7880506c2 0xed455d82c31785 0x187a593c81506a2) (w 0x2c9c40383111016 0x20644e7880506c2 0x2c9a405c81d0c42 0x2f0e31088151726))) (q (q (w 0x316e30f8c5b18ad 0x2f0c40383111016 0x273c4028819103a 0x33ce1b08c5a9017) (w 0xc4440588131a22 0x206440e8bc3100e 0x27a2405c9cf100a 0xed24f4c1fb0622)) (q (w 0xd4440a8b27196e 0x2f0e0798c6e964f 0xc4c3c986151022 0x32de4e788051002) (w 0xd8462d83511032 0x20644e78805164e 0xc4468589e8964f 0x20144058b27100e)))))) (q (q (q (q (q (w 0x2062405c819139e 0x33ec64549e98c2a 0xa8c11e876d0442 0x72c5c3829719ca) (w 0xcbc4fe835d0f72 0x205c27c880f102a 0x7ec17b80ff1016 0x20044f488110412)) (q (w 0x1b6462b83690fba 0x201440c8cfd0ea2 0x20444008bc3139e 0x33344d0480b93d2) (w 0x202c4038351076a 0xd8440089e91022 0x33f43a886d918ae 0x202e4e78805102a))) (q (q (w 0x33344d08cf30769 0x20644e78805102a 0x200440c8cf906a2 0x43c5c6880c93d3) (w 0x7ec51682f7103a 0x1e4c4f488071a16 0x20644e788051016 0x201c1a88cb69017)) (q (w 0x201440c880b0622 0x74c2ab480b939e 0x1b6c30f49e988fe 0x207430a8cb71022) (w 0x202c1a8865b1032 0x1334028823c8db7 0x1bc440680550a7e 0x39c307810f02a6)))) (q (q (q (w 0xb7c3c980d101f6 0x1f7410481db05ce 0x1db41b480ff1002 0x1c6c4f48c5705ee) (w 0x1d443a786d90d4a 0x185430f866b1022 0x203c4e7880503f6 0x201c2f7880b09f2)) (q (w 0x28b640c81af0db6 0x201451683111031 0x28b636d8807139e 0x1db466682ab1479) (w 0x1d3c38d89e91002 0x1854188861f1022 0x273c40288151032 0x201c51684f9101e))) (q (q (w 0x13e43354a2d8db6 0x6aa51ec5ef1016 0x43c04e880d0a7e 0x3ec07387930de2) (w 0x1f7410482e701e6 0xda407f88010eda 0x315c17b89e906c2 0x1d443a786d90e36)) (q (w 0x1854188861f1022 0x7ec5168a3d1032 0x13e440789cf100a 0x341a378c6db100e) (w 0x1e4e0fd85c30bc6 0x204c2b885f10aad 0x2843c982950446 0x249c1d187dd06c2))))) (q (q (q (q (w 0x1c8c38d88010eda 0x1d3c14b82a30dce 0x187c5c387510e8e 0x72c0fd88190622) (w 0x27f41ae87b90cd6 0x1b6c40386f1065e 0x203c4e78805102a 0x1b6e2f7880b09f2)) (q (w 0x201c40e83111a19 0x205c33186571032 0x273c40281fb0db6 0x27e432041fb9016) (w 0x1bc628b863e8db7 0x2fda3b6c47b0aad 0x2baa3c9c1ef01e6 0x77465247b98946))) (q (q (w 0x20061a28ccc8fbb 0x2a72402c1c102a5 0x312c57d8a37126a 0x7ec67b881a900f) (w 0x202e0dc887883f7 0x2c5226fc4df12cd 0x3382347c0630d1e 0x1d2a406c10f0d02)) (q (w 0xaac53f480f8bba 0x204e1b783a29023 0x2056286846b0aa9 0x16f240bc6171031) (w 0x11fc341425d84ba 0x129e08e84a68d07 0x7ee0fd88171005 0x9a23cec89f0f39)))) (q (q (q (w 0x196c6404269888a 0x200e32b8d10888b 0x129a40bc4dd155d 0x188444c44a789b2) (w 0x206e1878bee9033 0x271a40ec30f1965 0x166434d48798cb6 0x201e32f88068d37)) (q (w 0x17ea44cc65f1725 0x107c24d45fb8cbe 0x128c5d7449b893a 0x227e0638a8a893b) (w 0x2cfa4b3c20116d5 0x27da4e3c1fb01aa 0x11ac20949cf8cb2 0x41608284ba93f3))) (q (q (w 0x25240a64a2d87ca 0x28f618e82f29293 0x15ba545c2730ae1 0x43c0a74a9d87ca) (w 0x23d45be4aaf8626 0x2c9e30a88fc95d7 0x5d259fc0fb17a5 0x2df60d581ad03aa)) (q (w 0x58a5c6c0ef1861 0x24825c9c4db03de 0x2aac47c4baf9556 0x2ebe1a88baf0c32) (w 0x24545e1c6131221 0x81c5d782e697a7 0xc42c5826897df 0xd445f783dd0ad2))))))))) (q (q (q (q (q (q (q (q (w 0x1dc10382e7158a 0x10b4285426981e6 0x146446f4bef8842 0x145c3ff4c318a3e) (w 0x23e23ffcc310fda 0x312e4908c318c32 0x2a4262bc3511555 0xaa44d08c5b9786)) (q (w 0x8245f7804d047a 0x9a40ab8baf146a 0x32061a7834506a2 0x88451bcc5b146d) (w 0x1ac0ac83af047a 0x3cc51a820917de 0x32041a7835104d2 0x250623d8940875f))) (q (q (w 0x1e221d7c3af175d 0x18543ac4baf8392 0x31bc1108c5b8e02 0x320607982e105a2) (w 0x1ffc652c5e30ca9 0x44c6114cb38a1a 0x185443488d10fe2 0x21cc5fe88da9847)) (q (w 0x1c4c49d8c230ff6 0x24d46594bfd8aa2 0x2ff61248bfd0ffe 0xecc0a08291154d) (w 0x6bc5fe4aa782b2 0x8e42c887dd154e 0x9a412482a91902 0x272463784d309ba)))) (q (q (q (w 0xb84168860d0c12 0x3cc1d782e70402 0x2ff630a8910954f 0xb3c553824d1322) (w 0xebc173820105c2 0x2ff447a4aa781e6 0x3cc1d78c6f1903 0x17fe2ff8a6e9967)) (q (w 0x21cc3c489411245 0x308a4a0c7fb12c2 0x184c3fe878b037a 0x3cc4e48c6f1282) (w 0x134c32f87ff0cc6 0xb0c1d9828f0bfe 0x7ac5558940837b 0x31bc331865f037a))) (q (q (w 0xb84167824d1392 0x2a9c1618cb30fba 0xebc07982e70402 0x107c214850a837b) (w 0x25063ff8c228bff 0x30f24bfc97f0979 0x24143c4847b0226 0x1fec4b0887311b6)) (q (w 0x24d42c287ff1282 0x9ec1da81af03d6 0xb0c65987dd037a 0x27241738201154e) (w 0x134c07983af18de 0x9ee30a88e0837b 0x23aa1d7c1130a49 0x3cc637852584f6))))) (q (q (q (q (w 0x88411e4aa7837a 0x32ce30988ec987b 0x23ac5538cb786a2 0x31bc13d41bd837a) (w 0x2a9e47580f3196e 0x158c59885a712e9 0x1c4c2e18721129e 0xeb42a982950e2a)) (q (w 0x24822a9c1af073e 0x154c31c85638c32 0x14642de891b08fe 0x1e243fd88db0b1e) (w 0x11c02689a1049a 0x21cc0f581dd024e 0x2fdc0af891111f2 0xf7c1e683c50106))) (q (q (w 0x7f41008c8d0966 0x182430782d1059e 0x31bc17089c905ce 0xd4462541fd81e6) (w 0x9a40de8aa703fa 0x30f412645538412 0x2fbc217806b1342 0x169e30782d1171e)) (q (w 0xd141a7855305c6 0x3cc0fe834d06a2 0x7f655381bd04d2 0xd441a2834f0b4d) (w 0x3cc17382e3069a 0x2aaa2a9c1bd04d2 0x169e0fe85530412 0x49c2d38b571281)))) (q (q (q (w 0x6bc0ee815f0b7a 0xf7c131806b0b1e 0xb4464684b3078a 0x3cc17089c90c1e) (w 0x7f455381bd04d2 0x6f62a982010412 0x7f2134c61311b9 0x154c0de820918ae)) (q (w 0x15ec2cf8a86837b 0x11fc23d88c683fb 0x2400787768aa7 0x17da2d3c785001a) (w 0x2a022dec26f04f2 0x228424e472192de 0x11426548a181ce 0xf5c03a49418082))) (q (q (w 0x1486290863e80eb 0x19ba4b7c65916b9 0x7ec339466f83f6 0x19f60fd867c8ce7) (w 0x19ea33ac1fb0ce9 0x7ec361467b83f6 0x1b160fd86c48d87 0x19e235fc1fb0d7d)) (q (w 0x7ec35d467983f6 0x45e0fd81168d77 0x8fa4d9c1fb1365 0x7ec001423f83f6) (w 0x2a1e0fd8b768007 0x333a553c1fb1621 0x134c46d41fb83f6 0x147c3214b118f62)))))) (q (q (q (q (q (w 0x1adc10e4b3186de 0x138c2a34b778cf6 0x304061819297df 0x30f630d89208187) (w 0x2cc43b1871b19e1 0x187447c4b31837e 0x30a62e28c2898af 0x32de031866f0d11)) (q (w 0x2022666c4790bed 0x239c0078009001a 0x138c2318cd6999f 0x110432d8c2f161e) (w 0x1e9a672c35116ae 0x18543d84cf38c2a 0x24d42228cf78f4e 0x30ba672cce50f5a))) (q (q (w 0x10e420d480f901e 0xf4c646802119f3 0x33f60948a7099f7 0x341e5f184070995) (w 0x343629183e3096d 0x1bfa4a4c10b1291 0x174a688c5150a1e 0x87c50a4d1384e6)) (q (w 0x34561828301142b 0x28561828a151145 0x249a68bc9d30ca9 0x266e1b482f51336) (w 0x244268cc2270af5 0x184c48a4d1b8c2e 0x16742d186389a3b 0x34860b087ac9a3f)))) (q (q (q (w 0xb8430880c90db9 0x3262d085a31612 0x3272691c0eb0f59 0x185c4294c9d8806) (w 0x58406381629a4b 0x46c09286dc9a4f 0x214c1a886389a53 0x168c3098617122a)) (q (w 0x1c142404d2b8b3a 0x148428b8523086a 0x171456e84b90bee 0x15d221ac8a50b2e) (w 0x2a4468f44819756 0x1b72290c249122a 0x196c68f4523823e 0x1c1612489151522))) (q (q (w 0x2f0c48a865b1a55 0x1c6c2ab4bab9222 0x11fc0e78c489a5b 0x169c14b8665199e) (w 0x1094217842b0582 0x20d4161890d0b8a 0x24546958bab1232 0x185c65a88529a5f)) (q (w 0xc340de88529a63 0x1d2430f8d3110de 0x333c23f85f70e7a 0x34bc3d68d2b0cca) (w 0x10ac16085a7052e 0x24642e28425085e 0x20d4161890d1756 0x103a2d3c911122a))))) (q (q (q (q (w 0x127c308473d87ca 0x2eae16685a10b46 0x169a3c9c7930379 0x141c3e945a79786) (w 0x160430a8aea9787 0x10ac2178911106a 0x169c4808d2f884a 0x34c608884b88b4f)) (q (w 0x34ce06f80ef0db9 0x5d607580df02e9 0x34d608e80e102bd 0x34de027804b1411) (w 0x146432a83950fed 0x34e62cf85a30a1a 0x2f660e8810f17b1 0x1a0628b86810979))) (q (q (w 0xe9c69dcb4f0dbd 0x2bd657a861e9a7b 0x23d269fc3610c9d 0x1b641794d418c2a) (w 0x348c3e94d438ea2 0x1d763ae84c69a47 0x35162d0859f1a31 0x351e48682c50f09)) (q (w 0x1e1416289451219 0x34bc4a289009a93 0x169c444836b129e 0x34bc6a489009a97) (w 0x4841824d49929e 0x30ec1f284349a9b 0x24044a7893b052e 0x47436e44359a5e)))) (q (q (q (w 0x14fc32a4d4f824e 0x81c36e4d519232 0xb3417f4d538232 0xdac6a887f69aab) (w 0x167c2d1836106d2 0x3ac09181589aa3 0x167c2d18cc89aaf 0x2b9c69483029993)) (q (w 0x21bc42987ad059a 0x356618883170636 0x10ac09081290a89 0x45425d4d5b885e) (w 0x7441d34d5d87da 0x19346ad83029abf 0x21bc42987ad059a 0x168c18883170636))) (q (q (w 0x72c6914d5b8b3e 0x20d42c68d409a47 0x167c2d1864e9ac3 0x17e431689149ac7) (w 0xb1448684791a3e 0xe9c19781d30f0a 0x1cfc6b183610742 0x187c3a8874d0dce)) (q (w 0xa5c6ad8d61118a 0x20d42a485a71112 0x163464043a19222 0x24446ac8af48bf3) (w 0x18041648889052e 0x9242d382450742 0x31144f586dc8c5b 0x46464549eb9a4e))))))) (q (q (q (q (q (q (w 0x191c4d140dd81ba 0x2d40ac8185034a 0x19b20c2c09d023e 0x322c0ce818f0c6a) (w 0x1b74387808b01d2 0x27ac20c80dd030a 0x72c3d687f70fa6 0x10940d781d1037e)) (q (w 0x3a62a488890856 0x1c5c3a4861f1221 0x24420c2c4790aaa 0x614462858d158e) (w 0x1954429850d062a 0x167c2d182ff059a 0x18b41b0890d1112 0xb2c164823b01d2))) (q (q (w 0xe8430082450492 0x143432a419d8b4e 0x674437830f030a 0x22242cf85a30f5a) (w 0x8ec074862d06c2 0x91412482cb0592 0x180448688c50b4e 0x3cc17341858742)) (q (w 0x35645c38853065e 0x222414b89110c2e 0xb2411d80e9046e 0x180412282490596) (w 0x17e40c285a70742 0x9141d086010592 0x1b72074c5a70492 0x61606f80ef1666)))) (q (q (q (w 0x1b7407984db04c5 0xe862998654833b 0x2f4a20cc4db02c5 0x17e607488e70cb2) (w 0x349451a80ef0339 0x3564444419d8832 0x6760f6819c8833 0xea428081c30fa5)) (q (w 0x222414b8d1f065e 0x6743d68d1d0b4e 0x106430f87510dce 0x91411d858b0596) (w 0x239c2fc85a70492 0x168c69f40e981d2 0x3a441a419d8b3e 0xb3465540e99a82))) (q (q (w 0x21bc42987ad0833 0xc4418b831b046e 0x3a44884237805e 0x1406094830481d3) (w 0x34822fcc4f91229 0xe9a300c1af03a2 0x1d4469b86e7035e 0x92420b861f080e)) (q (w 0xba469782970856 0xc44074891906d6 0x29c42d388891222 0xa5c69e44179746) (w 0xc44074891906d6 0x18b62d388891222 0x231448684790eb5 0x1eb43c284d9058a))))) (q (q (q (q (w 0x18b40e881d30c02 0xa5c286852f11ce 0x24641b58d2f1202 0x8ec2d3888901d2) (w 0x351a20bc835082e 0x1b9c1d38d4b039a 0x20d430f87510e8e 0xa5c20b81230f5a)) (q (w 0xc44074891906d6 0x105e2d388891222 0x24343c282c51069 0x1b9c1d38d4b0376) (w 0xdac14b87510e8e 0x244418880e91232 0xc4430f85a71112 0x18062d388891222))) (q (q (w 0x105e30084170fed 0x180630b8bab10a5 0x244420b862d90de 0x222411b8910882f) (w 0xd8460042378b4e 0x187c6a487468c8f 0x92416580af0592 0x24442d38237048a)) (q (w 0x3502387c0e91232 0x1d6e48888350b16 0xdac21a8c0110dd 0xb2c38780af06c2) (w 0x1d3439f875b121a 0x924122861f0e8e 0x24642d388891222 0x8dc20b88d701d2)))) (q (q (q (w 0x1d1c3918572815f 0x2be11a80ae81d3 0x26ca11ac051080d 0x74469142378b92) (w 0x2be05788348597 0x145c08789ef0de1 0x145c46b44178b8a 0x169e07982e0886b)) (q (w 0x1c3e28b84790e41 0x43c1b588950c89 0x24ec621475b8a2e 0x334c33d86b69347) (w 0x1a042b689fa93d7 0xdac187875b0a2e 0x11e44b84681821e 0x1d7c384892a93df))) (q (q (w 0x1c82378c5170de2 0x1532384c51f0372 0x2a024fdc4790a2e 0x101a4f8c3e513e2) (w 0x74001404b8096 0x167c2d18a4c95eb 0x146c2e7863e949b 0x2a1e00e8a868b9f)) (q (w 0x128c16a812b14c1 0x2f4e238855694c3 0x1b3247ac58b11e9 0xa9c02e80570ce6) (w 0x24345fe88f49803 0xd9432048f5906a 0x310e3628b1497fb 0xe825e1c1c51785)))))) (q (q (q (q (q (w 0x42c43787f7072a 0x167c2d184b9021e 0x24041f08d448743 0x320647a8a81096e) (w 0x347e4a7893b106a 0x1d1a690cd1b10a5 0x1eb418d861f1a3e 0x347e1b5886f1222)) (q (w 0x347c48c86590339 0x22243328d2a833b 0x24446a8862c9a3f 0x253c49d8c808c5b) (w 0x187c3a38cd910de 0x24443d6831b106a 0x32041d089189903 0x187c3a3893b033a))) (q (q (w 0x347c48887ad0636 0x33220cec9151222 0x2d3c3a343a18cb2 0x1eb418d8c818c3e) (w 0xe8448c862d1222 0x24440ce88d71a3e 0x2444309891511ce 0xb3467a80c8833b)) (q (w 0x12f423c81488193 0x35142c383e1118a 0x1be43a3893b106a 0x1eb430f874f0e36) (w 0x52647a8911033a 0x253c0a48a811201 0x244447a861f0e8e 0x17dc12a85f28743)))) (q (q (q (w 0xe8430088d68c5b 0x358446243a19222 0x1c6c0e8855508f2 0x23d43d6861f0e9e) (w 0x2224664c911033a 0x167c1d08919185e 0x18544c843a186c2 0x222468fc85316d6)) (q (w 0x9241d0831b0632 0x1eb448888350496 0x2ac430f43a1922a 0x1eb408789110626) (w 0x348e4a78a809563 0x34be30f8d2b8e8e 0x167c2d1865b0c9d 0x1c6c5e185509a6f))) (q (q (w 0x21bc189861f0e9e 0x1eb4488819d0742 0x196c52643a1922a 0x33244448c471232) (w 0x2ac443781491202 0x253c1d0891511ae 0x23d4488861f0e8e 0x1eb450d819c8293)) (q (w 0x5220cec74f0e36 0x24420a4c9110c02 0x32243fb46019902 0x34dc382838910a6) (w 0x52443786011232 0x1d4436c819d1112 0x24543d689110c3e 0x347c43741498742))))) (q (q (q (q (w 0xc6c18983191112 0x92c12489150292 0x184c3d68911106a 0x17e447341499222) (w 0x145c69c8918833b 0x43c01b82f68743 0x1a345818062806f 0x1eb445285971a22)) (q (w 0x180600b814911ea 0x1802346c4750aad 0x5340a889e9006e 0x21bc382810f1112) (w 0x52428b83a11232 0x1a343a886a50db2 0x187c3a7871b1786 0x24540ce87ad1222))) (q (q (w 0x331c5ac43a191ea 0x14346a88b03118a 0x18063d688f50292 0x2044ab81e11805) (w 0x11fc462878509a2 0x1fdc2ab8a1d08d6 0x1c1448c85070a3e 0x2eac43786011112)) (q (w 0x9141d088d7093e 0x52441a80af084a 0x1d3c38d87510db2 0x2f0c47a89110c3e) (w 0x34943d6819d122a 0x10d4473419d9222 0x2a4433289190192 0x21bc42985210e0a)))) (q (q (q (w 0xc6c18983191112 0x20d43d689110492 0x3260ce89150292 0xe8a0a4c6bb0d65) (w 0x184c064419d86c2 0x52410e40c99222 0xdb41b286c28293 0x187c6738746848b)) (q (w 0x1ac05543a19222 0x10ac1248c8b02b2 0x28240d481750192 0x92c1cd80c9085e) (w 0x3cc06440ab8492 0x244430985f882eb 0x10d62e28a9c8737 0x34a21cdc39b11cd))) (q (q (w 0x148616680c91172 0x3222fcc6130e09 0x61465e460189ba 0x48416685890c02) (w 0x34bc48841858192 0x24ac0c288c48c03 0x243430f87471276 0xb3465189010c02)) (q (w 0x246428b88350a42 0x23120c2c9110736 0x1e14382c47b0b1e 0x6140d781db0aaa) (w 0x180448683a10fee 0xb342908ca31202 0x187c3a7871b0a2e 0x20d4488839b1232)))))))) (q (q (q (q (q (q (q (w 0x329c05541858192 0x2f5c1d780ff0fee 0x150c1cf818510de 0x12d4217842b0a92) (w 0x1c6c3a3893b0a2e 0xe6c48c861f0e9e 0x2222055c8351222 0x20d40558185837a)) (q (w 0x34841cd85490192 0xc440c288348157 0x2644655418590de 0x924166802f0c2a) (w 0x244405580c90496 0x214c0c28d1b10a6 0x24442a480c91a36 0x262a055c0ab0736))) (q (q (w 0x2b9c69486110946 0xb3406485a10b46 0x6164888d25106a 0xd7406e89310a45) (w 0x72c16587d31916 0xe6a125c0c90736 0x143c4d942cb8aa2 0xa7c1b182cb0a2a)) (q (w 0x165c5c383a304e2 0x1a343a886e7114a 0xc4430f874f0e36 0xe6c488818510de) (w 0x322c6a982e68597 0x11ac05d809d1a66 0x92c165832f0aae 0x20d43c281db00fa)))) (q (q (q (w 0x214c06480af13d2 0x21ec3fb874f0e36 0xc4430f87510db2 0xe6c488818510de) (w 0x2444444890d1a3a 0x126412585568597 0x195c301858f08d6 0x167421584250b3e)) (q (w 0x92e1cd8549015e 0x81c11e85850461 0x374118c11f0dba 0x1f4c3c2807d1916) (w 0x2bc12481cb03a6 0x8c206ec0c90736 0x92403e8c8b0232 0x1552057c0c9015e))) (q (q (w 0x26ca118c39b0e0a 0xe8c138829d06c6 0x1b9c4528597170e 0x21bc188861f0ea2) (w 0xe9a124c911030a 0xcf4362829906ce 0x11dc20e82490666 0x1e1411885150a1e)) (q (w 0x24540ba80dd015e 0x1fdc16588350496 0x1b9c36c871b10f6 0xc4430f87510e9e) (w 0xe6c45285971112 0x61443780ab1222 0x244442985f910a6 0x9f42b840ab8156))))) (q (q (q (q (w 0x185c05540af84ea 0x3c40af40ab9222 0x1f46ab8d2481bb 0x74c3fb87d30f0a) (w 0x27540d781bf0396 0x235c6a8839b0192 0x20d448883110156 0x616444818510de)) (q (w 0x20d41cd85490379 0x31da0c2c1850192 0x614692423189b2 0xf7c31441859222) (w 0x2ac46b80c9084a 0x9246a782308493 0x5d463782e7040e 0x61419780ab11ae))) (q (q (w 0x185c0648853106a 0x14cc4b740ab9222 0x5d61a88cd08193 0xbe20c2c5f31215) (w 0x2be43f742318ada 0x218c57c87ea8493 0x1b6036871c8497 0x219a14cc0eb1399)) (q (w 0x33943da42498492 0x2b6214ec7970f66 0xdfc12642cb8156 0xcf6055830106f2) (w 0x14a1cdc5b90ad1 0x2ac24643a1813a 0xf7e05589d2875f 0x2d22212c6370ad1)))) (q (q (q (w 0x44425d442b8706 0x12361c18650885f 0x219c4408b6b1095 0x49438e449991da) (w 0x28fc570811b0977 0x21d449282cd15a2 0x2ac42c87b311f6 0x92612487a48a43)) (q (w 0x20fc42086210919 0x2be43f2448d90b6 0x1232291c79b1122 0x123642d88410cb6) (w 0x2ac0f78a8f076d 0x150e05589348a67 0x2572126c0ab0499 0x2ac43c45978156))) (q (q (w 0x167e0558a208b3b 0x2a7a1a4c0ab0691 0x2ac4e545a18156 0x17e605589c48b47) (w 0x1d2a09fc0ab027d 0x2ac4fe46018156 0x1c160558afc8dbb 0x2b821cec0ab0739)) (q (w 0x2ac53c474b8156 0x1eb605588a28f0b 0x2aca004c0ab0011 0x2ac53d47d38156) (w 0xaee05582ba8fef 0x3a006c0ab0019 0x2ac5d9400f8156 0x214e0558bb4906b)))))) (q (q (q (q (q (w 0x2fa2437c0ab15ed 0x2ac2fd48798156 0x22260558aa88bf7 0x201a15ec0ab0579) (w 0x2ac44c48078156 0x228e0558ae89133 0xeaa452c0ab1559 0x2ac1fd43ab8156)) (q (w 0x23160558afe87f7 0x268246bc0ab181d 0x2ac24148e78156 0x1f7605587dc8907) (w 0x345a47ac0ab1a29 0x2ac40749018156 0x2ae0558a14901f 0x2172486c1190e39))) (q (q (w 0x92447745238a46 0x2441342499096 0x245609883049223 0x1efc3db8af90fb5) (w 0x24d61b386c29233 0x1d4a480ca3b1201 0x1c724aec009001e 0x343aa496f801e)) (q (w 0x106a4c5c009001e 0xd342a140818102 0x3c00689109323 0xef415a85429223) (w 0x182432849a1876e 0x2716090839512f6 0x272e2cb88e70765 0xb842ce82cf11cd)))) (q (q (q (w 0x239a2cec35105ce 0x7744e089a1068e 0x26ea4e6c65b0fc2 0x3c37e49d39132) (w 0x239c1dd49fd8012 0xd541a385431413 0x274a4d0c65b1342 0x239a4e9c3510cb6)) (q (w 0x28561de83b706f2 0xd1c30088e71601 0xe5c6344a15942a 0x28ee1cb824c9443) (w 0x6aa526c2cf1159 0xc9608f80a7064a 0xcb417f81971a01 0x2ae055824d05a6))) (q (q (w 0x25ba0cbc08b0061 0x1eea4b7c009001a 0xe5c5874a79867e 0x2a3e14981aa94f7) (w 0x240254fc39718d5 0xe5c65249018c42 0x1c1654f87049553 0x1da254fc657106d)) (q (w 0x1daa556c1d503b6 0x2ab655687b703ca 0x1e62558c07d02c5 0x2752559c31b0622) (w 0xf7c5fa4ad9865e 0xf7c1a489be95c3 0x16044544ae78726 0x270e09289c29153))))) (q (q (q (q (w 0xa4c2f4842916f9 0x2bde1048a2a95d3 0x2bf61c8838b0499 0x2aa57fc29d0f35) (w 0xe0c1da82a9056a 0x14e42a08b428157 0x3c00680109603 0x74c5124b598012)) (q (w 0x212c66588e096fb 0x38c07a879e91c3 0xb344da4bab8f1e 0x1dfc51a8776936b) (w 0x1dfe035807d00ee 0x8f225dc4bb10e9 0x344fe4bb38082 0x2576006895c93fb))) (q (q (w 0x328a1bcc3790499 0x9d410e4bb5859a 0x272e0b589ca84eb 0xecc22182c10129) (w 0x2564e58597031e 0xc14098812b0e21 0x272436e821f0722 0x89448a49cb9296)) (q (w 0x2f0e02a823c922b 0x2fa6035811f02b1 0xef45fac2b50b2d 0x239c09f4c039a1e) (w 0xde61bf8378827f 0x303e110806b0479 0x2022634c58b1099 0x1e7a635c12b0262)))) (q (q (q (w 0x2bf448a89d10256 0x252c4e48a3f0dba 0x32263c882cd0f66 0x3532652c5cd0c81) (w 0x80457e4ca795fa 0x219a65ec6dd1456 0x274436e48e191c2 0x2bf433b824c9993)) (q (w 0x4840ef815c8cef 0x4c4095875899a3 0x28e651c85f699cb 0xe72673c1b50ff5) (w 0xcf61668a3f067a 0x4ea680ccef146d 0x87c50f413b9766 0xb346804bb38c22))) (q (q (w 0x246048818e9a03 0x343e08c811f0eb1 0xd3c49889bf0129 0x93450f8ab4812b) (w 0x1db60e9876c937f 0x180a4bbc97718b1 0x18dc15685df8bbe 0x14e44224ab58dba)) (q (w 0x2d2e0338b4a98b3 0x2a4e10a8a931209 0x1b721aec35d1549 0x292253dc2e714f6) (w 0x4643a94a4987ca 0x1dc035871c954b 0x3ac1a482e69a2b 0xd4453d88ac9a2f))))))) (q (q (q (q (q (q (w 0x281a1a5c2e70696 0x171437848ad86d6 0xb3c100824c8de3 0xd2453dc2e105ce) (w 0x2d2e15b8b4a9a37 0x145423783eb14b1 0x172410b85709a3b 0x13bc27f800e8b93)) (q (w 0x1ef41ab88409a3f 0x349614d83a69a43 0x19524b5c96b1605 0x268c34e4d298bce) (w 0x31662a08c589347 0x2432699c057029d 0x2bf447a490d823e 0x2a9608f8aa491eb))) (q (q (w 0x30e2648c5191921 0x2a5c1e34c3983a6 0x34de10a82f6952f 0x34e609581310e39) (w 0x34f60e7847f0aad 0x255643989550ff5 0x329c10282b70479 0x11fc2fb4ca780fa)) (q (w 0x74c15183a69a7f 0x19c616086709a83 0x24d261bc2a3186d 0x165c504493586c6) (w 0x7746018355068e 0x300e1b78c469413 0x2ae50a86210155 0x104a6a2c11f0e6d)))) (q (q (q (w 0x15044ae4d4788f6 0x2fd41db495d8a72 0x150a0f1c1e3077a 0x118c5874445888a) (w 0xaea5fac6210c9e 0x7843e983bb068e 0x179412647d38702 0x352e2da85429a93)) (q (w 0x18e41da85b50b2d 0x200c6a5898c9a9f 0x30be2f18c2e9007 0x17a26a5c0d116cd) (w 0x1bc44754d51850e 0x355e1bc82fe9aa7 0x3566166822712ce 0x18041aa8543185d))) (q (q (w 0x259e4b38378985f 0x3c004800d0e05 0x35865d882bc9ab7 0x9326b1c58d1045) (w 0xacc53f4d65871e 0x359e62c8b5c94ff 0x28ea6b4c1c30f95 0x253c4ca4a3b871e)) (q (w 0x293e2f48a4e932b 0x293a29cc5391315 0x18f42fb4a4f97ea 0x8de2e382369ad7) (w 0xe540908a8f14ad 0x35b616688b8951f 0x2a9267ec4d319f9 0x134c69a4aa58242))))) (q (q (q (q (w 0x35be29f88349a6b 0x2f624dfc349137d 0x19842994bd9861e 0x272e5b389ca8a67) (w 0xc92526c2cd1499 0x90448043258016 0x8de2cd82369203 0x1d6a545c2171515)) (q (w 0x196c055475b861e 0x2d2e0eb8b4a8157 0x252192c4290649 0xe3c429409583b2) (w 0x23d609888f49ae3 0x35ce0e6805f02a5 0x97631c825d0779 0x19da6bac609060d))) (q (q (w 0x174a33bcafd159a 0x11044c64acd9a06 0x5c60b8832c9a07 0x1a726bbc1c30299) (w 0x7443c746878d0e 0xe5c6944d798396 0xa143294d298a82 0x35f601b81509af7)) (q (w 0x35fe14f829b0d89 0xc0253dc6dd14f5 0xdac4104d818c1a 0x361618d87969b07) (w 0x1cda6c0c1211b01 0x2da40a64d878262 0x361618b8d8496d3 0x13c46c4c50313f9)))) (q (q (q (w 0x28e651c85549b17 0x5326c6c38317e9 0x13e44754d8f925a 0x2dce5b981529b23) (w 0x25226c9c5671071 0x28c0d549498a32 0x16dc1ec85689b2b 0x36662c088f89b2f)) (q (w 0x36626cdc5031089 0x9326cccd930c3a 0x141c3e54d9d850a 0x36666cc88569b3f) (w 0x2d66278850316b1 0x33b43ed4da18a0e 0x2102676c5070f96 0x18544264da38c2e))) (q (q (w 0x369614f8244909b 0x1b0a6d3c5031221 0xea26d4c3310676 0x2b1a6d2c3a31b4a) (w 0x364e6cc8d930b02 0x1e5a6ccc0670741 0x162c42a4dab8c2e 0x39607288269b5b)) (q (w 0xea26d7c10f0e0d 0x94619a82db04a2 0x36ba19ac507148d 0x141c3eb4db18a2e) (w 0x36d60e28c209b67 0xf12650cca10f69 0xf741ec800d001e 0xc6418a888c9b6f)))))) (q (q (q (q (q (w 0x36ee28387be9b73 0xf426dec1d113a9 0x11e461646eb8dd6 0x161440f4c2d8c3e) (w 0x370628387bc9b7f 0x1f1a6e1c10f19c1 0x141c3e04dc58a0e 0x141c27c87ca9b8f)) (q (w 0x14644ed89329b93 0x208401b8cb693b7 0x141c3ed4dcb877e 0x187c5fc8b029b9b) (w 0x369e2788da697f3 0x14a551caa3096d 0x119e200857b08ce 0x2b1a551caa30c89))) (q (q (w 0x44c4a94dcf87ba 0x1d626e8c37512a7 0xa243004dd38c2e 0x2742144c3bb077a) (w 0x28542158a4f0336 0x6c0fc419b8712 0x7e661788028037 0x200e1c48c7d1b15)) (q (w 0x153e31b8b2f0a9d 0x13c431b88ab0a89 0x183c17f45458ca6 0x9342ee85449157) (w 0xd541a38543057a 0x285630a8868868f 0xd1c3108abb158d 0x632527c4b50a92)))) (q (q (q (w 0x188455d8a4f13a6 0xd1e25a8549068e 0x12d42a282ad1045 0x2f3443e45458bba) (w 0x153c38985891276 0x18544418545050a 0x1f040da85190a92 0x17743f281130a0e)) (q (w 0xa1644588410dba 0x15f42a2c6151105 0xa164458285110a 0xa143108abb0a89) (w 0x274c40142859116 0x140c63e84f11222 0x2fd45e7454f8712 0xe242a784f10a06))) (q (q (w 0x293e10082de8a9f 0x293a597cbeb0ad1 0x26ec6a785970c12 0x31f25f5c3510586) (w 0x214c5a1838f871e 0x353e49e887a985f 0x37563c4805f1191 0x375e0ee80f31579)) (q (w 0x203e1aa8543101d 0x115c2da82590c05 0x90412183989bb3 0x37762788cd69bb7) (w 0x176c1d78dd913ed 0x377e2a08a209bb3 0x333a6f0c38918f9 0x14c26f1c4f10a06))))) (q (q (q (q (w 0xc6c4204531870e 0x24543884de58632 0x1cd635a87349bcf 0x23da298c5e70a61) (w 0x31c07e4de98c2a 0xb0c4078b6c81fb 0x2db61588600901f 0x35922a7c54f068d)) (q (w 0x35c26b2cc7d1bbe 0x14e26f5c6531442 0xe3c4c545398a82 0x14e451084f110a6) (w 0xe3e2818621109e 0x18841d7895d1bd5 0xe340b843af9732 0x1b746ad886305a6))) (q (q (w 0x17742ed8a9d10a6 0x5c631083af0b86 0xebe12082b3003d 0x14e63e781c50f51) (w 0x208c41e8803068d 0x153e2f7854e868f 0x13c45808a21185d 0x140c31085ef050a)) (q (w 0x35c2142c2d90a9e 0x153e3108c7d1bbe 0x20f440f87df1b16 0x113c56683f09007) (w 0xbcc502856d04f2 0x33841b581150c8a 0x141c3e642f38a2e 0x353c3898c9087e3)))) (q (q (q (w 0x24ec4a782f2889f 0x145c5fd42f3927a 0x25761a885668adb 0x159a502ccad0aa1) (w 0x6d43ca87df1bae 0xd1c28b8a05038a 0xd1e41185070f76 0x99605c8265003d)) (q (w 0x20f21a3c02f068d 0x353c3894a21931a 0x362c6ec8c911042 0xbc30b883d1006) (w 0x2d642a787b69007 0x6fc0e587db0f7a 0x200c5104acd8a0e 0x145c50248038b62))) (q (q (w 0x122c15982649443 0x1edc5ca86dd0152 0x72c0e987bd16b2 0x18ac51081af037e) (w 0x2812054c5030a0e 0x932510c517005e 0x122c051820f075e 0x2d643db8b95165e)) (q (w 0x6fc0e581d30f7a 0x18143048a21035e 0x200c0548abb1762 0xbc28385030c2e) (w 0x6342d8862b068e 0xace159824c8153 0x1f7a054c0a91059 0x250a1a3c551036a)))))))))) (q (q (q (q (q (q (w 0x28943b343af838a 0x7243b348038f5e 0x72c61049438f1e 0x9f613e85f4944b) (w 0x34822fac95d1045 0xf2c212495d82ea 0x340048db7001e 0x362a580c50309e2)) (q (w 0x208c41e844517ea 0x32b603f841a985f 0x305a617cc2f0319 0x208260bc5a709ba) (w 0x145c6e889491a96 0x1d3c341876e9293 0x25243ef861f0bf2 0x185c40f8c170f2a))) (q (q (w 0x20dc616882907aa 0x30bc0c680a90a2e 0x106a2fac02f0bea 0x269455e45f99426) (w 0x1a0e0d78617103e 0x1a0c4a4cdb50f29 0x20da2fac8230bea 0xd845fa46838152)) (q (w 0x26960178d8b1432 0xe5c32985e71b15 0x269428685190fbe 0x17d430b881f0dba) (w 0x1d3a2f3c83d065e 0xa7c62149a59a5a 0xea45b88555164a 0x1d3c373894f0e36)))) (q (q (q (w 0x9b430f87510e8e 0x179c28b85670dba 0x17d401788251066 0x17d45128683065e) (w 0xb241438d7a8acf 0x3540698dca8593 0x1e5408783af02a2 0x2084164801f03b6)) (q (w 0x155c5ae846b08f2 0x1f7c0e585410146 0x362c3b78c910f76 0x27a42dc85b70a0e) (w 0x1b641cf883d131a 0x1d3c38d87510d4a 0x634054802f0c3e 0x7e34185670bea))) (q (q (w 0x17d400f8a251441 0xa7c49a401f905a 0x20f2054c3a90746 0xb260e586570ada) (w 0x3540a9801502f5 0x60404486ad0d4a 0x1940ac4015863e 0x171c1f5856e80cb)) (q (w 0x5ee5b789168113 0x1d1c691857f1061 0x20a441e818d0c3e 0x12d432d8a5d185a) (w 0x7c4118663106e 0x1c6c4fd41818a92 0x20dc41e861f0e9e 0x7c411865b0cc6))))) (q (q (q (q (w 0x198c41b43af8a92 0x12144fe43eb9046 0x1dbc03f85f9091e 0x308426e83d50392) (w 0x20a432d883d09e2 0xebc2a4801f1046 0x63430f87471276 0x182c2b443af8302)) (q (w 0x6041d78948891f 0xebe28b8dcc8303 0x159e3a7871b1921 0x154423c8a9f14b9) (w 0x152400f84b50aae 0x15b630f874f0e36 0x9f22e3c50f0aa1 0x15b4414427d8d36))) (q (q (w 0x152454f801e8adb 0xe7c2c4866a8bcf 0xa6c10b82808beb 0xcc46d48935046e) (w 0x357405480990676 0x15fc54788311042 0x1b2436381db0d26 0x1b9c41987df0ede)) (q (w 0x36a204cc1430f3a 0x26213ec33b04fa 0x195c2f3868d13d2 0x145428c85f50c42) (w 0x171c2b68bfb0a1a 0x6040c68549003e 0x1c6c3a3893b0ea2 0x12ca04cc61f0e9e)))) (q (q (q (w 0x2d40138029091e 0xc94051807f0022 0x2d645ca87b7090a 0x27a455685070c66) (w 0x14646e6865719b6 0x205c5fd850d0a2e 0x2642b683d509ba 0x6342a4801f0c56)) (q (w 0x187c3a7871b0302 0x187c1648836804f 0x7e0c08549003e 0x36f2014c9a50c3d) (w 0xa7c6d489b3002a 0x1b243a886ad0536 0x1c6c34686c10d22 0x357a00ac61f0e9e))) (q (q (w 0x1b2400a8b8704fa 0x18ac41288330f2a 0x27a434687510dce 0x1d3439f874f0e36) (w 0x7c50285150c3e 0x6040c685610b8e 0x9c30f874f0e36 0xbc0c08a251842)) (q (w 0x9e30b8854803f 0x2b1a03fc0f11a89 0x26600f8549037a 0x2a920c0c58511e1) (w 0x2fdc3f1816101e2 0x218c4c981b50106 0x204213ec1af0f7e 0x72c6e6428183b6)))))) (q (q (w 0x141c3db42c99122 0x2b341428840864b 0x185c50280990592 0xa1432b82c8850b) (w 0x174a142ca050132 0x24ac686821d0e6a 0x350c322811504f2 0x24ec2a2836b17ae)) (w 0x26430f8747129e 0x164c2850bde 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,90553272473309287126299990862907779136458894679941136),(13,1315106069726666765),(15,1139503072822435927),(19,131953475919984),(20,544988886594945056),(22,972885831676248197),(23,1376313),(27,93694961005834403882016775),(31,12027664488512367419431),(36,113260906135695),(37,1035941177416278159),(50,5903647236803349586055),(54,76169742915970285777748092),(58,7969930299079226695813),(63,76772656299278158347255934),(64,65289669010057028514947217),(68,1612350795918532687),(72,56825896815999337094086789),(74,7121258456903845126292),(76,76472970675201755698700375),(84,8194885795656482901274490455908384),(85,631425892489710327135999434904),(86,1144052860663316666),(87,196819494101039),(97,86441664369572614550757395),(100,1148557008301383839),(103,968373436022988947),(110,972861642218995845),(114,6641535013599545688116),(116,207264854622246),(126,6641530511650326749316),(130,1540278906014343187),(139,212945636025492529259076435972),(157,4340871461158526861009240978546834),(158,963870386419859607),(159,77379554359466430687420575),(164,32040297616812779986280454),(183,75564874335441879278280851),(184,3992181882054982995344158919694682564980301878),(186,1139514621720789020),(189,210023767433310),(192,1085492865864089700),(194,13577884562641187070032),(198,15302197369),(203,59243416400319521383055493),(205,5192928284428276736185400217116831),(206,11806776430441095692320),(222,1008912431551160473),(241,9445746381770938720415),(252,9445881522748665946305),(253,2576128490155799620174094440783916),(254,77077544414117043620905126),(255,869295344739147911),(262,99517413433477),(269,1324087980348203014),(270,1324114368627269638),(277,1040435979809603759),(279,1035925232349929606),(280,767556375848779145243385061398),(282,1035941177416278183),(283,279808000370424893023302664236),(287,307041168527758110209454997532),(290,14905541226988472623148),(292,67704494910301063121977368),(293,77076400513297743734030366),(294,12483674284),(296,792374714829082662683344633876),(299,52896666541324006669254792),(302,5192923331761425220952177470046368),(303,76169411045732989051043988),(305,972865490711117959),(306,515044718533180521813973803150),(308,138552827387990),(314,1324114369768120326),(315,1396146674501804047),(317,125359358943328),(318,450661257171830393217426571297),(320,62870599741582273896652936),(322,344405802942130982985836379760236255707191),(324,9445872482559699771552),(329,131957436235919),(332,1139511323186667673),(334,7121127828872801714200),(345,1085469776657350801),(349,106115355779217),(350,132504104681649),(356,344405802942130981473793648011763616514103),(357,9335183005420965167254),(377,8376949636931620381092710065831991),(402,139098824359964),(404,124258908332187),(405,2555846082063747991168796903096350),(410,1139516265350832153),(412,1134992872366907445),(414,1144014922813980820),(417,1148557007630377119),(419,12987264519496851505181),(420,103915996954781),(421,633902378470167533840254664852),(430,1139510222534189209),(444,106115691372716),(455,633902378470253128619976867892),(461,9335083949869669654692),(462,9371810781190369230996),(464,59847953106111429574983815),(469,1148557006153900192),(471,9372085453482866958364),(472,29319661219447290957447199),(479,1491011),(480,67405584369311056089612424),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(488,1459221259950268420),(495,140200551833772),(501,1157564203730337856),(503,12027664488512367419398),(504,139103522553884),(505,12027736550504854511622),(508,127008492937417),(509,8043748802220925706372),(514,963883583378350214),(515,1035941177416278150),(523,38387564200849228427616281),(524,100617461989529),(526,15053020595190753755202),(528,112709740839044),(530,9335083949869669785764),(531,113809252466820),(533,1148557008100139191),(534,120406322233476),(535,1540278906014588947),(536,572010484359241759),(538,13208440776058034905161),(546,1148557008569901247),(548,13209454080476232409120),(549,14462814868921438027822),(550,7674638256168252850309),(551,3579060199205120696351),(553,869298644079050780),(563,69823804943402543954854023),(571,1585320400316006417),(576,886432171481282684980134993958),(577,1013429776953188487),(579,77380144799408473029337248),(582,76472749255711228795732020),(588,67705896988974545163960372),(589,1080987069898621072),(590,1026939475719528595),(594,1148538315999994054),(595,1040449724912705683),(605,76167972019532010070442038),(607,232759024105024499357919133716),(609,122608969900183),(623,8301940149613870915732),(640,968378385771577497),(656,623966514704295407736429379608),(657,58035117630345624288477208),(658,15302656096),(659,53199193175658590463164552),(664,9445881507353221144751),(665,77077322904563873509220500),(668,8486204919017993150497),(673,140200686117036),(674,125357211459648),(679,77380661434357069821419679),(681,1080973868241920017),(687,15436906723),(689,16912416869),(690,314466089897991987591131881504),(691,1697910391671627807),(715,106115691282591),(718,9408978994412616229012),(719,1153027619291390109),(720,9445818439364976574623),(721,105015844151461),(723,103366241173657),(727,13429788191944442740780),(734,1657386790648406055),(735,1135039063399170220),(736,1135037413527748780),(739,1585320401255981088),(740,1612350795918270511),(743,1720444883556900943),(746,13503584177088541343790),(747,13503584176538181550126),(751,77380144848943670346776751),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428351662),(765,1148557009375207605),(767,138553499181212),(768,139101174472878),(788,118210654806169),(790,1657386792661942317),(803,100616454529047),(823,1751936540138848260),(824,58337607596429223751049361),(825,1769950938648330244),(826,1787965337157812228),(827,549700692145356836058130727057),(828,1751958533056086060),(829,1823994134176776196),(830,1842008532686258180),(831,99516138307731),(832,38387195238940657437827097),(834,3547445),(835,1265542285307985942),(838,1585329197751574560),(839,153825244086824920865449173164300229984260),(842,3547409),(843,3252501),(844,1026918033095172228),(848,3449113),(849,3514649),(850,3547417),(852,3416349),(854,3547421),(855,3547423),(856,3252517),(858,3252519),(860,3350823),(861,1769972931565568044),(862,128452426897000134244352014),(863,1783483730447679532),(864,14352044320389790793794),(865,1819512527466643500),(866,1842030525603495980),(867,14499618272979467206722),(868,14942340130748496445506),(871,3416373),(872,3449141),(873,7121298999746523037841),(874,62870636653085369849487502),(875,3449143),(876,3547447),(877,170982581846078),(878,139100905971886),(883,3547457),(884,3252549),(885,1747451636101980164),(886,3252551),(887,3318087),(888,4685981958111478079561),(891,3449161),(892,3514697),(893,80273342496875),(894,92368775725188),(895,14610298737421724516418),(896,1026900988382969956),(897,900800198816596040),(898,77380661294707545067479190),(899,227055460081686),(900,38387564200849227957657625),(903,38387564200849228427763744),(904,864771401797632064),(909,3514721),(910,1134987379439861884),(912,38387564200849228897583136),(913,3383655),(914,3449191),(915,3481959),(919,572010485298741280),(923,1143994578694602878),(925,1724940787072729168),(926,12101528030949210136644),(927,3481969),(928,1080944183911415920),(930,963850593599782998),(932,3449209),(933,1148518522441531542),(937,819735405523927094),(938,1035908187637710950),(939,3416445),(940,80273342496888),(941,38387453493357689371549721),(942,8191327264456335212694),(950,1585320400047841297),(955,657604719426961424),(959,6678482547141717557264),(962,9445602264933125587089),(969,905329640121639065),(974,548888),(975,684627416702812184),(982,1148518522240204950),(988,972888032578699411),(993,96717644530288698296041501),(994,8412530547011919970441),(1001,9445872482560169468049),(1006,7121289985950399848601),(1012,711649014467035166),(1019,9445881489759759761553),(1023,1144031963700273247),(1024,1031430430090764457),(1025,871582328814543361366133309464),(1026,84626873538978432130621448),(1027,1148550409084117152),(1028,1008886589873487968),(1029,1585320400987086873),(1030,4685909891719199383577),(1031,77380661434357068881911977),(1032,62870599741582824055120008),(1033,96718751334932021088878623),(1034,1585389678407458848),(1036,9408969986663605567636),(1037,1396151622303997977),(1038,11806208974138932191257),(1043,810728206269186100),(1050,9408979020803646857375),(1058,119860593524856),(1062,125356406153268),(1065,77380587633869974691815598),(1071,534855084371945943980223701127),(1072,824242854582845560),(1079,1148550411030372524),(1084,99517749117085),(1085,11437373174605389684767),(1092,1153027619626934417),(1097,9445881521098123239623),(1098,1724912745901907990),(1099,569519521424225367597751271558),(1100,9408979020801700782261),(1102,99516809379987),(1103,972895730300788883),(1104,972887482822893715),(1105,1148550411634352305),(1106,1139543209829392544),(1107,92369245610118),(1108,69218382681307851570864180),(1109,116011228913830),(1110,1589840493758914615),(1112,7969961829224622055559),(1114,8855473082259450224692),(1116,99517749076101),(1122,9445881505702342967468),(1131,7121298999747663880337),(1136,67706081564503874487107636),(1139,106115355779241),(1146,824253301151490183),(1152,9408979010355669123247),(1158,9297875169613139968124),(1160,981897982156111924),(1162,855784545857036423),(1164,54709649410832983379918876),(1171,96716463916146683877253149),(1172,188026622558295),(1173,1540287703718486089),(1174,2892057),(1175,104465887043734),(1176,846776247090651269),(1177,12986944724889504325663),(1179,12618009843414641926169),(1180,9408812373322977894598),(1181,3383639),(1182,3383607),(1183,18740416487078581047050260),(1184,999917878961578119),(1185,5756068777312087449624),(1186,1720444884228038718),(1187,11437260579116945711126),(1189,824258248953725061),(1190,140202162249881),(1191,3383679),(1192,689133764974657566),(1193,4685896380920115945503),(1194,819742002123833431),(1195,972892981723308165),(1196,981885336094474395),(1197,9297884160865784561694),(1198,1139514613868953628),(1199,7969862721992052097160),(1200,119307280253000),(1201,119305065267224),(1202,725145517147291678),(1203,9334921801040758481065),(1204,9998612718994336612418),(1205,11474383773936447397913),(1206,572017632325910560),(1207,1135026966690889852),(1208,1855536379099480096),(1209,240188780329896536974230421536),(1210,1157494381789249600),(1211,3800421130838347137049),(1212,1148518521434792086),(1213,1148518522240098454),(1214,977386682523910208),(1215,1589822351347335190),(1216,226505905537056),(1217,227055460081734),(1218,436900846740488224),(1219,176478126473248),(1220,1720444884026400823),(1221,1035947774888738918),(1222,1153061709319864508),(1223,8191327264457543114887),(1224,1148524020670898357),(1226,1860056471401144375),(1227,11437526296993122934822),(1228,3137857),(1229,19647258430258387018293270),(1230,9261116804849248575636),(1231,84122639171612),(1232,1148557006153785504),(1233,1265568125979009046),(1234,207264452050976),(1235,900804048113434676),(1236,819739254820618292),(1237,84122639728692),(1238,1153060608666992819),(1239,1143998427991883828),(1240,1080948033208582196),(1242,824258248953741447),(1243,103366241001619),(1244,12617949331),(1245,9445818439365111021737),(1246,968384434159108228),(1247,9408654724793481027741),(1248,9445881489758954447001),(1249,855784545856987271),(1250,9445881505702342811801),(1251,14942159953224739758086),(1252,103366375415956),(1253,76471310414200724954185792),(1254,631425891714888518797667762206),(1255,1148557009174143198),(1256,855784546259771542),(1257,9408979020801700700329),(1258,4464404833902378024992),(1259,9335137974922719338656),(1260,314470925933212750347128668192),(1261,3579060207452061687830),(1262,34155733495849772466307094),(1263,4685909891720205828118),(1264,9445872482559699689625),(1265,124259512500402),(1266,65289410566464070132859025),(1267,12986944728737794727953),(1268,1585329197751476241),(1269,886396200551028791111787266052),(1270,711652310518341665),(1271,15200626076827186176032),(1272,4685981958111276752969),(1273,2892105),(1274,3579028678406714949640),(1275,1153061709319880926),(1276,1477295581642145800),(1278,119860593524904),(1279,1157564204603179156),(1280,138553766936697),(1281,100617461989524),(1282,544988887534469152),(1283,194072325898302),(1284,9445872482559229943961),(1285,1148524020133961878),(1286,1126024165750956215),(1287,235851754487888),(1288,4685981958111478136912),(1290,125356540370998),(1291,13023694084103609974816),(1292,29319919406308679548862496),(1293,1585320401457127449),(1294,1585329197751541792),(1295,140204578291884),(1297,10330856755609555116040),(1299,999919528296767638),(1300,10330856755609555116052),(1301,103366375415972),(1302,12618036865012607426579),(1303,1031427681043259565),(1304,3579028678406580731912),(1305,1080956276055875657),(1306,1031423831812808851),(1307,106115557138606),(1308,34156213124710336557350944),(1309,140200551743647),(1310,11437256077716543168550),(1311,99517749108884),(1312,900799097895395409),(1313,756683907134595081),(1314,154487893917728),(1315,864776896871931929),(1316,255041944922841821393214185492),(1317,1585320401456832537),(1318,633902378470167539337812926622),(1319,846776247694762153),(1320,84627500849877976820645893),(1321,106389641590200916993515552),(1322,226505905651744),(1323,9408965508355497320607),(1324,29319919505397767626555414),(1325,67102504256071074493677710),(1326,1144031964371361887),(1327,137454121574547),(1328,100615985537171),(1329,824246153520529555),(1330,106394327373944012098928672),(1331,1585329197751713865),(1332,29319402897474615412916256),(1333,279803768798001336046537932822),(1334,96718234826099057001496593),(1335,72845455238512379174199438),(1336,122060287959190),(1337,118761685811348),(1338,1126024166086426771),(1339,1720444882482896927),(1340,756690507694350397),(1341,1139510223205376148),(1342,12101573059248230899720),(1343,72845455265533977341075592),(1344,1720444884228038750),(1345,3137895),(1346,963857191877664901),(1347,20856405592772658254225414),(1348,8302007728900404797638),(1349,1612345295138857007),(1350,968374535333118072),(1352,869298644079460476),(1353,569502895410257326027397734422),(1354,1026924081684324520),(1355,896316943107244164),(1356,62569327548887949571621000),(1357,7969808679346279358597),(1358,1612349146651091017),(1360,69520245214845787398537369),(1361,7748727289405614060789395989651518),(1362,716156463525953590),(1363,14647012062339038109700),(1364,9408965504507206557855),(1365,16913301625),(1366,725163654659670032),(1367,84629271876933285769805832),(1368,7969754636150751002769),(1369,819738703185846329),(1370,633901773564472832106287243433),(1371,1148524020133937318),(1372,123709958054038),(1373,9445872513900143747260),(1375,972892981387763865),(1376,124807187701924),(1377,12101573059248096681992),(1378,124806717800596),(1379,15302295673),(1380,1040432131183132807),(1381,13208364209365737611302),(1383,9298023808193663434908),(1384,1031423832416747653),(1385,118761685827734),(1386,77380661434330680401559725),(1387,100617462079638),(1388,6973414231155411451936),(1389,963870386419851397),(1390,13577375657532561612848),(1391,1148555358832672879),(1392,9408663734191960457385),(1393,1612345297286537254),(1394,572004985794191382),(1395,77076068480927015890034836),(1396,326710787595978910934708934924408722735250),(1397,1026940575633997924),(1398,6494006103054195196039),(1399,1008928926440472734),(1400,972892978166177925),(1401,869295344537821334),(1402,20856405592772658119983110),(1403,1031427681043259561),(1404,1148518522441425049),(1405,9445818439364506919072),(1406,105015642783903),(1407,5608377720134768689176),(1408,1139536613632090276),(1409,12987016787980630630425),(1410,125908511432852),(1411,7047444454062500708488),(1412,103366241173637),(1413,12101573072442572177416),(1414,131957302001829),(1415,1153061709319749822),(1416,119305065381912),(1417,1720444883154198590),(1418,123314603042287727034376258),(1419,13577312605488041033805),(1420,1585320401255530527),(1421,968373436358566035),(1422,11437260579666835742739),(1423,869295345343127702),(1424,968380035039117471),(1425,968380035039142047),(1426,1585336894333083680),(1427,139653278580857),(1428,869299739899117598),(1429,131957302001836),(1430,9408843898520101027960),(1431,71335072983965762309210276),(1432,69825498456095),(1433,7969898763983680381063),(1434,65289669037080275546341511),(1435,9408812373322977894601),(1436,16980230264),(1437,9445881522746316783736),(1438,1148557007630442616),(1439,109413554888838),(1440,1612358493171146822),(1441,981897982156210240),(1442,62870636594536924620849285),(1443,1144034165945630846),(1444,1148557008100139198),(1445,6383334645262242160775),(1446,202317723689040),(1447,227057674731582),(1448,7969961827575153287318),(1449,968361341193584760),(1450,210015244132399),(1451,1148557009039663292),(1453,1148557009375576286),(1454,9445881522747390484639),(1455,1139542110049312935),(1456,9298127387684947132540),(1457,11437233557518913232918),(1458,8228216236355917185054),(1459,1139516820879220884),(1460,13909097250749998612500),(1461,1139516820879220900),(1462,1139543209829441713),(1465,4464364285010708168712),(1466,96718751605150747711701024),(1467,30830043577577798159613956),(1468,108312969494662),(1469,12101501001654058819601),(1470,12987016787982039916561),(1471,631425591586592153365460287678),(1472,127008023060630),(1473,9297974246605583335548),(1474,3088713),(1475,4464404832802597896224),(1476,8191322758106854899847),(1477,1720444883154100286),(1478,7969808679346279424133),(1479,76170591758970140002320532),(1480,9445881522748665594029),(1481,1013416029299310728),(1483,72845455265533976401526924),(1484,1148557009375109293),(1485,981902380337037398),(1486,9445602263833748308143),(1487,9445602263833748308127),(1488,7969961829224622252167),(1489,122060220711062),(1490,1860020734723022870),(1491,8781690634858913194150),(1492,77380144655278989489987729),(1493,6678405983748827086872),(1494,8412688190593211465860),(1495,648584323548848157),(1496,9445872508951535780027),(1497,631417732092808934304823713959),(1498,1040432131384615062),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,8228216240753963761694),(1502,9408965499558397796542),(1503,8855446076609772716231),(1504,138000857333908),(1505,792726454291169289),(1506,999917328870326343),(1507,999917328869679127),(1508,99515802632220),(1509,869294244891959444),(1510,12618036868861838041110),(1511,1080983771162443888),(1512,19647332235249631732432918),(1513,1585320400316342304),(1514,118210990350469),(1515,15237582597774652137494),(1516,38386973832963681350451225),(1517,972892981387763859),(1518,77380661420845722727334094),(1519,77380661434356521609445582),(1520,65289669010057028514799751),(1521,8523395679932774531204),(1522,4685981958111478136864),(1523,72845455265533977341075596),(1524,6235720160275651002503),(1525,77380587593311189430771871),(1526,84627500849877976820662279),(1527,1144037465621381278),(1528,11437445232199427612719),(1529,12986944721041146249247),(1530,1153061709319626942),(1531,905316444572688532),(1532,36574175444392491285413913),(1533,207264452165664),(1534,1720444884026400827),(1535,12986944728737324933137),(1536,18610672720312785016853349397329739785),(1537,115457101755155197461012511),(1538,16912810105),(1539,15100870777),(1540,1843368),(1541,9335065917328211574932),(1542,1376381),(1543,6494042136800291659911),(1544,100617462005910),(1545,1720444884026351671),(1546,1589832798251614288),(1548,7121303500597303713887),(1549,13208949713054108278854),(1550,1477255999223545924),(1551,38387453493361538668937248),(1552,16979918876),(1553,564565342160809266113212563488),(1554,3800466180030908145696),(1555,314470019017617724775464173599),(1556,4685981958111276548134),(1557,8191327264458147291289),(1558,36574175444404036694376480),(1560,15301845112),(1561,1860043277261791305),(1562,4503234732205480656826965045690510),(1563,13577312604388260847633),(1564,508966138030858257),(1565,227054990180374),(1566,16912416821),(1567,279805582297411222430007156758),(1568,1035950523265114246),(1570,972864940955279495),(1571,14093884491596093440062),(1572,4169459609949052469280),(1573,16913301624),(1574,197370860912702),(1575,1031424932129906845),(1576,1031423832416821381),(1577,972895730301067399),(1578,436899197472735254),(1579,15301804085),(1580,1148540514217484408),(1581,125354124558468),(1582,1585320400517308441),(1583,887312492832915590),(1584,84626873647068672082255894),(1585,84628386334138555909193748),(1586,96716463925153332906426393),(1587,36573585004459797074280465),(1588,1085466477585006644),(1589,8264965591174996852832),(1590,4464503917491958243353),(1591,1031427680908943508),(1592,9445881521099398504670),(1593,1148524020133838998),(1594,7969862721992052097172),(1595,7969898756286629200020),(1596,8191322758109539254407),(1597,116011228913814),(1598,9445881516149314142367),(1599,1697904892972556313),(1600,572023679438274616),(1601,28253823032),(1602,972895731106570390),(1603,38386973864488878741905433),(1604,453140764507470868012605882392),(1605,6235715653377287422097),(1606,118761350340756),(1607,9408879927867479834831),(1608,1585320400987365407),(1609,1585320401456848921),(1610,14093884491596093202487),(1611,999917878962176135),(1612,8191327264457945718919),(1613,8191327264457945768071),(1614,8523395679382683246727),(1615,84627500849877976820662289),(1616,945862962411823154380201713688),(1617,1040432131183288470),(1618,1720444884227702831),(1619,69217755442468105110102161),(1620,27649843256),(1621,99517749035161),(1622,65289669010057028514816145),(1623,1031424932129874073),(1624,7969961827575354613895),(1625,138553498476640),(1626,1139516820879220889),(1627,21763099804354644795244548),(1628,77380144857966262831538351),(1629,7969898756287098986646),(1630,76471605571119701638324383),(1631,13577312605486161862673),(1632,1135039063399170237),(1633,999919528296767623),(1634,2695489),(1635,1396198901773959223),(1636,76471568704654251964833942),(1637,1031424932129874068),(1638,13577312605487772540976),(1639,1008926177124515936),(1640,8302007711304795758740),(1641,13209192871696032776198),(1642,711647912471830561),(1643,981897982155882520),(1644,15237402452140289875993),(1645,139104327958556),(1646,12986944728737324982289),(1647,8449626711987856973988),(1648,1540300898059345942),(1649,5866753748655930482824),(1650,824246153117728888),(1651,711634718332035101),(1652,572010484828733462),(1653,860257354326458400),(1654,871586563781514597928259518489),(1655,869295345343258793),(1656,1585336894332600351),(1657,125354527105048),(1658,968374537145360519),(1659,15302066200),(1660,7969916788280345002120),(1661,7969939308477706453125),(1662,122060220588185),(1663,572004985794191385),(1664,869298644213735593),(1665,1153061709319610556),(1666,72846082459332233862955144),(1667,549710667369995835210221011076),(1668,116010624778388),(1669,20871847992),(1671,716156463525953656),(1672,119687567288493311217205314),(1673,13503521126143398363185),(1674,9297920205609078169724),(1675,815247201072816281),(1676,8781690634857772146857),(1677,815247201408360596),(1678,34155954870289456265691158),(1679,123708883837075),(1681,1860056472676524126),(1682,96718234826099056733184032),(1683,972865490711109768),(1684,1148555357825917087),(1685,1697926886091186270),(1687,4686017992406457892920),(1688,1540282755446136851),(1689,84627500849874128328622087),(1690,118207768846472),(1691,1396207697464320022),(1692,9297983259302731743356),(1693,176480139853886),(1694,1585329197751148561),(1695,13577312605487772336145),(1696,96718234970215894479208465),(1699,12101501001654192971784),(1700,1076487318427615404),(1702,855784545655709849),(1703,15237402453789557317663),(1704,1080995317645164721),(1705,67704531911908040614010953),(1706,104465887043750),(1707,869295345343234214),(1708,9335092938926110187689),(1709,981897982156275784),(1710,1540287703248461831),(1711,96717644530288698027540505),(1712,77380587593330981445533873),(1713,125907571834944),(1714,9445881516149313994911),(1715,77380661434336727245512824),(1716,8264843959344669401113),(1717,111225861386499596363489328),(1718,100617462030469),(1719,9408979020803177095327),(1721,84627500890423567606513681),(1722,1130507972356915350),(1723,84627205701971148200394772),(1724,702645111263600673),(1726,6288240249850220504047604797194247),(1727,15089945617330784911409),(1728,1022421581299966105),(1729,819747499681521727),(1730,810731503931105337),(1731,76773541770015293968515198),(1732,139102852333736),(1733,16980230312),(1734,9445881522746383933623),(1735,13023653535211940134932),(1736,16979525728),(1737,1892532),(1738,67103020796430335752716433),(1739,1139536614974398628),(1740,59848063818106017361830023),(1741,139102852333688),(1742,105015844151468),(1743,139103254085660),(1744,16980230172),(1745,105565196853312),(1746,8194885799887981708993058270806048),(1747,139102046814260),(1748,14905446628856040898589),(1749,98966248038424),(1750,1031423282056658996),(1751,1860038328989442073),(1752,15237582615368918556697),(1753,16979525660),(1756,105556941905945),(1757,139100435169308),(1758,36573585004460896854409241),(1759,132506654769204),(1760,139100300935196),(1761,12618144956902162227225),(1762,139101643276316),(1763,139101106339868),(1764,16979329052),(1767,108313976021113),(1768,572008835561480223),(1769,80273342496821),(1770,900799098364567561),(1773,864796144030818462),(1774,1139523969113849880),(1776,9445881516149314166943),(1777,139103254986848),(1778,864790092622274585),(1779,475426405814287247182757134400),(1780,131956697145456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb24179858f10f9 0x187c3a3801f050a 0x1512142c5ef0132 0x18540c042c98132) (w 0x7c30f87471866 0x92e12588468303 0x2ccc69380f10e21 0x25f442e808317ee)) (q (w 0x3b464542f390fa 0x32ea247c7790f8e 0x36ec090848f09ba 0x72c0e98325091f) (w 0x28140d782f3037e 0x26400f82850302 0x21544d88a7a8303 0x36a41b38d24850b))) (q (q (w 0x15b636482f38152 0x31da2e9c615117d 0x185c4cf45e789ba 0x17e60908c8a8beb) (w 0x281404c81bf0a89 0x3cc4948c8a8d07 0x1f943ba86171082 0x1d1c49d81cb0392)) (q (w 0x299c66d46918c3e 0x60434186910d27 0x1d3c38d801f0132 0x1eda0c0ca050c3e) (w 0x17e63df87690bf2 0x1a0e43e892913c9 0x1dd434180f31b45 0x6d40e4897d0fca)))) (q (q (q (w 0x187c3a3893b0396 0x20c494815a8d07 0x17d400f85d309ba 0x187c3a3893b0d06) (w 0x60450281af0132 0x60600f858b0133 0x216c4f88581109d 0x185c42a85f5939a)) (q (w 0x26400f8549037a 0x1a460c08a05036a 0x6043488a671115 0x1d3c38d8a050396) (w 0x162c00f46918c3e 0x25746378dc08d37 0x16043e74735933e 0x1a440c08692902f))) (q (q (w 0x60630f874f0e36 0x42348ccaf1081 0x329c07880e1044a 0x1efc3db87690bf2) (w 0xecc1b08b4e8d27 0xb0440886011253 0x1fac3bc88cd00fa 0x1534235858d1342)) (q (w 0x6bc0da81c90d06 0x1c6c3a3801f140a 0x60404c861f0e9e 0x141c2c687c68d07) (w 0x60404c801f0d06 0x21543318a088133 0x220a0c0c1bd0fc2 0x1a0e5638615037a))))) (q (q (q (q (w 0x26400f85490622 0xfc630a83f09023 0x21a407f8bb511e1 0x2b1c30a84b91256) (w 0x20442a887131276 0x141c2fc4935803e 0x74c18b85f9933e 0x204416481bf0396)) (q (w 0x204604c801f126a 0x277444581bd10a9 0x7c2a481130d36 0x264188830d1022) (w 0x11e42b2885a926b 0x15240de8181139a 0x22122b2c30d003e 0x15543898c330b02))) (q (q (w 0x162c2b2888b08f2 0x26400f8311126a 0x1a6c40845659022 0x1c4c45489828d37) (w 0x9c23c86170aaa 0x102400f8549037a 0x185c34840279022 0x7c34d802710ba)) (q (w 0x332a013c5651022 0x1a4643888551362 0x21aa34dc3171151 0x8240798a030b02) (w 0x24ec49584b70d36 0x1a4423c85550e26 0x159401383170b16 0x20442048099003e)))) (q (q (q (w 0x12de0da8734804f 0x21020c0c1811115 0x12dc2c581810bea 0xf7421241818a92) (w 0x1f945628be90e22 0x8240798a3518de 0xc4425b8181037a 0x6bc00f8549061a)) (q (w 0x6fc30b84b6884b 0x12de4088027003e 0x8240798a0310b9 0x152430b8181037a) (w 0x20440138425003e 0x141c34941818132 0x12dc0c081cb03a6 0x7c4088027084a))) (q (q (w 0x6f443e40278132 0x1a0c2c68181908e 0x7c2a4830d0622 0xb22212c0270132) (w 0x7c2a481810b1a 0x179a25bc617004e 0x12e445f80f301fe 0x1c4c49d8615158e)) (q (w 0x1596013801f0aa2 0x211c4d38ccb10c5 0x12dc18b85650b1a 0x9c04c801f084a) (w 0x6d408f87e0884b 0x3cc078899f104e 0x20c5fb81611a4e 0xc34188818109ba)))))) (q (q (q (q (q (w 0x1fa225bc1af0a92 0x9f45998011036a 0x349c07880ed154a 0x13740418bf702c2) (w 0x123c3f5427d835e 0x6bc0df81cb03a6 0x123c30b8180891f 0x9c21284b704fa)) (q (w 0x9e00f85490132 0x2660de89cd10b5 0x10962cd8a9d11fd 0x6162cc859b0309) (w 0x123e3f080f314f5 0x146425bc6150fe1 0x1b1c13c844a8acb 0x10962128a9d15c6))) (q (q (w 0x31c42ab8471071e 0x50c3ce86210cae 0x1614484438f8bde 0x1b1c39985d5153a) (w 0x26bc53d826d17a6 0x15941c7891710b6 0x50c3ce801f0bde 0x143c28a85170a1a)) (q (w 0x1c6c3a38723004e 0xb24188861f0e9e 0x36a4054438f8c2e 0x2f4c2b2c6c90897) (w 0x123c283826d0f6e 0x50c3ce87f50ff2 0x185450e88f68bab 0xc4430f874f0e36)))) (q (q (q (w 0xf421c7c38f0592 0x17d6209840f0032 0x3cc1a5c9ff0695 0x1a4642088910412) (w 0xa21a5c2090695 0x26434886938622 0xba41c786170a92 0x9c28c850d0a2e)) (q (w 0x1dfc140469b803e 0x11ec42a82850f0e 0x175434d846b08f2 0x1d443a786e70e36) (w 0x162c34883110c3e 0xe3c2b086170132 0x143400f854905d2 0x146428785150a2e))) (q (q (w 0x10ac3f24281804e 0xb34480438f8fc6 0x17563f187e1091e 0x17545638af91429) (w 0x143428c82810c2e 0x145c593801f004e 0x1ba4688469b804e 0x185c2ea45f58bea)) (q (w 0x9c28c850d003e 0x148c24647358502 0x20fc4d4834a8a47 0x297c1698ae88697) (w 0x360418089d1044e 0xe540908a571a9a 0x1cd42c586170696 0x9c286801f0c42))))) (q (q (q (q (w 0x332a1a5c69b0502 0x21dc30b885b135e 0x7c140869b0696 0xfc2140c0270a2e) (w 0xb2614082c90396 0x184345842f0ce5 0x357420784130032 0x205a00cc79d07ca)) (q (w 0x24ec37c80190a0e 0xc4430f87470e9e 0x26434881cb03a6 0x7c2a482c90c2e) (w 0x146428b850d0286 0xba401382810a96 0x72c0e985f88593 0xb2430b80990a46))) (q (q (w 0x50c00f85490502 0x9c28c85170a1a 0x2646b186828503 0x7c2a486170302) (w 0xa0401385190a2e 0x6062c787ea8133 0x6042c78835108d 0xb2634685648303)) (q (w 0x1fe4283826d0f6e 0x50c3ce87f5091e 0x1f1c13682c88697 0x211c4d3850714f6) (w 0x50c3ce88c3118e 0x140c6948bce8593 0xa16310828509e2 0x1e0c07981db17ed)))) (q (q (q (w 0x1a342b643f190a2 0x267c5568bf6885f 0xa144f483f1085e 0x7c0c0834b0592) (w 0x145428681430f3a 0xa0401385190a1e 0x1d3c38d87510dce 0x185c04c83110c3e)) (q (w 0x267c5fb8dc48303 0x185c0c081af0396 0x266140801f0132 0x257c693807f17ed) (w 0x1fe04184dd03ba 0x1c6c217858f123d 0x187c3a8874f0dce 0x141c3ed81cb0622))) (q (q (w 0x245c466807f1122 0x7c25a80990ffe 0x145428b81430f3a 0x26614080270a1e) (w 0x26a441383951385 0x60607980f101c2 0x20fc55f860f1171 0x57c552812107ae)) (q (w 0x92c26e80830302 0x143400f86170baa 0x26414080270a32 0x27541b089c28303) (w 0x26bc19b8737062e 0x57c3ed80f101c2 0x484283889104fa 0x21dc26e808300fe))))))) (q (q (q (q (q (q (w 0x2640c087ff119a 0x12d401385170502 0x7141924027803e 0xf9463f407f8f22) (w 0x6060878c608133 0x92e2aa840b0979 0x9f6443859d10a1 0x92e5e98d110495)) (q (w 0x18c2a884771a21 0x19d4339868b0496 0x3702031c01701a6 0x9f40318dc70b3a) (w 0x5340a880d1006e 0x92e08782e9077e 0x141c1dc82c10ed1 0x1fc6e383890cb6))) (q (q (w 0x7140dc81cf12ba 0x24ec38d824b035e 0x1d1c3a786d90d4a 0x2bfc189861f0ea2) (w 0x9c00f862b0c2e 0x171c217407f8c76 0x2812125c2e9077e 0x9c174807f1566)) (q (w 0x140c2a78ddc84fb 0x141c3c742818cae 0xa043d7824b050b 0x1e443cb827d0a2a) (w 0x353c3a886e70f56 0x187c3a7871b0e8e 0x9c174807f1566 0x1854479424b8c2e)))) (q (q (q (w 0x18c485858b04fb 0x1c6c3a3893b003e 0x1d4435281510e9e 0x31f46d042818c3e) (w 0xd841928cdb0cae 0xefc1408003163a 0x1b6401b80171a9e 0x1a9463181510e8e)) (q (w 0x92c087861f0ea2 0x9c1748ab30c2e 0x11e45a6428180fe 0x24ec0698063196e) (w 0x1cfc3a7871b0e8e 0x1a3a164c0170e9a 0x141c3e889a508f2 0x143c14089e90592))) (q (q (w 0x54401b8017140a 0xefc125810f18c6 0x1c6c3a886a50db2 0x1fc559861f0e9e) (w 0xa12125c02705d2 0x1fc12581d10396 0x198c5f5407f804e 0xa0616089288497)) (q (w 0xd44125880303c2 0x1e4438d86170f2e 0x187c6e887470e9e 0x1ed428b879b003e) (w 0x254a142c02700fe 0x92c4dd879106c2 0x1ea2164c3510cc6 0xbb417785811852))))) (q (q (q (q (w 0x145c30a84b90f4e 0x16343d342ef8f5e 0x11e4192c6150f42 0xbbc49d87130aaa) (w 0xc343cb82c90f5e 0x1e6c3da8517050a 0xa1603f8027003e 0x1f6c04a861710b5)) (q (w 0x1ffc48b889100c6 0x34401b84b90a2e 0x24ec38d814d02a2 0x1d1c3a786d90d4a) (w 0xc4c087861f0ea2 0xefc00f84b5050a 0x250a04ac07f05d2 0x1e5c1a885070502))) (q (q (w 0x7c30f87470c2e 0x145c3cd8095035e 0xa06013807f0f6a 0x8a42358a110f51) (w 0x19c04e823d0176 0x80407d80e70f3e 0xecc1c2859714f6 0x250c0da82c10f22)) (q (w 0xb2428387af0f1e 0xa04186879706a2 0x7c3cd87b50a2e 0x2540d7807f004e) (w 0x187c6d787468503 0x7141d782810626 0x25603f80950502 0x1d1c4a7807f1941)))) (q (q (q (w 0xba404a8ab30c3e 0x18c6764281804e 0x370c0a88917006e 0xa040e8810f18c6) (w 0x1b64352893b0e36 0x187c3a887470e9e 0xefc03f80951566 0xde013854905d2)) (q (w 0x1b72031c02719e5 0x1fe166835b15c2 0x7c03f8af700c5 0x18e01b80270f32) (w 0x1e9a04ac0e70f3d 0x1ebc00f86150b16 0x27c41924281804e 0x1ea42c08cf2850b))) (q (q (w 0x18c3da8281050a 0x9c00f86170f2e 0xa060138daa80c7 0x35b464489150129) (w 0x1ed43c883950502 0x18ac03185170a32 0xdc0138799003e 0x2561d587c080c7)) (q (w 0x3634407819b15dd 0x20fc420848d0cb6 0x152425a863b0c2e 0x66e6c98037003e) (w 0x7c140c58b158d 0x211c2c68ac6850b 0x216c14288550e1e 0x66e00f819b0c2e)))))) (q (q (q (q (q (w 0x66c142c617109d 0xc6c502419b9b26 0xbbe031819b0593 0xe542b7862115bd) (w 0xf0c1df88b70fce 0xc9618d8028861b 0x357c5c380af1b51 0x1c8c3a886e7002a)) (q (w 0x1b2418d861f0e8e 0x27a419284751b82 0x1f845ae865710aa 0x185c41f885b10a2) (w 0x1d3c391871b061a 0x66c18d861f0e8e 0x145c2868063006e 0xbbc28c850f0a2a))) (q (q (w 0x151200acd93050a 0x2be42e807f15ee 0x218c30a858d10d1 0x2ac4c283e50337) (w 0x9c00f84b506a2 0x2ba055c015006e 0x5401b80ab0592 0x308a055c063003e)) (q (w 0x2174438824b0b16 0x5401b801f096a 0x259c33189ba815f 0x162c441424b86a2) (w 0x7c00a824b0c2a 0xd4457b8de8850b 0x2bc00f82851116 0x1c3c0cd40af802a)))) (q (q (q (w 0x2bc01b801f10ee 0x2bdc47e419b8156 0x348c44883510c2a 0x2bc0cd85510e26) (w 0x2ae0558015003e 0xcbc6de83611991 0xb2405540af8636 0x2ca458740ab80c6)) (q (w 0x39c6f3419b8cb6 0x21746b689cb072a 0x1cda0cdc38f0336 0x35b44e581ff01ce) (w 0x66c3ff88771122 0x163c0b8419b8a1a 0x1d1c39186570a06 0x145c0cd831b0c3e))) (q (q (w 0x18c25a801f002a 0x5c601b85190fc6 0x218a142c31b17f1 0x185443482850b1a) (w 0x14640cd817110e2 0xdc00a80ab0a2e 0x5c603184b5003e 0x3441008a290f59)) (q (w 0xb3403f89c91456 0x1d443528171050b 0x14640cd831b0c3e 0xdc00a80ab0a2e) (w 0x5c603184b5003e 0x109a177c12b1b0d 0x2d1c073820111ea 0x13c428189c91456))))) (q (q (q (q (w 0x21dc6b682ef015e 0x14640cd81710ffe 0x7c25a80ab0a2e 0x2ae00a8063006e) (w 0x21ac00f85811429 0x23c2057c0ab006e 0x22141a88af70c2a 0x5c600f80150156)) (q (w 0x5c46ac85810a89 0xa120b8c015003e 0xc6c30f87510d4a 0x18c1648170850b) (w 0xbbc5da4171815e 0x66c14287ff1212 0x35b40b885170a32 0xdc00f84b5015e))) (q (q (w 0x56055801500c6 0x36ea055c5970765 0x18c00a81c5006e 0x6bc2838094815f) (w 0x540e281d1012b 0x1f520b8c0af00c6 0x1e1a0cdc1af114a 0xd5c4eb87f90ce2)) (q (w 0x7c6e381af0336 0x73c0dc81c503a2 0x66e0578063002a 0x1b4a142c61712b9) (w 0x1dc2177c78d1652 0xa1430b87e10ce2 0x37946978890850b 0x7c0b8819b050a)))) (q (q (q (w 0x6e40e281d1035e 0x2bc0318015039e 0x22441ab82ee82e3 0x6bc28b80950fb6) (w 0x1fcc1ab8670812b 0x5c429c88850f02 0x9c00f8d93012a 0x7140e881af006e)) (q (w 0x18c00a81cf0372 0x7fc5e44027815e 0x141c4e48a470f6e 0x6e4057802702ea) (w 0x18c00a81d1038a 0x13c40064015803e 0x176c22b89f6803f 0x82455d8b01156a))) (q (q (w 0x20b2013c6570c42 0x18e27c8037802a 0x36a204ac10b1875 0x5413d40af938e) (w 0x3ec3cf417189f2 0x31fc118864082eb 0x1b6418d810f06d6 0x66e3a3894f0ea2)) (q (w 0x20244e880e714f5 0x8c66b6891518d6 0x8c611883911979 0x70c6bb89c70895) (w 0xf9451689ea850b 0xc366948de285df 0x1fbc186843511dd 0x1d1c3738723124e)))))))) (q (q (q (q (q (q (q (w 0x1f2c304861f0ea2 0xb8c53d832f0622 0xb9c44088e10a0e 0x6f407988bd11d2) (w 0x212c2c6858b0412 0x5c430b85610f4a 0xc3627c801500c6 0x25dc55782151785)) (q (w 0x22f43a883e50d4a 0xc4c068858d0c3e 0xd4424c88e718de 0x185c42582091002) (w 0xc9600a862b1102 0x367a03fc07f15ed 0x43c6ae85c9050a 0x9c474807f10ce))) (q (q (w 0x1a9437388e51136 0x1d1c391893b0ea2 0x212c192831b0c3e 0x219a013c0150c2e) (w 0x33fc0cd87ef0462 0x185c425802711de 0x54192831b0c3e 0x18c0b8830d09f2)) (q (w 0x18e6be8284804f 0x5401384f911c5 0x271c528867a802b 0x1fe30a87cc804f) (w 0xda0cdc2271aa9 0x5600a81710b02 0xde10883dd0ad1 0x223200ac4f90029)))) (q (q (q (w 0x27c444541718cc6 0x8c628b888510fa 0xbbe49d872305dd 0xc3615386790d95) (w 0x20f2192c8ad0aa9 0x5441c434b9b06 0xe3e1b88642870b 0xa342bc845f0bd1)) (q (w 0x194c3038d75099a 0x149c11e43ab8ca2 0x22c1038d170556 0x6121d7c07d03ca) (w 0x21420c2c90b08f2 0x8d418243b98c2e 0x37603c80dc8787 0x2b421f8c6131225))) (q (q (w 0x23cc166843581f6 0x1bec30b861510a2 0x2354436812f026e 0x18441ad8ac088ef) (w 0x127c166874b041e 0x244c42888f30c42 0x245c30986170c2a 0x243c46a886d08ee)) (q (w 0x127c26784c488ef 0x123e63d84c6891b 0xee224cc2271065 0x15c225cc129125e) (w 0xb341dc450f8b36 0x143c10a85238606 0x1264291450f8252 0x1d7c392850f11fe))))) (q (q (q (q (w 0x166c25c83610c82 0x191224cc86d0252 0xc143ae83610a1a 0x126624c890e8973) (w 0xfc627c83f1121d 0x9f2119c2330769 0x20cc4438d0115ee 0x4d4180427d8636)) (q (w 0x190428f83610fea 0x9f4487417b82f6 0x18ec2cd817a84fb 0x243c30f8747129e) (w 0x239413e82cd11aa 0x12641f883b90f56 0x243c43688d508ee 0x9f615f824c82f7))) (q (q (w 0x15521dccc3312e1 0x5443f43f183a6 0x12665e3841288ef 0x1d3c35286f902a2) (w 0x1854468450f8ea2 0xc6c189885c8a47 0x14e61fa84c48a4f 0x180a2a5c61511b5)) (q (w 0x135429c454f88be 0x182c2bd45398a56 0x15e609386fc8acb 0x167622a800d080d) (w 0x4e22e3c617104d 0x172c3224139800a 0x4bc1e245d58a36 0x5c0a645e9826e)))) (q (q (q (w 0xfb44bb45f982a2 0x192c2f543ed8432 0x192e1aa85968c0f 0x4fa338c60f1919) (w 0xbc0f1834d068a 0x78e1378996827f 0x19ce1e383c90989 0x1a0e36287310b5d)) (q (w 0xe8a345c475162d 0xf94535468f9a76 0x1a6e286863e8d23 0xc5406b89a31aed) (w 0x1b1600a8848862b 0x1bf2369c6150e01 0x310426447018b02 0x134c24f812919fa))) (q (q (w 0x8641f485748e1f 0x1cc622a840687d3 0x195239ac31b1b79 0x1d76329866d0c42) (w 0x1d62122cbb70489 0x1b34152477f8c26 0xfc2b747838d76 0x2da430f403f8ae2)) (q (w 0x1f362968ab88ae3 0x1f4615181cd0751 0x1d5233bc1350ced 0x170c2e282150af6) (w 0x4d43a9864105f2 0xf1c1e584cd01fe 0x1dfc38e42f98792 0x13223f3c4f90eff)))))) (q (q (q (q (q (w 0x25441e483c709a6 0x333c0e881bf19ae 0x1084213842d0fce 0x134c66b47f5896a) (w 0xf1c296848c8fff 0x131440a841a9007 0x11ac26880809023 0xf1458185571ab6)) (q (w 0x1d3c38d87f5078e 0x109c4018ccf0c3e 0x209a040c42d0842 0x141c3148011066e) (w 0x1e7c0408844902b 0x1ddc1d183c5102a 0x333c3fa86fd1a82 0x10b421084271006))) (q (q (w 0x205661687028103 0x1334264850d09a2 0x211240bc3c9078e 0x20437187490c3e) (w 0x2062108427085a 0x335c434c629104d 0x2043ac831b062e 0x108421383c5085a)) (q (w 0x143426c88148103 0xf1c09484cd0992 0x184c38e48158792 0x221657b86fc90db) (w 0x109c422808110d9 0x1c0a040c421085a 0x1d64443c4d117f2 0x19cc091879f061e)))) (q (q (q (w 0xda43f4853f099a 0x200c66783c9078e 0x2042168421084e 0x2054443879e9137) (w 0x200c667889b0ea6 0x1fd42168421084e 0xc6c42248158eb2 0x205449781290f3e)) (q (w 0x226c3a9808106c2 0x2062168421084e 0x4a43ac82c90f3d 0x20426284c90a1a) (w 0xf241e3889b0ea6 0x109c4018ccf0fea 0x21142e3842d0842 0x2062168421084e))) (q (q (w 0x187a164c6d705e9 0xbd236bc7590636 0x294c66748038636 0x1334286852f0c8a) (w 0x200c07f81090fd2 0x1b644a7871b074e 0x1d443a3874f0dce 0xf1c216836b0dae)) (q (w 0x1fd41e48421084e 0x1d6418d80810e6e 0x1d542e18d188daf 0xf1c1e58c470c8a) (w 0x1914641875e8c8b 0x333a322c31b0dfa 0x1fa428f8815899e 0x14342668673026a))))) (q (q (q (q (w 0x108421383c7085a 0x1d4c04087370792 0x205c66748878dae 0x1fa409a84cd0a5e) (w 0x10b4443864506de 0xf242108427078e 0xc6c04087370fea 0x191636b87530eb2)) (q (w 0x10b421384210ffe 0x211427c886c8daf 0xf1c26481230a8e 0x191466b80810792) (w 0x1b5c21684270842 0xf1c36b84c48103 0x333a040c0810792 0x19cc4a884d70a3e))) (q (q (w 0x109c1e3842d099a 0x191625a83c90842 0x4a44a883750ea5 0xf1c26446d7896a) (w 0x1b5e26986d70792 0x1aec3668d3d0549 0x11e466685f304aa 0x1d3439f874f0e36)) (q (w 0x12323fac5c50c3e 0x1bec3fa8ccf0a5e 0x10b42138081078e 0xdc436b879f0842) (w 0xdc61ba87e906e6 0x1a6a37dc70118b5 0x13543a384c5129e 0x199443644d58c3e)))) (q (q (q (w 0x109c0408b430eb2 0x28aa332c421085a 0xb3468082ff0466 0x13541b887028467) (w 0x199411987530626 0xf241e386fd0eb2 0x10b421380811686 0x1b5c3cf83610842)) (q (w 0xdc637d87550b8a 0x187c3a7871b1a79 0x1ddc42284d58626 0x1d4c1ba87e91112) (w 0xd840408b430466 0xdc466786d70f3e 0x1bf42168421084e 0x11e42688d5a8467))) (q (q (w 0x1fa42a386730e12 0x18ec0408b431646 0x1bec3aa86d70f3e 0x10842138371199e) (w 0x188c46b4547885a 0x1354334877706a2 0x18ec0408b430bde 0x333c36b879f06c2)) (q (w 0x10b4210842706e2 0x1d4c1ba87e90466 0xf2c30888450a8e 0x10b421084270792) (w 0xd4446b87768c47 0xb3c3ac866909aa 0x1d4c1ba87e90c46 0x2d0c2f782330a8e))))))) (q (q (q (q (q (q (w 0x1e7c1b0863b0102 0x109c1b88ccf0dae 0xfa119c42d0842 0x8cc2e343718dda) (w 0x10842168427108a 0xedc2d183bc8467 0x2d0c1a8877e89ab 0x108421684270102)) (q (w 0x1fa468582f88a8f 0x8cc321850d0a3e 0x10843ac87e7199e 0x190a17cc42d084e) (w 0x191466b42338466 0x1fa459187530626 0xbe4119850d0a3e 0x333c3ac80811686))) (q (q (w 0x10b421084270fce 0xc4c44287528467 0x185457586290f3e 0x109c21087590a8e) (w 0x171a17cc42d078a 0x187c3a3894f0466 0xbe42e342338eb2 0x21a2119c7590466)) (q (w 0x109c42283c50c2e 0x2eca17cc421085a 0xb346808ab7149e 0xc643a986fd104e) (w 0xf241e587590626 0x8cc39b82f90f3e 0x10b421380811686 0x136465642f98842)))) (q (q (q (w 0x11e423f8d5b0eee 0xf1c1e2842d08d6 0x1d3a1e5c421084e 0x143417c861f141e) (w 0x14b466783cb0eb2 0x108421382330e6e 0x15440843cb885a 0x3fc352871b02a2)) (q (w 0x205c26887510e9e 0xf241e383c50c3e 0x1fa40dc8c2d1ab6 0x1e7c28682f90a7e) (w 0x14b466787590796 0x109c21682330e6e 0x287438143cb8842 0xf1c1e584c509a2))) (q (q (w 0x151e3a7871b0792 0x6e43f4834310d9 0x109c0408b430a8e 0x1cdc3ac8421085a) (w 0x10b421387ff0466 0xf1c1e584c50842 0x108426288150792 0xf1c1e5842d084e)) (q (w 0x1d6417c861f0792 0x1d6400a886c8103 0x15ec11385948467 0x2041198b9a85f3) (w 0x8ce21684270842 0xff430884e9001d 0x2a1c0a943c98aba 0x128c19443cb82a2))))) (q (q (q (q (w 0x89411e43298cfe 0x10b607884b28843 0xb34505804d156d 0x165609289b48a8f) (w 0x21240798ccb0a45 0x1e8c1888865062e 0x1d122e3c02f0636 0x112a311c06b00ee)) (q (w 0xbba322c103004e 0x2ca177c05d00ae 0x7a422dc0bd08b6 0x19ce29b8a268ccb) (w 0x145628a846d14b1 0x15c10c868702a1 0x1a6e28685508d0f 0x156c27584f70b39))) (q (q (w 0x15c01d81508ab7 0x141427980088077 0x1c061fe8a888daf 0x31e06380cb031d) (w 0x2f6a0bbc4e702ed 0x16b431744a38946 0xf5c21643418682 0x65e1ee81968b5b)) (q (w 0x22381c3511981 0x24421fdc3fb07ea 0x1cde27184570872 0x1d4e093811d104d) (w 0x1dfe66c87131015 0x1bb63768bb91501 0x1afa3f3c36b1899 0x29146b9437186e2)))) (q (q (q (w 0x3f45d647f588f6 0x1ffe09a8ab881fb 0xed2405c135107d 0x123a408c64f1aa2) (w 0x147c3f08381026a 0x2254321448f8a1a 0x205e0b68910902b 0x1b14434c61310b1)) (q (w 0xac43008d6090db 0x221627b89108563 0x207a443cda710d1 0x330c20348958b02) (w 0x3214443489b894a 0x22a609a84cc910f 0x174456c0570ce9 0x1e5a45fc50f116f))) (q (q (w 0x6fc0e887e1129a 0x1cdc4fb865b1082 0x48c5d148d588b2 0x147c3f084550e6e) (w 0x1e5c0e28dc091af 0xa446a885b11ae 0x187c3a7871b0a9a 0x131246ac84b08d6)) (q (w 0x10b246bc49f09a6 0x1d4c56383dd093e 0x115436287370996 0x33f40fa88a4885b) (w 0xdd445a883f0916 0x190c31f88951082 0x253c56385070862 0x11ac28f854d0e26)))))) (q (q (q (q (q (w 0x1b1427c884b0322 0x235c6c244318e6e 0x27dc32d88d51082 0x13e422a843110b6) (w 0x10c639b86c508b2 0xc4c2a6c1c50051 0x1e5c269842c91ab 0x212c454883f11aa)) (q (w 0x141c27c849f0f7a 0x11ac22a84310fc2 0x21a46d386c50e6e 0xbbc4fa442d90ae) (w 0x13cc48842ef8e26 0x1cde44a884c8863 0x2442426c47f13cd 0x209a470c5370a7a))) (q (q (w 0x198c15848f1825a 0x23ce2228bf48563 0x23d628f81b512d9 0xabc0f080a104c9) (w 0x23fe2c6881e91ef 0x1552480c65b11e5 0x106a485c51f0372 0x14ec5ad491587ae)) (q (w 0x23fc56349178bb6 0xe41f948ff90ae 0x19da1f9c40f082a 0x1cc5a2467783ae) (w 0x24d630988569253 0x21b24a1c50710b1 0x28746d64949896a 0x257628f8c9292a7)))) (q (q (q (w 0x259e16a812f0605 0x211a4a1c6131285 0x13e443448ff91fe 0x25c60788af090d3) (w 0x134c24f8dcf0965 0x1d4e42b875301e2 0x25f6309850310b1 0x1d4c269849f110d)) (q (w 0x3dc072475390ae 0x1cde39b885681cb 0x1d2430f8281005d 0x25b42a888b50e2e) (w 0x323447087e10372 0x215c3a98797093e 0x2212140c7370a1a 0x138c140884b0a56))) (q (q (w 0x1cde09988f08503 0x12cc1ee85e9098d 0x187c1898ac7107e 0x131e3a98797093e) (w 0x1ef40e28953103d 0x21641ea8507108e 0x1d4c3cb8613158e 0x131c3a7871b10ae)) (q (w 0x12cc42b82811096 0xa0642b8869093e 0x22d2263c97d10ad 0x2b1c2f4c8950b16) (w 0x123c0e2802f12da 0x215c189883f1bca 0x1ef2247c7530f2e 0x123e42b848f1286))))) (q (q (q (q (w 0x4cc26583ff0861 0x3944ae87e111c2 0x1d3c38d84c70502 0x1d4c3cb848f0c3e) (w 0x3fc53844c790ae 0x1e5c3de81c50ae2 0x131c42b848f01a2 0x71434d87530502)) (q (w 0x1d3c38d84c70f7a 0x1d4c3cb848f0c3e 0x21a442b428190ae 0x36f2140c2811096) (w 0x15343cb448f86d6 0x133c42588570ea6 0x80c01844c78502 0x2d2c04780e5104e))) (q (q (w 0x39633b813514c6 0x2444051842d0169 0x1dc40eb805509e6 0x1f84268884700be) (w 0x187c3a7871b1216 0x212c42b87530f2e 0x131c3de8281099e 0x28c0c381a6910b)) (q (w 0x1dc4045873703ae 0xa04268884700be 0x221421887530f2e 0x1d3c38d890b0fc2) (w 0x215c3a987970c3e 0x1ef414084cf1096 0x12640a74187898e 0x1344423849f030e)))) (q (q (q (w 0x1d3c37c87510d4a 0x215c3a987970c3e 0x15405a41878502 0x3fc39b814f0116) (w 0x2f9c13e414f83ae 0xffc413808b089a 0x69c266816902d6 0x1e5c24f80a3029e)) (q (w 0x187c3a886a50ea6 0x11ac21881d710ae 0x11ec3b8847910aa 0x211c267884b030e) (w 0x101a0a7c28109a2 0x5a604e80a30b0a 0x5a405b808702f9 0x2a9c062883f1152))) (q (q (w 0x15402e82c50cea 0x54c37f881f006a 0x1ef40e28b250ae2 0x127c4288843029e) (w 0x1ab435287530f2e 0x187c3a7871b0ea2 0x11b4238846b10ae 0x11ec3b8847910aa)) (q (w 0x211c267884b030e 0x1f82043c28109a2 0x1c6c043814f92ba 0x1d4c3cb861f0e9e) (w 0xa0442b84cf1096 0x2b1c2f4863e810f 0x257442b8713129e 0x147c3a98797005e))))))))) (q (q (q (q (q (q (q (q (w 0x1f8414084cf1096 0x10a42308c3482d3 0x89c16982d5080e 0x2bcc1c081ff163e) (w 0x5f6454813502d7 0x3794189883f02d2 0x1e5c24f8087005e 0xa0442b84d10ea6)) (q (w 0x13340b58168810f 0x379401784d1093e 0xa0442b8313107e 0x5a20b5c7530f2e) (w 0xc4c41f816b026a 0x61e42b87530f2e 0x187c3a7871b12b9 0x54445686fe834f))) (q (q (w 0x1ef40e280d3164a 0x11ac238846d1252 0x7fe00988511086 0x2f4c2aa88bf1771) (w 0x1d3c38d81c501a6 0x13cc332891084fb 0x7fc13e87bd0116 0x214442182c103c2)) (q (w 0x1c6c3a886a5093e 0x1cc07f861f0e9e 0x61c0d387e10e6e 0x211c267884b010e) (w 0x1e5c140885709a2 0x94c1d341ff8ea6 0x1b641b5880284fb 0x327a218c61f0ea2)))) (q (q (q (w 0x7fc40f4499839e 0x10c442084990ee2 0x69c3f088a9107e 0x1e5c24f80ff0982) (w 0x1a9426888470ea6 0x212c0c3861f0ea2 0x69e1408857099e 0x6ac0d480a3102d)) (q (w 0x68421680b88353 0xaec0478353031e 0x1ef40d4837b0b2e 0x6e40e288410fc2) (w 0x3920d0c1af03a2 0xd8458e883f0956 0x15440f86d90352 0x15c42180030f7a))) (q (q (w 0x1dc40d085f902a2 0x69c26888470932 0x187c3a886a501a2 0xa0442b84cf1096) (w 0x21c0c387530f2e 0x187c3a7871b029e 0xa0442b84cf1096 0x3960c387530f2e)) (q (w 0x210428f836f0185 0x3940eb81e90fc2 0x1abc42187bd0006 0x6840a880570bf2) (w 0x3440d384990ee2 0x61c30f87510d4a 0x215c267884b010e 0x1e5c14084d1108e))))) (q (q (q (q (w 0x2ee42a840c38ea6 0x34c5e9867501cb 0x17e40a880570186 0x210c24c87710342) (w 0x211c3a9879710a2 0x1d4435280d109a2 0x61c30f874f0e36 0x215c267884b010e)) (q (w 0x213a061c1a70502 0x11e442a85731b7e 0x19d401d803d0826 0x1a9442888431772) (w 0x3043a387230ea2 0x30c0a2814717a6 0x1be438d87530f2e 0x21c0c3861f0e9e))) (q (q (w 0x211c42b84cf1096 0x212a0a7c28109a2 0x53c14084cf0aa2 0x1e5c061814501aa) (w 0x187c3a7871b0ea6 0x53e42b8087030e 0x2dec209803d0795 0x2c4c37f41a188f6)) (q (w 0x75c0d4846d06c2 0x36c3f084130d2e 0x210c0008107007a 0x1ef4060814710a2) (w 0xf2c5e284108183 0x53c0d087710182 0x30c0a3814517a6 0x253c37c871b034e)))) (q (q (q (w 0x1d443a3874f0d4a 0x210c04381870c3e 0x211c3a98797093e 0x215c267884b09a2) (w 0x14143de40878502 0xf42061c0870183 0x54401e84110c2a 0x394374867500ae)) (q (w 0x30c0e280d301aa 0x1d3c35286f90e36 0x210c0c3861f0ea2 0x211c3a9879710a2) (w 0x215c267884b09a2 0xf604384330502 0x2dcc189880b02d5 0x30e42b87530f2e))) (q (q (w 0x147c5dc87e1116e 0x1d4c3cb88511086 0x133c42584d1108e 0x41e04384330502) (w 0x78441f88a51169 0xc4c0b4863f112a 0x1d2430f8ac71bca 0x1e5c3898717129e)) (q (w 0x5a20a2c8570ea6 0x1d4c3cb8b730186 0x22dc07240c390ae 0x15c43a781010e36) (w 0x210c3f081690c3e 0x215c268884710a2 0x71406180870866 0x1e5c14084cf1096)))))) (q (q (q (q (q (w 0x2162080c03d0ea6 0x184c2a88145828a 0x212c0e28857020e 0x1d4c3cb8281099e) (w 0x184c0a24107807a 0x21444218bb901ca 0x714043843310ae 0x1e5c14084cf1096)) (q (w 0x5f441f41458ea6 0x1e5c24f8de50626 0x51e42b84d10ea6 0x53e1f08cd3109d) (w 0x22a40a7858514c9 0x40c391871b107e 0x187c2b887470e9e 0x41c0a286b5028e))) (q (q (w 0x207c06180570202 0x1d4c3cb849f038a 0x133c42584d1108e 0x30401e828110ae) (w 0x61c014403d810e 0xf43b881cf08f6 0x134442387530f2e 0xa0442b84cf1096)) (q (w 0x225463488b4807b 0x1854563802f0c7e 0x1c5c4a787490c3e 0xf428688570e26) (w 0x21c4ae8796810f 0x1d4c14084cf1096 0x216428487bc8183 0x1e5c2a88613038a)))) (q (q (q (w 0x215c267884b0ea6 0x2384043850d0502 0xf601e80c10fc2 0x2fca043c62517b9) (w 0x79404b40c188da 0x17aa061c0b70176 0xdac63241018522 0x300c5418b40820f)) (q (w 0x51e4cc83a2828b 0x53e19082591b39 0x14820b4c56b0849 0x253c30a887b14ee) (w 0x2ef20b5c6df127a 0x278a0bec40508ba 0x8cc3a041878952 0x16dc1ef80ac8343))) (q (q (w 0x69e21183270b76 0xf1a0d4c613111d 0x2bf4183804f0256 0x7961668211041e) (w 0x20e40ffc0151809 0x160441585810503 0x139422080088577 0x7940b94321806e)) (q (w 0xf640d385690a0a 0xca418383c909d2 0xc841e3812f0cfe 0x100c1fe849f0c22) (w 0xb342ae85770576 0x2b429f8172834f 0x79627485030a0a 0x14f4056850702e5))))) (q (q (q (q (w 0x13a40f2800f0a76 0x4bc33f8329099a 0xb3424f8611034e 0x2043a040ad8aba) (w 0x18c42208cc08103 0x796108803705ca 0xc1c23186490201 0x4dc11684cd0af6)) (q (w 0x79607d81e48203 0x4040f280ad0101 0xb342ae849f0c22 0x2472040c1a70afa) (w 0x7fc41540ad8c26 0x20e404085810203 0x83c66f40818b02 0xde451b8a2e834f))) (q (q (w 0x8b60db87b683cb 0xe7215dc1251591 0xc1e1668a3f0f5a 0x1fba190c20f0735) (w 0x109a193c77d0376 0x27f2194c0e101e2 0x5d21a9c4eb09ee 0x137406e417581ce)) (q (w 0xdee06b880481bb 0x8ca032c11f00c9 0xb9c10882e105a2 0xbd413a82f6823f) (w 0x13ac27b88448423 0x9d632d8d8c8467 0x14c217bc65f1bc1 0xa44303439b8cc2)))) (q (q (q (w 0xe7629787fe8523 0x5d21e3c37f13a1 0x7745f4417581e6 0xf2e32b8b908793) (w 0x7e20f2c37f03c9 0x196c40741f98cb6 0xf462cc868286ff 0x60207bc0f7032d)) (q (w 0xf8c28a41818616 0x78e1b981e2832f 0x1a1a1f1c1cf0fe9 0x72c2174405821a) (w 0xa1618782848847 0x682212c6130f65 0x904567442d8012 0x12a628f8c26885f))) (q (q (w 0x325a18ec31d05e9 0x51c4c444c18a5a 0x2e5a0a3c1c306d6 0xf442f94495892a) (w 0x131e45b86be87a3 0xd7a272c0151075 0x7b455844e99bb6 0x14264a08d0683db)) (q (w 0x185c555820910b1 0x14c64508d148a2b 0x58a2aec4db0106 0x1b22bbc4db03be) (w 0x46c25d406d80f2 0xba419e80799296 0x72c23c86928b33 0x21d44a584ba8b6f))))))) (q (q (q (q (q (q (w 0xda40b583a68977 0x223c15184bb0622 0x15dc5c981af0ffa 0x1e2c68a815f02c6) (w 0xb6426d81ed1142 0x12ee490891d0286 0x16dc43a8ccb1555 0x12ec47681bd111e)) (q (w 0x12ee48e89211196 0x255a03cc07910e9 0x2aaa2dbc8b90c1e 0x5ac493832f18de) (w 0x1ff4188814305b2 0x223c03c85b7121a 0x12ec3c984dd0bce 0x162c555416b9242))) (q (q (w 0x24843ec816b0977 0x2e622180b882d7 0x2432221c16b1075 0x28d455545b79536) (w 0x28aa2ddc83b1a2a 0x34442a845e99522 0x16dc0ae45eb8cea 0x136c07981df0aee)) (q (w 0x12ec48e41df91da 0x204c36f894f192a 0x12ee4478311120e 0x12ec49288931271) (w 0x7bc2ac842f133a 0x1e2c0d887011242 0x30ac43a87d903da 0xcbc0b588dd0a56)))) (q (q (q (w 0x6c42ae81628363 0x127c2958c9918be 0x20ec0b588dd0c52 0x25bc27d81df0ffa) (w 0x23b426d84eb09ee 0x14c40b1416b81e6 0x6c641d80f317ee 0x57c2f387b900d9)) (q (w 0x34540af406d81e6 0x1b441d80f31142 0x3cc03c883a83bf 0x2b6462f407983be) (w 0x7b60798629024e 0xc440f6844f11b9 0xda40d881df035e 0x152441d81bd111e))) (q (q (w 0x248403c87fd02d6 0x48c22188dc80f3 0x6c403c81d501e6 0x25c40118d0883bf) (w 0x3cc22141ed81e6 0x6c403c81d5085f 0x1b40168508889f 0x17fc31481df02be)) (q (w 0x152424f8b8f09c6 0x1e40ea80f302d6 0x1b622788dd0362 0x248407985bb02b1) (w 0x1414221407983aa 0x1b426988dd01e6 0x134c21788dc8363 0x34a44b741df80da))))) (q (q (q (q (w 0x22e4492860909e6 0x1e407f890d19c2 0x5ac49d8d4f0ffa 0x248418884d311ba) (w 0x20ec68d81b100da 0xc4465481df01e6 0x6f441d406d9242 0x5ac2a4806d111e)) (q (w 0x3cc2cc883a80db 0x30ca03cc06d10ea 0x1854290416b8a2e 0xb640a180790c76) (w 0x1b6079806d1242 0x1082032c1db00c9 0x1e61e3871d0082 0x6c64e381030ae1))) (q (q (w 0x16415385d50845 0x19ec4e386cb16e6 0x2c4c0f18da90cf2 0x1b644a7871b020e) (w 0xcec08681030dce 0x1d443a3874f0662 0x74430f848f0862 0x2dda02cc36b0636)) (q (w 0x77e08682e9077e 0x1c7420185650999 0x14342e181df0026 0x28f41c78bfd042a) (w 0x2c743ec823f1636 0x241c489825306d6 0x216408487fd01fe 0x2374218861700b2)))) (q (q (q (w 0x123c17483bf1226 0x1b9c08386d903c6 0x253c6e181d10ea2 0xc6c30f87471276) (w 0xba41df805883bf 0x344c58a802880b3 0x2e2c10e86b90e72 0x2c4c11f8a3d17fa)) (q (w 0x185c1298747129e 0xba41df8431021a 0x1b64373810703c6 0x123c30f875106d6) (w 0x15ac02c81d10636 0x36643c042a78c26 0x344c4c582a307fe 0x1d5436387390866))) (q (q (w 0x87400986b30d72 0x2ff45c5821516ee 0x77c11f84f5147a 0x1f3c4188b1b0c26) (w 0x370c46987f3109e 0x1d1c4a78b131276 0x185c08480ff04a6 0xba41df8431021a)) (q (w 0x2c74373810703c6 0x187c3a8836b0db2 0x1640e8831b091e 0xd5456a4013854e) (w 0x196c4798da683bf 0x2164563803d10b6 0x2f4210ec857126a 0xafc159423f8666)))))) (q (q (q (q (q (w 0xace3738b74854f 0xafe28c897f1921 0xcce14d83671abd 0x24d442c87530d89) (w 0x283219dc79710ae 0x15521aac24d143e 0xf4436438f88da 0x245c6d3403d90ae)) (q (w 0x2fe442a861310b2 0x23fc01e885b1092 0xcec42b839f1bca 0xf642b89491096) (w 0x9be13782730ae9 0xf642b88690079 0x2122139c94910ad 0xf44208273043a))) (q (q (w 0x87608584bc807b 0x21a139c10d1a65 0x9543c140878852 0x12a12ac5f30bee) (w 0x10f404b404b88c2 0x9041578b070176 0xac454a82bc8677 0x2fea15ec2c306a2)) (q (w 0x201c01e4423837e 0x10c651b803c885f 0x4ea221c3510079 0x34e4154821f01ce) (w 0x17a466583c71ada 0xc6c189888f10ea 0x1b43d985151556 0x39c03c413b8c26)))) (q (q (q (w 0x239c6658d6d0bd2 0x163455540799002 0x31b443a43c7802a 0x2aac28a813b00f2) (w 0xf9403687b3096a 0x5448383c71196 0x5455540798b02 0x5403c8aaa8277)) (q (w 0xf1e0738b8280f3 0x188447984451021 0x6e428f8c2c888b 0xc8e191824c889f) (w 0xc3c0e88a171605 0x123e29d8b2c88db 0x2a6a25dc8190079 0x6820aac15702aa))) (q (q (w 0xaf41de41198232 0x14d4043415786a2 0x13d65538bb8810f 0x174410b8b550d79) (w 0x29ca13bc37304ee 0x147c40a450998be 0x1456084831306ea 0x37a4463858d106d)) (q (w 0x2c3417345219236 0x246a298c35116ae 0x185c01e45599bd2 0x159600a891c8abb) (w 0x4de09b812f0341 0x2aaa2bbc4410b81 0x2aaa2ccc58909f2 0x166429045b78b12))))) (q (q (q (q (w 0x10c02083048b77 0x20ec03c855c8087 0x174630988ca8b83 0x17422ddc5bb09f2) (w 0x179e30b803d196a 0x1fac28f81b919d5 0x17a61c188cd0702 0xf2303c8530079)) (q (w 0xc6618c88290496 0x1fac3bc83571751 0x7140dc81cf0f8e 0x2c8c2ae43578cc6) (w 0x15443f585171176 0x187c3a7871b12ba 0x1e842f483570632 0xdfc4144319917a))) (q (q (w 0x179c2e88319119a 0x20ea18cc5bb0a42 0x148203cc8dd00f2 0x1eca1abc3190b6e) (w 0x228c117437f80da 0x17b2117c3b51376 0x106c2c18069084e 0x7d454b84930c06)) (q (w 0x16d465a89b9095a 0x62425882130706 0x16241da8b9d173e 0x2d9c0ab82bd1612) (w 0x198c125835116d6 0x148401e82cd06ae 0x55e30b83190b76 0x233a0c4c01511a5)))) (q (q (q (w 0x544684213802a 0x10f422c84968497 0x8ae1c9822a857b 0x77a18cc53d0999) (w 0x5dc0c741df8706 0xb4407382e482ef 0xf407c8bca831f 0x1a9438f8b0286a3)) (q (w 0x8fe1b1823e86af 0x57221ec33f08d9 0xf9c25e41198232 0x11e41924493822a) (w 0x12f60f081aa864b 0x160e5f181270341 0x2f8a284c5090079 0x2d422c1c583023a))) (q (q (w 0x6d439745b78246 0x1e122ddc51f06ea 0x32122f3c7f71322 0xb8401e45e981fe) (w 0x31145c6811885c3 0x281c529411983b6 0x180e53c883a8bdb 0x2ec05a825b012d)) (q (w 0x96e006842c816b 0x10b627f8d1f09de 0x307a12dc00f04b5 0x14ec4fb44ef8b96) (w 0x2fb414244ff8bc2 0xba41df86e10d3e 0x1e1a2e5c1c3061e 0x3e401e45538aa6)))))))) (q (q (q (q (q (q (w 0x13cc282825a81f3 0x36a408680268c63 0x676373819c8c7f 0x96a324c2d91b25) (w 0x242a332c4f10a06 0xc2c49f4675940e 0x1a0e36086ea8cff 0x51a343c89317b9)) (q (w 0x39c44e4147861e 0x7ee2d581fa8d27 0x1ad609681330e21 0x351a153c2a70899) (w 0xf235cc76f1486 0x179c01e434f869e 0x1af624f85388bcf 0x155a254c5c50951))) (q (q (w 0x117c4fb46c19b1e 0x362c362c53b1272 0x196c00a882b093e 0x20f4365cc051072) (w 0x48c63a46e99072 0x20e4017861e8dd7 0x1c7608088388e23 0x34c45b8b190dfd)) (q (w 0x424060814d02a2 0x303441d83430fbe 0x1e5441481c517a6 0x1c6c38e84d309a2) (w 0x1c443a8874f0d4a 0x20cc01788250dd2 0x141c6024343907a 0x20e41a187bb0dd3)))) (q (q (q (w 0x1c46283883a8687 0x9d421585351b11 0x10ae4108839180a 0x40239bcb090079) (w 0x20f441c83430856 0x5262de81488687 0x20b441c84cf0201 0x20f441c86cb0686)) (q (w 0x10ae2cc88388687 0x1d1c4a786430685 0x55e0ab88208b33 0x102441c859906ea) (w 0x10ac416851f0bde 0x20e4017861f0686 0x16f61fa85b68b33 0x13742cc87df0202))) (q (q (w 0x4b437e45999072 0x2f544c786438996 0x20ac29e83f509a2 0x20e42ae87df0502) (w 0xa0428a81568503 0x17bc20485990f2a 0xd0c41c842b105a 0x2e04253857882af)) (q (w 0x10ae6c58c048503 0xeda0abc1571072 0x164a253c3bb16da 0x32c43ef42818502) (w 0xa042aec7950a2a 0xd0c0ab8ba11042 0x139441584d1093e 0x30244168839181a))))) (q (q (q (q (w 0x15e609684ca8503 0x1d43ef850d0c85 0x1c6c3b7895d0aa2 0xa43a7846b08fe) (w 0x20dc01781c50c3e 0x20b4268834302ae 0x20ac6c583f51812 0x141c3dd883909ca)) (q (w 0x63203acc0d1076 0x1e544538593960a 0x20e4272882b00ea 0xfd442f4075981a) (w 0xa0441083d50aba 0x362c03a80051742 0x134424f883b0686 0x20e460684e51056))) (q (q (w 0xa4203acc09105a 0x11e42a6428188c6 0xbc41c80751052 0x1bf412182a680eb) (w 0xa4653081d70cee 0x1f0c1d3826f1b51 0xc1410a857284df 0x2c94364826f06c2)) (q (w 0x209441181d117a6 0x1d4437384471066 0x1d3c38d87470e46 0x1eec418802f0c3e) (w 0xa9c0f08a5a854f 0x115423086b90522 0x22a41f083fd07fe 0x187c3a786f9026a)))) (q (q (q (w 0xa4624f853d005e 0x21605d844d0109 0x7843ef851f1495 0x50c1ff8455010a) (w 0xffe16381570096 0x111e28a83051041 0x2ec29b84910b39 0x111c3ef81e10356)) (q (w 0x8d42038045009e 0x12c35c82c707fe 0xf843dd81571052 0x187c3a7871b0df2) (w 0x29745254447805e 0x187c3a7871b0c76 0x22dc4fc4461805e 0x20840f08b1d0176))) (q (q (w 0x147c5dc8c190fbe 0xd8420380451902 0x11845e9844707fe 0x20cc41287bb038a) (w 0x12c38d87510db2 0x55c41486b9058e 0xd0c30f874f0df2 0xffe41c83e1005e)) (q (w 0x1b5405980450e61 0x212223c04b011e 0x692042c04b0e62 0x242c3ef859702da) (w 0x2ec23584910b3a 0x111c0428045009e 0x1ae416383ff03d2 0x50c0ab88290096)))))) (q (q (q (q (w 0x1d3c38d86f907c2 0xbc41c83430c3e 0x1c8c1f088311836 0x20e41a1861f0e8e) (w 0xff46c5404f805e 0x303441d84e51056 0x108a027c839009e 0x7406d40858a3e)) (q (w 0x1a5c45b841102a6 0x1bf200ec1051a22 0xff42018b1b0dae 0x20cc412801d1056) (w 0x1d1c49d87510d4a 0x7442ab84710aa2 0x1d3c37c81790e36 0x20e402788230c3e))) (q (q (w 0x185c01e83e1005e 0x362c301401d9072 0x13c411801d07fa 0x35bc040834a803b) (w 0x184c30a883b105e 0x185c01e801d1b7a 0xbc3ef8bf9106e 0x40402788231072)) (q (w 0x2d6c602401d9072 0x744ae883d0bb2 0x2fe42a888370a1a 0x20e430f874f0e36) (w 0x13c41181d1005e 0x1d3c38d8a1a803b 0xbc02788230c3e 0x1acc5e986c681b7)))) (q (w 0x15bc01d82790436 0x36c289881b0ae6 0xf8441988250182 0x1b6400e883103a2) (w 0x1d1c39187510d4a 0x208c30f874f0e36 0x1dc02f009e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,314473343895699096476005621785),(10,16979533911),(12,6937396204247692443323926531211280),(13,1315106069726666765),(14,8523292070745146466329),(15,139102047010951),(19,67297846542059583611342566561849425926),(20,544988886594945056),(22,972885831676248197),(23,1376313),(27,1062975421308903557),(29,60150258176825453975953433),(30,1474612),(31,108210888628097959395442760),(33,104465886683271),(36,113260906135695),(37,126457260597391),(39,896322439993892889),(44,314473343895676560885011423257),(49,1961826287425753689298559800113078265787056847611368775702),(50,716156463324733575),(54,138550613057660),(58,7121199879318201933849),(60,9298122889584891101305),(63,125354795540508),(64,127008962437301),(66,1697926885017133087),(67,9445881515601102069975),(68,1612350795918532687),(72,56825896815999337094086789),(74,1860034479557697561),(76,13909308950172276285465),(84,8194885795656482901274490455908384),(85,7121289985950399856799),(86,138554572218480),(87,2150098845719558013830939430526982),(90,515044717463179285298995593348),(92,7674768869354546274446),(97,4219246330294658315468693994274948),(99,6936696433976968110220),(100,1148557008301383839),(103,968373436022988947),(110,110511187476613),(114,980554901272097694701622673440),(116,207264854622246),(123,8449347462419258081413),(124,10537312308),(126,4624924243205537179069950243037316),(128,14362673273),(131,96718751334929271772938265),(139,212945636025492529259076435972),(140,72543518985556547006005393),(143,8449455562004655816817),(155,1080982120351064196),(156,6715326495144419672197),(157,15301812311),(158,963870386419859607),(159,9445746381770468876345),(162,38387564200847578019405855),(163,38387453349227657217417241),(164,7464206540632990927853284533526534),(167,12819341489),(170,815235655328145541),(180,59485508672314747383504830901214847042),(181,15237582618668124790857),(183,75564874335441879278280851),(184,1157564208629350464),(186,99515802632216),(187,465521675725584822268471689356),(189,7181353014),(190,77078245336349749439611014),(192,84628017354219986402648089),(194,1657456611449118793),(195,124259512238227),(196,1139537163924217958),(198,15302197369),(199,103366241058963),(203,3579060206902842753046),(205,1040435979809628329),(206,15975740591099454357536),(208,131951194325124),(211,8449626711987857039533),(212,138551350992960),(216,67294621621598420094307310379951349766),(222,1008912431551160473),(239,9445881522745444327597),(241,93696437038099775996960815),(242,1031430430359216309),(246,972877035583119493),(252,1148557009375518913),(253,172884213875453066930966378404622432133164),(254,77077544414117043620905126),(255,11275280471),(262,99517413433477),(264,93702598165047054264614918),(265,1139533865389334624),(270,12617996332615759814681),(277,1148544910854865071),(278,5829873724570430832665),(279,633902378027315076080547979398),(280,594280739471172763566899650624),(281,15101182072),(282,1035941177416278183),(283,279808000370424893023302664236),(287,37781330205429911982964758),(290,2576128492272046993798201755557932),(292,67704494910301063121977368),(293,1139536064412590180),(294,12483674284),(296,792374714829082662683344633876),(298,7464206541842064321423802859110416),(299,52896666541324006669254792),(301,131956026753228),(302,5192923331761425220952177470046368),(303,76169411045732989051043988),(305,972865490711117959),(306,515044718533180521813973803150),(308,138552827387990),(311,4505237867623886680329483763480961906578292765),(313,84627500849890621204365319),(314,1148557007093506231),(315,1052364497245899770231645462575),(317,125359358943328),(318,96716463925156631978287136),(320,131957436178623),(322,3568500366793346693032449944603238202729480198),(324,9445872482559699771552),(328,328067928913083323183802698770208300539929),(329,131957436235919),(332,1139511323186667673),(334,7121127828872801714200),(339,21011394425127044662188534352744084008180944257049),(344,1139543212245393585),(345,130870906009264021897150496),(349,1040432131183157383),(350,8855513638850856026253),(351,3579060201954503548950),(356,1896049531741986838),(357,9335183005420965167254),(368,103366039601204),(375,480495817870419998504406201715880158822425),(377,8194885795656482901272291365355549),(379,1148550410023739551),(380,594283158466672309414565298359),(387,864791745917010068),(390,33853833920188962826453008),(394,255041944922882352690147565590),(396,7933045821429597331606),(398,11437256077716543168534),(400,9335083949869669720237),(401,138001394286764),(402,314470925711982431899725783072),(403,8264852992934283845665),(404,113809722351750),(405,2555846082063747991168796903096350),(409,792315780876008604275073998873),(410,1139516265350832153),(412,1134992872366907445),(413,3914977999496187675971710406951044),(414,1144014922813980820),(416,1711436585461194781),(417,12953387134),(419,12987264519496851505181),(420,103915996954781),(423,106115556941876),(424,106113879220276),(425,15101182120),(426,9408857406568660320428),(427,10367579129513874300953),(430,1139510222534189209),(440,59485184138905808337738996160338968620),(444,106115691372716),(445,84626873647067022546313224),(447,138550612819992),(450,16979918935),(455,12986944728737727979552),(461,1148541613930717359),(462,123709488029855),(464,59847953106111429574983815),(469,633902377990552206066352316566),(471,6678482549341814923397),(472,29319661219447290957447199),(476,31133418946813199999639584),(479,1491011),(480,67405584369311056089612424),(481,69520835587228885514117270),(482,108311694327940),(483,1135006621899997308),(484,7121204408210355814535),(485,1148557009375166637),(488,61147003104704680988952183158996320300),(495,140200551833772),(497,29319144643054282863706129),(500,13208364209364797939719),(501,1157564203730337856),(502,463918594066161671),(503,12027664488512367419398),(504,12986944728737795022865),(505,812187196989031197201966637124),(508,127008492937417),(509,981902929958609095),(514,31132533331943280693420039),(515,1035941177416278150),(523,38387564200849228427616281),(524,100617461989529),(526,15053020595190753755202),(528,6752301057431852613767),(530,138548666638360),(531,113809252466820),(533,13825802361),(534,131956496515229),(535,1148550409083945012),(536,106115557081140),(538,125906229543045),(542,2535581004224481941993117024755737),(545,139101174472756),(546,633902378470248625025047863484),(547,569512871704852527901645709457),(548,13209454080476232409120),(549,67132504438017907927222610865932206109),(550,7674638256168252850309),(551,314473344153930982315058782233),(553,869298644079050780),(557,7637744768020833730696),(563,69823804943402543954854023),(566,279803768023138999710949761049),(571,1139528366354800704),(576,886432171481282684980134993958),(577,1013429776953188487),(579,77380144799408473029337248),(582,123709958054086),(583,1148540514956050552),(585,12617996332615961337863),(586,72846082454832482526281868),(588,84628386370167902683971601),(589,1080987069898621072),(590,1026939475719528595),(593,118760410620051),(594,1148538315999994054),(595,9445872508949119877280),(596,314470925933356875430741934111),(603,125354929758238),(604,945851479941213921694813511790),(605,9408969986661927780404),(606,67102504287595721525436558),(607,232759024105024499357919133716),(608,9408852906269715611783),(609,122608969900183),(611,2150116177182228783602249391816713),(618,9445602263833949544608),(623,8301940149613870915732),(626,92367299223639),(628,623979815286680679502962737308),(631,314470925711982435748956061728),(634,21103644608692608973194863281422131204),(639,9445881522747994726607),(640,968378385771577497),(644,7969961817126437175348),(647,62644372528673859631477155598591795208),(650,4686017983607143129113),(656,16107044936),(657,125358687854678),(658,15302656096),(659,864791192133902361),(664,77078356133923174768615572),(665,77077322904563873509220500),(668,1013428127752904905),(673,140200686117036),(674,125357211459648),(675,1148524020133961863),(677,14362124374),(679,77380144848943670346965168),(681,8855337954478413062225),(684,16107995248),(685,633894821650777292973150888096),(687,15436906723),(689,16912416869),(690,1080932088410931287),(691,1697910391671627807),(694,3568273057008844520987282489614879135558271005),(696,4464364285010708185108),(699,138554371768492),(700,8191327264457341788307),(705,72544072572557683256926340),(713,968384432078749817),(714,824258248953766023),(715,106115691282591),(719,1153027619291390109),(720,9445818439364976574623),(721,105015844151461),(723,103366241173657),(726,972892981723078789),(727,13429788191944442740780),(731,7969961827575153287321),(733,572010482681241629),(734,7969961827575354613913),(735,1135039063399170220),(736,1135013217291935831),(739,963836846482661433),(740,1612350795918270511),(741,69122147955566191652788911287486849046),(743,1720444883556900943),(744,138551887863880),(745,125357748330568),(746,14093884491595690663998),(747,13503584176538181550126),(751,77380144848943670346776751),(755,9445881489757880590388),(756,972895731106570263),(757,58488181990140950046975194948603789316),(758,314470926228504788307146055712),(762,446468079699696563647250176208109058965570),(764,10330428900450345598981),(765,1148557009375207605),(767,138553499181212),(768,139101174472878),(771,77380587633869974691758132),(785,7895967656007152246870),(788,118210654806169),(790,1657386792661942317),(792,16107815069),(799,209530557990172604677963060854804173387077892601733138),(802,1961803823506102849459480448224586518935529353112981790726),(803,100616454529047),(804,1892405),(805,1139516821416157343),(818,16980508878),(823,1751936540138848260),(824,118761014583444),(825,986407080079646870),(826,38386973864497125548875801),(828,1751958533056086060),(829,1823994134176776196),(830,1842008532686258180),(831,18740379584583234373206036),(832,38387195238940657437827097),(833,262473514794756239832709087236),(834,3547445),(835,77380661420845722727334087),(837,13577312605488041173069),(838,1585329197751574560),(839,38386863053418398359158816),(840,279805582297442755326731616278),(841,12148048019),(842,3547409),(844,1026918033095172228),(845,193529012559904),(848,3449113),(849,3514649),(850,3547417),(852,3416349),(854,3547421),(855,3547423),(856,3252517),(858,7932964730244871258176),(861,1769972931565568044),(862,123709488226505),(863,1783483730447679532),(864,29319402856925724011577364),(865,1819512527466643500),(866,77380661434343326463181007),(867,14499618272979467206722),(868,14942340130748496445506),(871,3416373),(872,3449141),(873,1026900988382969977),(874,62870636653085369849487502),(876,3547447),(877,170982581846078),(878,139100905971886),(883,3547457),(884,11275575417),(885,7969961819875954598036),(886,7748690119768194955010960534372418),(887,3318087),(888,4685981958111478079561),(891,3449161),(892,3514697),(893,127003392000132),(894,92368775725188),(895,14610298737421724516418),(896,8523409190731657134287),(897,8855504620655411175605),(898,77380661294707545067479190),(899,227055460081686),(900,38387564200849227957657625),(903,8486470657789723353222),(904,11275575420),(909,3514721),(910,1753256),(912,38387564200849228897583136),(913,3383655),(914,3449191),(915,3481959),(919,572010485298741280),(920,1035942826683719814),(922,4464548950739855573017),(923,103366039478324),(925,1724940787072729168),(926,12101528030949210136644),(927,3481969),(930,963850593599782998),(933,1148518522441531542),(939,3416445),(940,80273342496888),(941,38387453493357689371549721),(942,77077876509567861988524222),(950,1585320400047841297),(955,657604719426961424),(959,29319661138377549862395929),(974,548888),(975,684627416702812184),(982,1148518522240204950),(993,96717644530288698296041501),(994,8412530547011919970441),(998,140202833797270),(1000,96718234826097957221376017),(1001,9445872482560169468049),(1006,7121289985950399848601),(1011,1616862092596879415),(1012,711649014467035166),(1025,93696215424967663081955350),(1028,1008886589873487968),(1030,4685909891719199383577),(1033,96718751334932021088878623),(1034,4685896367175817945110),(1037,1396151622303997977),(1038,11806208974138932191257),(1050,9408979020803646857375),(1058,119860593524856),(1062,12987016787982039621649),(1072,824242854582845560),(1079,1148550411030372524),(1084,99517749117085),(1092,1153027619626934417),(1099,569519521424225367597751271558),(1100,9408979020801700782261),(1101,631418941461512557183219908808),(1103,972895730300788883),(1104,972887482822893715),(1108,8191322758108935544991),(1109,116011228913830),(1112,7969961829224622055559),(1115,14647043593583743614985),(1122,9445881505702342967468),(1130,4464548958985722765337),(1131,122060220711065),(1139,106115355779241),(1146,572017632325394461),(1147,515044718680813029445344657553),(1152,1148557008570015937),(1162,7969930299079226622085),(1163,1148557009375387855),(1164,54709649410832983379918876),(1173,1540287703718486089),(1174,2892057),(1175,104465887043734),(1176,846776247090651269),(1177,12986944724889504325663),(1179,12618009843414641926169),(1181,3383639),(1182,3383607),(1186,1720444884228038718),(1187,11437260579116945711126),(1189,824258248953725061),(1190,140202162249881),(1191,3383679),(1192,689133764974657566),(1194,819742002123833431),(1196,981885336094474395),(1197,9297884160865784561694),(1199,7969862721992052097160),(1200,119307280253000),(1201,119305065267224),(1202,725145517147291678),(1203,118209782268051),(1204,9998612718994336612418),(1205,11474383773936447397913),(1208,972892978501722245),(1209,240188780329896536974230421536),(1210,1157494381789249600),(1211,3800421130838347137049),(1212,1148518521434792086),(1213,1148518522240098454),(1216,226505905537056),(1218,436900846740488224),(1219,176478126473248),(1220,1720444884026400823),(1222,1153061709319864508),(1223,8191327264457543114887),(1226,1860056471401144375),(1229,19647258430258387018293270),(1231,84122639171612),(1237,84122639728692),(1238,1153060608666992819),(1243,103366241001619),(1244,12617949331),(1246,968384434159108228),(1247,9408654724793481027741),(1248,9445881489758954447001),(1250,9445881505702342811801),(1251,14942159953224739758086),(1252,103366375415956),(1255,1148557009174143198),(1257,9408979020801700700329),(1258,4464404833902378024992),(1260,314470925933212750347128668192),(1261,3579060207452061687830),(1262,34155733495849772466307094),(1263,4685909891720205828118),(1264,9445872482559699689625),(1270,711652310518341665),(1271,15200626076827186176032),(1273,2892105),(1274,3579028678406714949640),(1275,1153061709319880926),(1278,119860593524904),(1280,138553766936697),(1281,100617461989524),(1290,125356540370998),(1292,29319919406308679548862496),(1294,1585329197751541792),(1297,10330856755609555116040),(1301,103366375415972),(1304,3579028678406580731912),(1305,1080956276055875657),(1306,1031423831812808851),(1308,34156213124710336557350944),(1309,140200551743647),(1311,99517749108884),(1312,900799097895395409),(1315,864776896871931929),(1316,255041944922841821393214185492),(1318,633902378470167539337812926622),(1322,226505905651744),(1323,9408965508355497320607),(1324,29319919505397767626555414),(1327,137454121574547),(1328,100615985537171),(1332,29319402897474615412916256),(1334,96718234826099057001496593),(1335,72845455238512379174199438),(1337,118761685811348),(1338,1126024166086426771),(1341,1139510223205376148),(1342,12101573059248230899720),(1343,72845455265533977341075592),(1344,1720444884228038750),(1346,963857191877664901),(1347,20856405592772658254225414),(1349,1612345295138857007),(1350,968374535333118072),(1353,569502895410257326027397734422),(1355,896316943107244164),(1356,62569327548887949571621000),(1360,69520245214845787398537369),(1361,7748727289405614060789395989651518),(1363,14647012062339038109700),(1364,9408965504507206557855),(1365,16913301625),(1366,725163654659670032),(1369,819738703185846329),(1371,1148524020133937318),(1372,123709958054038),(1373,9445872513900143747260),(1375,972892981387763865),(1376,124807187701924),(1377,12101573059248096681992),(1378,124806717800596),(1381,13208364209365737611302),(1385,118761685827734),(1387,100617462079638),(1389,963870386419851397),(1390,13577375657532561612848),(1394,572004985794191382),(1395,77076068480927015890034836),(1396,326710787595978910934708934924408722735250),(1398,6494006103054195196039),(1402,20856405592772658119983110),(1403,1031427681043259561),(1404,1148518522441425049),(1405,9445818439364506919072),(1406,105015642783903),(1409,12987016787980630630425),(1410,125908511432852),(1413,12101573072442572177416),(1415,1153061709319749822),(1416,119305065381912),(1417,1720444883154198590),(1422,11437260579666835742739),(1424,968380035039117471),(1426,1585336894333083680),(1427,139653278580857),(1429,131957302001836),(1431,71335072983965762309210276),(1432,69825498456095),(1434,65289669037080275546341511),(1435,9408812373322977894601),(1436,16980230264),(1437,9445881522746316783736),(1438,1148557007630442616),(1439,109413554888838),(1440,1612358493171146822),(1444,1148557008100139198),(1445,6383334645262242160775),(1449,968361341193584760),(1450,210015244132399),(1451,1148557009039663292),(1455,1139542110049312935),(1456,9298127387684947132540),(1457,11437233557518913232918),(1458,8228216236355917185054),(1461,1139516820879220900),(1465,4464364285010708168712),(1466,96718751605150747711701024),(1468,108312969494662),(1469,12101501001654058819601),(1470,12987016787982039916561),(1471,631425591586592153365460287678),(1474,3088713),(1476,8191322758106854899847),(1478,7969808679346279424133),(1479,76170591758970140002320532),(1481,1013416029299310728),(1484,1148557009375109293),(1488,7969961829224622252167),(1489,122060220711062),(1490,1860020734723022870),(1491,8781690634858913194150),(1493,6678405983748827086872),(1494,8412688190593211465860),(1495,648584323548848157),(1496,9445872508951535780027),(1498,1040432131384615062),(1499,122408425186410819356295234),(1501,8228216240753963761694),(1503,8855446076609772716231),(1504,138000857333908),(1508,99515802632220),(1510,12618036868861838041110),(1512,19647332235249631732432918),(1513,1585320400316342304),(1514,118210990350469),(1515,15237582597774652137494),(1516,38386973832963681350451225),(1518,77380661420845722727334094),(1519,77380661434356521609445582),(1520,65289669010057028514799751),(1522,4685981958111478136864),(1527,1144037465621381278),(1528,11437445232199427612719),(1530,1153061709319626942),(1532,36574175444392491285413913),(1535,12986944728737324933137),(1536,18610672720312785016853349397329739785),(1539,15100870777),(1541,9335065917328211574932),(1543,6494042136800291659911),(1544,100617462005910),(1545,1720444884026351671),(1546,1589832798251614288),(1550,1477255999223545924),(1552,16979918876),(1554,3800466180030908145696),(1556,4685981958111276548134),(1558,36574175444404036694376480),(1560,15301845112),(1561,1860043277261791305),(1563,13577312604388260847633),(1564,508966138030858257),(1565,227054990180374),(1566,16912416821),(1567,279805582297411222430007156758),(1571,14093884491596093440062),(1572,4169459609949052469280),(1573,16913301624),(1575,1031424932129906845),(1576,1031423832416821381),(1577,972895730301067399),(1578,436899197472735254),(1579,15301804085),(1580,1148540514217484408),(1582,1585320400517308441),(1583,887312492832915590),(1587,36573585004459797074280465),(1589,8264965591174996852832),(1590,4464503917491958243353),(1591,1031427680908943508),(1593,1148524020133838998),(1596,8191322758109539254407),(1598,9445881516149314142367),(1602,972895731106570390),(1603,38386973864488878741905433),(1605,6235715653377287422097),(1606,118761350340756),(1607,9408879927867479834831),(1611,999917878962176135),(1612,8191327264457945718919),(1613,8191327264457945768071),(1614,8523395679382683246727),(1617,1040432131183288470),(1618,1720444884227702831),(1621,99517749035161),(1625,138553498476640),(1628,77380144857966262831538351),(1631,13577312605486161862673),(1633,999919528296767623),(1634,2695489),(1635,1396198901773959223),(1637,1031424932129874068),(1639,1008926177124515936),(1640,8302007711304795758740),(1641,13209192871696032776198),(1642,711647912471830561),(1646,12986944728737324982289),(1649,5866753748655930482824),(1650,824246153117728888),(1651,711634718332035101),(1652,572010484828733462),(1655,869295345343258793),(1656,1585336894332600351),(1657,125354527105048),(1658,968374537145360519),(1659,15302066200),(1660,7969916788280345002120),(1661,7969939308477706453125),(1662,122060220588185),(1664,869298644213735593),(1665,1153061709319610556),(1666,72846082459332233862955144),(1668,116010624778388),(1671,716156463525953656),(1675,815247201072816281),(1678,34155954870289456265691158),(1684,1148555357825917087),(1685,1697926886091186270),(1688,1540282755446136851),(1690,118207768846472),(1691,1396207697464320022),(1692,9297983259302731743356),(1693,176480139853886),(1695,13577312605487772336145),(1700,1076487318427615404),(1705,67704531911908040614010953),(1707,869295345343234214),(1710,1540287703248461831),(1711,96717644530288698027540505),(1714,9445881516149313994911),(1715,77380661434336727245512824),(1716,8264843959344669401113),(1717,111225861386499596363489328),(1718,100617462030469),(1719,9408979020803177095327),(1723,84627205701971148200394772),(1724,702645111263600673),(1727,15089945617330784911409),(1733,16980230312),(1736,16979525728),(1738,67103020796430335752716433),(1739,1139536614974398628),(1741,139102852333688),(1743,139103254085660),(1746,8194885799887981708993058270806048),(1748,14905446628856040898589),(1752,15237582615368918556697),(1753,16979525660),(1756,105556941905945),(1764,16979329052),(1769,80273342496821),(1770,900799098364567561),(1773,864796144030818462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b24195863d04dd 0x11242728c2117a6 0xf8441988250ade 0x1d1c39187510dce) (w 0x208c30f874f0e36 0x155a060c83b005e 0x187c3a7871b081a 0x13c41181d1005e)) (q (w 0x164153882081b7 0x20dc6b78d8b107a 0x104c0a8847901fe 0x741f0883301b6) (w 0xf441587df0df2 0xec27287bb0c2e 0x1a943a787111076 0x744017861f0ea2))) (q (q (w 0x30206dc04f1046 0x28cc6b7883d0a22 0x185c01e80db081e 0x1be400e883103a2) (w 0x13c411861f0e9e 0xec3ef83e1005e 0x1544272882b1076 0x187c3a7871b03a2)) (q (w 0x184c017804f1046 0x33ec44f86fc803b 0x33e201dc49f191a 0x2b4c1e9803b0082) (w 0x127c2688b3713fa 0x1454241882c809f 0x1f7c41087950836 0x22c45d081270082)))) (q (q (q (w 0x841e089fc8183 0x227c06086fd0076 0x2b4c24f84c514e6 0x12c42c9403b89a2) (w 0x127c26284e30076 0x13a01dc83d09a2 0xee268803b094a 0xea027c94f1311)) (q (w 0xee080842b07ea 0x3062ee8cb90c9d 0xf206dc0eb0079 0x14d444d40eb925e) (w 0xb4401e41018852 0x17345aa85f6820b 0x1b9c6b583a682af 0x5b63a6873f0ea2))) (q (q (w 0x9420d2c0151225 0x20e20f4c1c301ae 0xd6401e421b8b1a 0x806100803c84a3) (w 0xf2137c2d905ad 0xb8c01e427985be 0x836106803c854f 0xf2163c3450079)) (q (w 0x3cc01e42d1869a 0xb5e172803c81e7 0xf216fc2e70079 0x3d401e42e39262) (w 0x38e071803c81eb 0xf206fc0df0079 0x3bc01e40e781ce 0x3ee07d803c81df))))) (q (q (q (q (w 0xf2103c2070079 0xb7401e42cd859a 0xb3e167803c85bb 0xf2104c2090079) (w 0xd6c01e420f841e 0xb9e515803c85cb 0xf2195c3490079 0x2bec01e43459406)) (q (w 0xd2e57c803c8693 0xf21a6cabf0079 0x28fc01e43598c52 0x97e12f803c86b7) (w 0xf21e0c6dd0079 0x2b5c01e43f58e96 0x1036560803c87ff 0xf2209cac50079))) (q (q (w 0x1f1401e44239296 0x11865b5803c8857 0xf2231cb990079 0x127401e44839392) (w 0x114e229803c8923 0xf224ecb5f0079 0x2f2401e44a590f2 0x15362fd803c89cb)) (q (w 0xf22aec8890079 0x313c01e45739132 0x1666637803c8b27 0xf22cecc5f0079) (w 0x314401e40cf819e 0x1776655803c8b9b 0xf22fdcbd50079 0x28d401e46039996)))) (q (q (q (w 0x6f60de803c8c53 0xf231ecb8d0079 0x2cfc01e46439142 0x19de6b6803c8c9f) (w 0xf2165c2cb0079 0x14cc01e42998532 0x1a5e608803c8a67 0xf219ec33d0079)) (q (w 0x20d401e46b3949a 0x1b2e680803c8d73 0xf236bcbab0079 0x26fc01e46dd976a) (w 0x1c464db803c8dfb 0xf239ccaf70079 0x2b9c01e47419816 0x1d2e48c803c8e93))) (q (q (w 0xf23a9c9d30079 0xd7401e47559a2e 0x169e2d3803c86bb 0xf23b7cb2f0079) (w 0x66c01e477194f6 0xde01b803c8337 0xf21d7c3af0079 0x1c0c01e413f827e)) (q (w 0x16562ca803c8e07 0xf2251c4a30079 0xb6407e47799372 0xb662a3803c81fb) (w 0xf20f2c1e50079 0x69c01e4307860e 0x5d60ba803c834f 0xf208fc11f0079)))))) (q (q (q (q (q (w 0xc8401e4435886a 0x206040803c8643 0xf2036c06d0079 0x342401e45479782) (w 0x7b60f6803c8f03 0xf220cc4190079 0x1e401e437f86fe 0x63e0c7803c80f3)) (q (w 0xf20aac1550079 0x14c401e43c7878e 0x46608c803c8a63 0x248a01ec6930079) (w 0xdea349c8db12aa 0x13e4490437b80be 0x189c16786108f07 0x5ce27381728f0b))) (q (q (w 0x15a2273c8f70861 0xf6416e87878882 0x138c21c884485bb 0x15c19982848f27) (w 0x1c7c37386a502a2 0xcce18781cb1606 0x1e5e24f84d1166d 0x1d72199c10f0665)) (q (w 0x30dc00c47b98bc2 0x1ee4482873d086e 0x243c2b68ba506c2 0x246c23c839f115e) (w 0x72c0cb8c551276 0x34a43b8401991d6 0xc2401780f30c42 0x1c4c59c85410032)))) (q (q (q (w 0x1c5c37b871f0dce 0x11e42ab87190e7e 0x22bc48d83330f62 0x72c6748923121e) (w 0x2f84569401991d6 0x10de30983c68667 0x13ac24f853904b5 0x163c1a9453989ee)) (q (w 0x19521a9c5390d7a 0x19321d6c64d075a 0x21d229cc6250a6a 0x23b43fe88dd073a) (w 0x4d430b80ea8a83 0x13e446787ef10ce 0x185c03c45418a82 0x542e0888e8d7b))) (q (q (w 0xdb41bb83730a82 0x6d4678436d86c2 0x77e32d81de86e7 0x2f421bbc663094d) (w 0x2edc2a84541866e 0x6f43118b928b83 0x21fc41580f30c52 0x129c32585a08ee3)) (q (w 0x6fc5e844a78cc6 0x56426d80ff119e 0xcbc311836902c6 0x180c2cc862910ca) (w 0x236c3b885c701e6 0x319c46745a19056 0x192e46d85c709b6 0x162c13386370b7d))))) (q (q (q (q (w 0x104c15382dd006e 0x303c1e040378412 0x184c32588dd052e 0x1d14645815f0ef6) (w 0xcbc311803712a2 0x20ac10485990c52 0x1dc407988db0fda 0xcbc1b489d4806f)) (q (w 0x3cc301859910ca 0x6bc46d87710b8e 0xde41580370b42 0x185c46c875304d1) (w 0x9a646d882b10fe 0xb7624f858d0e39 0x2cd22ccc4390a15 0x185c1a645a1890a))) (q (q (w 0x20e41ea82dd09ba 0x84c65942dd8b1a 0xf5608286108427 0x16822dfc4fb0fad) (w 0x28405c406980d2 0x78421884e7055e 0xabe59c8c3c8173 0x3aa273c4f91879)) (q (w 0x39c0d045a1826e 0x188e2c48b050bf6 0x1992314c50318b1 0xe433e427584ea) (w 0x18de10782d68073 0x2dea1f8c47b07e1 0x932325c61f170a 0xa4107846b0bbe)))) (q (q (q (w 0x1814304876f1b16 0x16c41588abb1762 0x20b4017883707d6 0x20ec221839f180e) (w 0x1d43dd420f8c26 0x1d6603882d0dd2 0x63403a8617041d 0x20b437487bb038a)) (q (w 0x245c6c54075980e 0x6345fc8836831b 0x20ec0ff882b005e 0x301c41688290c26) (w 0x2082107c0751046 0x16400e850d1152 0x20cc2278c2d0fbe 0x362a00ec1c5005e))) (q (q (w 0x21441087df0522 0x7441b861f00b2 0x1d4411820f107a 0x20ac24f802f1066) (w 0x20a4309883b03fe 0x1ba43dd8c07105a 0x127c6428d8a803b 0x48c26986131076)) (q (w 0xbc30f80850fbe 0x743ca8c07105a 0x208203ac1ff1056 0x1434289856d19fa) (w 0x20dc3ef8c2d0a3a 0x1d441e818d129a 0x1d3c373871b17a6 0xbc419861f0ea2))))))) (q (q (q (q (q (q (w 0x20ec0ff882b104a 0x743ca88290c26 0x1eec603882d0396 0x14f41a340758dd2) (w 0xf8460e40858a1a 0x48c0ee85b702b6 0x29cc1e683730fbe 0x362c0428c990652)) (q (w 0x208c37c871b0686 0x134c30f80750e9e 0x1ba43dd801d0f2a 0x301c416802f1052) (w 0x184c41d81ff1056 0x13c41fd401d8076 0xda408985408077 0x7600e883880eb))) (q (q (w 0x204a042c6ed07dd 0x55a0adc36f1a76 0x1d3439f8747129e 0x63613e89d482af) (w 0x14a0ffc36b0f85 0x1c09c40a7814e 0x4e6154801c800f 0x83e4648bcd11b5)) (q (w 0x234213ec20705bd 0x40c01342918a96 0xc240d980748207 0xaa64ca86de80eb) (w 0x72158cc8b0039 0x64051848b14de 0x1f5c0ed84f91672 0x48443980ff0a0e)))) (q (q (q (w 0xd0e03e83848033 0x19fa1a3cb2b0c71 0xdbe0dc810906ea 0x7403980670eb1) (w 0x48c00c88da86e7 0x1e7c1658a748033 0xb9c39b855f0402 0x33d465183c10e72)) (q (w 0x334a165c3ff059a 0x5421243858d6e 0x1d2417f43eb8f46 0x180c67943ef859a) (w 0xbc3cd8ab3062e 0x5d467a83ea8a27 0xbc18b82cd0a26 0x72017c79b1566))) (q (q (w 0x81400e419b8336 0x860108a72840b 0x72289c6130f61 0x1b7400e451d8b16) (w 0x152e39c801c8a83 0x72113c2270039 0x5c01c45858b0a 0x155a00bc415081e)) (q (w 0xe6201cc47f0392 0x1f400e43998bc6 0x135c57288da881f 0x17455380e4882b) (w 0x1c6c0a9814d17a6 0xcbc236447f8d46 0x135e39d864088db 0x171417ac6db05e9))))) (q (q (q (q (w 0x171402786de8b63 0x163e2c7801c809f 0x722dbc1db1b29 0xdc14841bd837a) (w 0xb1c0b980ce8bbf 0xd642ce83c5069e 0x33e07984d30dd6 0x57c0b9c04515a5)) (q (w 0xb1e26980f3024e 0x33c4b88b930379 0x3cc269849f058e 0x81c00e40cf8bbe) (w 0xf162a68530840f 0x722a6c61300d9 0x1ac00e45df8402 0x8a6114801c8c07))) (q (q (w 0x1106221844116ad 0xb82104c2090039 0x41415346058c1a 0x29042a9463981be) (w 0xb1e16385088aa7 0x1d62035c06b0341 0xcb2320c11d024e 0x8f400e432d859e)) (q (w 0x88e111801c847b 0x6f233ec60905c1 0x177c2a145338a66 0x12d430986928cff) (w 0x1b42998483019e 0x120e0de81ef0e82 0x684473810502dd 0x9f41e485970fba)))) (q (q (q (w 0x120c16f867d0402 0x16ec3eb416f803a 0xf2643987fb04fb 0x199c26a82cf05c1) (w 0xb7c0b781bd03de 0x7bc26f801c82df 0x190c0f6806a8907 0x120c3338b9309b6)) (q (w 0x190c0a0406b803a 0xeec2cb80cf096a 0x98c0b1815d0476 0x7403581ef05a2) (w 0x6f426d816f0906 0x33e365801c80d7 0x5bc2188cef0039 0x1ae079806b059a))) (q (q (w 0x185c03541418c36 0x50459c892082df 0x5060938ad308ba 0x1ac0a08c99055d) (w 0x140c00f414182de 0x14f429b8cce803f 0xee281803a82df 0xcaa0dec36d1949)) (q (w 0x8ee16682ff043e 0x1fa404580710165 0xbfc092811b0516 0xcac1ef823b1542) (w 0x36c170835b060e 0xba41a5874b0ed6 0x2ca145c63b059a 0x28410f82830856)))))) (q (q (q (q (q (w 0x8342e6808b0dfa 0x4c409586d70f3e 0xe54166897b05fe 0xa2c4f687671af2) (w 0x6bc0e581bf03a6 0x19dc00e428b873e 0x324289837e855f 0x5da064c28b0f4a)) (q (w 0x90c128808f018e 0x1e7c065832c818f 0x31c171867d049a 0xfbc075823b043e) (w 0x31e3c786d70e92 0xf7c15b82010841 0x31c112806705fe 0x6cc0dd8767003a))) (q (q (w 0x6bc16680c90f22 0xb3410085dc818f 0x1edc1d787e88193 0xb140248d048197) (w 0x1f40d08809084e 0x1f607784228093 0xfd417f811b0092 0xa2c16680c907be)) (q (w 0x12606385950696 0x3263bb81bb0fd1 0x37e08d80df060d 0xd2c1cf807d0192) (w 0x7406380490b2a 0x49427d80108093 0x58c03ec1550236 0xe5407540c7933e)))) (q (q (q (w 0x1240e181b70f6e 0x83407187e88193 0xc0c1fa8749044a 0x32400e80eb12f6) (w 0x32602481b7059a 0x3e4252821f07dd 0x420aac2cd003a 0x1edc098812b055e)) (q (w 0x6dc0e180c902aa 0xe540cd40498092 0x8ac25240c98092 0x1e420aac049059a) (w 0x1e3a0bbc1c30366 0x31a0bbc177045a 0x5dc0d781b309b6 0x18f2063c0c902aa))) (q (q (w 0x1fa40e3876b09b6 0x31c0bb81af0e96 0x5540bb82bb0236 0x12431d82cd05d2) (w 0x6dc3d240c78192 0x1eda064c9ed0fde 0x1f2a0cdc1cb037e 0xd2c0cd82490366)) (q (w 0x31c31d82e90286 0x35a43d2420182aa 0x554100822b9af2 0x1260248541018e) (w 0x1fa40e380710ed5 0x1c43b440c78f6e 0x31c0d981bb0022 0x57413181630236))))) (q (q (q (q (w 0x1c626d80f3035e 0x1c407984db19a1 0x36c1cf830680e3 0x572063c0710242) (w 0x6bc03880db09b6 0x1f6038817900fa 0x55603882990a99 0x5543fd84151245)) (q (w 0x1f40ac816301fe 0x6bc03880db018e 0x6fc3f440718092 0x3354193407d9012) (w 0x6fc211882c818f 0x49408d807d01de 0x1f7a03ec0710242 0x1f43f781cb0196))) (q (q (w 0x484092811b018e 0x36c183407d80e2 0x71c158877c8197 0xe7c03e80cb0f96) (w 0x33d400e40cb80e2 0x1fbc07980ca82ab 0x72c4cf40cb80e2 0x12403e80cb067a)) (q (w 0x36c20781588197 0x6cc0df80c70f96 0x1c403e80cb0322 0x13ec0644071835e) (w 0x1ff203ec0710322 0xb340aa40c78a0e 0x1f430980c68197 0x2bf45a5801c80fb)))) (q (q (q (w 0xe4411d801c818f 0xb3407c84a505c2 0x7443be407d80fa 0x74c3d240db8ece) (w 0x168c5764155839a 0xcac047880905ce 0x2bf41c580f501c6 0x3ac19e830307fe)) (q (w 0x1a641734191859a 0x164c0478b4b15da 0x2bf407a86d70656 0x3ac19e830307fe) (w 0x6bc166819103a2 0x36c06481790092 0xbfa0c8c07102aa 0x2bf4195802304ae))) (q (q (w 0xd6c17082a70116 0xb3436b879f0047 0x3d401141b382f2 0x4ac0d981d118d6) (w 0x55406d81910262 0x1c40d782cd0192 0x1254244842c8047 0x3394050808b089a)) (q (w 0xb341c882ff0506 0x22c16684a48117 0x1fec0db87b08117 0x1f403881af0116) (w 0x108c00e40238046 0x4ac36b879f0117 0x1d9c0dd87910262 0x646011817900e2)))))))) (q (q (q (q (q (q (q (w 0x8c0c881cd0f11 0x89400e402380fa 0x3d407187770323 0xb340e6833d0606) (w 0x1b5a071c0230092 0x6ce19e83030322 0x1c402482cd01c6 0x6ca071c02302f2)) (q (w 0x5e40388049059a 0x1c443ac40498046 0xe4457e832b041a 0x31c07541b381d6) (w 0x1240db87fb0366 0x8e03e802301c6 0x1263eb81c30f61 0x4c416681910605))) (q (q (w 0x1f6038802302ee 0x3ac09586770021 0x1f40388177003a 0x1f22008c0230386) (w 0x177c17340c7802a 0x31c272825e81c7 0xb340e18011073a 0x8c1158177073e)) (q (w 0x1e52008c07d00e2 0x4d4309837f0596 0x8c0bb801107d6 0x1c4011804900e2) (w 0x8e2c586d28023 0x96a038c01510c9 0x2fe203ec5350a76 0x8c00e40eb9566)))) (q (q (q (w 0xa72011c1a10eb2 0x13642de417780d6 0x6de29e8c9a8367 0x5ba0ddc4570f25) (w 0x55406d416f8a5e 0x55626e85ac81b7 0xcea0e6c2cd1aad 0xd3c05c4201851e)) (q (w 0xd6c191867c8173 0xad400e420d8c12 0x8b615b801c844b 0x7211dc2b90039) (w 0xb0400e42038406 0x926161801c8487 0x7212bc5810039 0x161c00e425f8b1a))) (q (q (w 0xa0e162801c84c7 0x72145c2ad0039 0x20c00e428f8556 0x1de03b801c8107) (w 0x72039c0730039 0x1bc00e406780ce 0x87e10f801c80df 0x72110c2210039)) (q (w 0x1ec00e420b8416 0x7611c801c80f7 0x169a11cc53f1745 0x2d541864299859a) (w 0x14e04f8052853b 0x1d7204fc1910045 0x242155c3970bc6 0x66451d819f04a2))))) (q (q (q (q (w 0x147c643409181ea 0x8ec145824c81eb 0x236c1f2821c833f 0x89c55b421d9192) (w 0x1e246ea8a7c8477 0xf9404a428b9192 0xa2c66287d0812b 0x64417f42ad8f12)) (q (w 0xac603b8162855f 0x2a8a15ac0150f65 0xc1418183610c1a 0x24ec113870701fe) (w 0x80c11e42b7929e 0xaee275825a8573 0x127c5698c850785 0x49408d80228583))) (q (q (w 0xb0609482c08237 0xb0e18b80f302bd 0x7da162c2070831 0x5760af815d081e) (w 0x496092819118e5 0x29ca165c3830b41 0x42417a42e387ba 0x120217ac31306ea)) (q (w 0x2a0425c850d042a 0xc362e28723129e 0xc5e265804b0355 0xa9a191c3dd06b1) (w 0x81c16f43278412 0x94010432d81de 0x9602081728043 0x5ce2488105064d)))) (q (q (q (w 0xb4c182821f0499 0x1d62193c7ad07be 0x25ec4bc82d50322 0xd2e10484188677) (w 0x84a1b6c2090689 0xae2109c8eb096a 0xd54011822500ee 0x89c306860f05aa)) (q (w 0x5f215cc23b024a 0x182430681fd04c6 0x4941138241048e 0x4961c182b90476) (w 0x1dc00e86390045 0x39c011401d8c06 0x8ee22a854e82fb 0xbfa120c24913c1))) (q (q (w 0xe0c16682d9045e 0xf0421c80c0845f 0x30631085b31a06 0xb44123c5df04f1) (w 0x14ec1d6886f0c12 0xb7a15cc42f0bb6 0x8f21c5c3b50cfe 0x181c11084ad004a)) (q (w 0x3ec30482cf0046 0x110c0c782df04f2 0x183c12343918492 0x110c5fa86c50a86) (w 0xe7627f8664848f 0x24006800f0045 0x13fc27e84ed0013 0x14b42608896801b)))))) (q (q (q (q (q (w 0x7c60f885e6801f 0x156c1cd820d0759 0x3c260845f0c9e 0x14b424f84cf091a) (w 0x194c22f800e841b 0x14b424f84cf091a 0x7be0f783bc8737 0xaee3278c8d0575)) (q (w 0x13ac1d6c4f70011 0x2ca1d7c4cf090e 0x17dc14b80bb057a 0x374a15ec5c30526) (w 0x27a1ddc60300ee 0x37c183869701de 0x644033823c813f 0x3be0c288c281bf))) (q (q (w 0x233a071c2e501c5 0x4a404f41858426 0xe5409a83aa813f 0xc6c01743ab8a7e) (w 0xfae6bf841c8787 0xfbe11e82090b21 0xfd61b481091005 0x1e6220ac0730d69)) (q (w 0x2220cc1d10022 0x91e32d8441048e 0xecc11281390df9 0x8ba1d9c38903b2) (w 0x13e43d9422f819e 0x16e02d8ac2883b 0x34fa117c65f045d 0x87c1e044218546)))) (q (q (q (w 0xf7c09b82ff0e6e 0x108e16680e30f5a 0x10ae37f85ab0c5d 0x8f2216c3110ad9) (w 0x200a17ec2fd029e 0x43c6ae828506ce 0x1ff40dc87b2885f 0x111632d84448873)) (q (w 0xd3c1d9444d8886 0x11560e2868c8767 0x116c135843b092d 0x23e116808f017a) (w 0x22006c6590019 0x245c32b80c10a72 0x19c09983a0817b 0x492060c4030452))) (q (q (w 0x4961c182270a02 0xe5c050828f0529 0xa12050c5e30446 0xf42135c6bf154e) (w 0x3246164237846e 0x2d940dc879a852b 0x2dfc1cc864c8743 0x18da1ccc609059e)) (q (w 0x1ac3cc425184a2 0x1ac3d343d190ba 0x18d416344039106 0x185c163c4d301e6) (w 0x184c1bf443b8cda 0x10fc12d86c508af 0x50c24f861706b2 0x10ee21d84d30202))))) (q (q (q (q (w 0x140c03e803b11ad 0x10ec16e8aab08b7 0x11760998c788877 0x217443180eb0f31) (w 0x120621d887110ce 0x8aa241c4790051 0x1ebc24184878a0e 0x288c5d144898786)) (q (w 0x15bc205c3e10816 0xd8432a85c30052 0x1d1c39186a50c42 0x187c3a8890303a2) (w 0x125e02f8c00892b 0x2dcc20880af15e9 0x43426683e1092e 0x634545880301fe))) (q (q (w 0x125458e87351abe 0x12240e88bf91206 0x120430b83bf093e 0x1d4436c86e70cda) (w 0x1d3c37c87470e46 0x187c3a6873f01de 0xfa057c43b0786 0x112c377802908de)) (q (w 0x19542e185070f8e 0x1c8c25a836106ce 0x231c31081d10e8e 0x1b9c3a6873f01de) (w 0x15ba01fc61f0ea2 0xf84014818d8be2 0x357c40180ff099a 0x23043d081d1007e)))) (q (q (q (w 0x120424f80af118e 0x1d4436c86e70cda 0xf0c30f87470e46 0x206c3fc40af8876) (w 0xfd43d0446f8f5e 0x155423784791776 0x2bc286853f0192 0x1d4436c84810c76)) (q (w 0xf0c30f874f0e36 0x9ac3e540af8876 0x19542e185070c5a 0x18841b0836306ce) (w 0x9ae29f88e911ca 0x19ec14d844b1b3d 0x1741358b1d074e 0x1b9c24f850f00ae))) (q (q (w 0x1cfc3a886a50db2 0x14fc47488e50e9a 0x1f2c178828484d7 0x170c28383e90aea) (w 0x18841b083670caa 0xbc629f88e911ca 0x102c178818d074d 0x1d1c39186a504d6)) (q (w 0x206c3f7853f11d2 0x187c3a886e70db2 0x22f43d28487031b 0xefc1e180af11c6) (w 0x2be33684810876 0x22044458a1d10f9 0x149c30f874f0e36 0x10ec057826b8f36))))))) (q (q (q (q (q (q (w 0x2bc440879b066a 0x120a057c43b0cda 0x1ebc1e185071af2 0x8b436a42f18876) (w 0x193405184591476 0x68219acbdd0ca2 0x10921d3c06700e6 0x3aa178c43b05e2)) (q (w 0x36a2075c2f10876 0x357c1f480271516 0x170c3ea8b1d0e6a 0x2c3c4fb850706c2) (w 0x1d4435286d90dce 0x74430f87470e46 0x21c4237853f015a 0xefc17880eb1206))) (q (q (w 0x3bc3a886d9015e 0xf0c30f874d0e7e 0x3fc40140eb8876 0x27dc01f845f1746) (w 0x206c5dd88c117be 0x187c3a886d910c6 0x3ac3d085d10c76 0xfe21d83c3015e)) (q (w 0x238c1df818d1965 0xf0c3d28867117a 0x23a075c03f0876 0xe5c51d832b0bbe) (w 0xcd43108cb2811f 0x3ac0d7822b01b6 0x1e9440d87ef0a7e 0x1d4436c803f10ce)))) (q (q (q (w 0x2bc21d83c30c3e 0x36e21d826b007f 0xa4c15e84150355 0x21f444584790ca6) (w 0x251c04840eb9102 0x111c5d180ff0d6a 0x3ac1b08a3b045a 0x6e41d087750fca)) (q (w 0x36c0d781cf148e 0x1d443a686d90e7e 0x21743cd85270c3e 0x18ec057803f1102) (w 0xec262403f8876 0x134424f850300fa 0x684037841a8077 0x128c3188599137a))) (q (q (w 0x96c1e984d10bf6 0x19b4043861700df 0xfc043c7970076 0x24630b8422807f) (w 0x1e82057c4d30581 0x19b206dc7af052a 0x120a075c03f0122 0xf0c3d787a10192)) (q (w 0xfc07583ab19fa 0xce41028d968193 0x6bc4ea860d0b22 0x5841b08a9701da) (w 0x9419382c302be 0x27c005800518a6 0x1c3c2698129015e 0x141e180da800b))))) (q (q (q (q (w 0xeac064850d00fa 0x1f2005c03f01d6 0x1e92002ccfd000a 0x2e01f80050016) (w 0xd6a012c091007d 0xb3406588c5086e 0xfc012866d0c2e 0x27c0e8869a813f)) (q (w 0xf0c30f874f0e36 0x16005803f000a 0x1401f80911965 0x1401281a8800b) (w 0x132469a89bc800b 0x127c094808301ba 0x21c002400b89a2 0x962788008800b))) (q (q (w 0x58a01fc503122e 0x1424011818b0042 0x325c0b9843f0a16 0x134c1ac80f30202) (w 0x14745554021893e 0x246002803f010f 0x8d404fc04d0999 0x22e0458136815f)) (q (w 0x273c064c61708ad 0x133c007848d08be 0x2f7a06dc49f000a 0x1141f740eb8cb6) (w 0x5da022c407046a 0x36c30b81018c26 0x198410640db8c76 0x33c39b82ca826f)))) (q (q (q (w 0x85c1424177859a 0x241c48987d901d2 0x1b9c1df888f10ea 0x15c30987510d4a) (w 0xf3427d80ff0822 0x1d3c37c84cf14e6 0x174404585270c3e 0x273c30b864f015a)) (q (w 0x130424683e108be 0x143e684cf001e 0x9ba002c0db093e 0x117c30884cd019a) (w 0x2d244fb855f06fa 0x127c31089010cb6 0x3a610580f6819b 0x21d407bc3130051))) (q (q (w 0x6e423c800501d6 0x12b41e2418d81b6 0x3dc43a844d048e 0x36c0dc818d0852) (w 0x3de23c80050c2e 0xf140c6c4ad0d89 0x127c226865b01d6 0x23b407b87fc8343)) (q (w 0x1430b81a1026e 0x8162a1865481ef 0x235207bc61301ed 0x82e43a87d908f2) (w 0x68409b80db11da 0x1430b80f70766 0x5dc0d080ad0c26 0x6842e880050c2e)))))) (q (q (q (q (q (w 0xf52002c0050c2e 0x188c4de86250abe 0x131430b85fb00de 0x13443cb803b192e) (w 0x1624f800506a6 0x134c037cc8f0cc9 0x196c1ce40db893e 0x68602a823c81ef)) (q (w 0x115a106c2070bb9 0x83211ac6170cca 0x253426985830732 0x331a06dc0db0cda) (w 0x1b643ae84cd06c2 0x8d43a885e107fa 0x36c3cc802f0c3e 0x40430b8005093e))) (q (q (w 0x2c0a06dc6170c76 0x149c5fc41018e36 0x206c3f7420d81b6 0x1faa11ac6d910ce) (w 0x1b64106886307ea 0x149c30f8751046a 0x83600283f901b6 0x50c106846f10e1)) (q (w 0x149c30f87510db2 0x6e450e420d81b6 0x8d630f874f0e36 0x141fc8bf90ba1) (w 0x96e3228284848f 0x2b406d82471965 0x36c29386650352 0x23411680b28353)))) (q (q (q (w 0x11a437d849b00e6 0x6640d18a3b025a 0xff426685e108ba 0x17843ae820d0167) (w 0x127c00283f90352 0x222c11a8880825b 0x2cc09687e510fa 0x149c0d485e10eba)) (q (w 0x36c00283f9093e 0x19f42f082048167 0xd3c07c86310bbe 0x4b630b800506a2) (w 0x4b407b86130415 0x3dc1fc85d1000a 0x3dc06d8cb3000a 0x3dc05680050166))) (q (q (w 0x22a056c0050166 0x259c34b802301f6 0xaea045c2270196 0x133c260848d0e02) (w 0x185c04580ad093e 0x14141fd4005800a 0x61c5c7408b89e6 0x26f4327808b020a)) (q (w 0x17ec64b84c50abe 0xfc24f84d10b12 0x176c057823c8117 0x1824011864d00ce) (w 0xd4413c81f501f6 0x177c1a487790716 0x92432f886f05a2 0x22c010849f0122))))) (q (q (q (q (w 0x8630b8005007e 0x21bc1c482d10769 0x8404882490cbe 0x9a010c617000a) (w 0x15f455540678362 0x86002803f0042 0xc1c153820716c1 0x22e06582cd078e)) (q (w 0x376c0f7800701f9 0x8ec28e857704ce 0x193427d8627033e 0x3c1cd85db0332) (w 0x1f341a9803f093e 0x19741d7848d099e 0x23403980b6800f 0x67c28e81f301fa))) (q (q (w 0xf7c1ca838319fa 0xebc3e68007071a 0x1cc4025865d0736 0x161427d848d0982) (w 0x1e2678353093e 0x1c15c864f0975 0x3c2ed864d09f6 0x133c260848d0b0a)) (q (w 0x14010865d06a6 0x3340754005893e 0x3e0788022800f 0x14ec29a85030011) (w 0x21c48e4021800a 0xdfc21c8313185a 0x84476806d10ea 0x1429f852d0a1a)))) (q (q (q (w 0x8bc0bb40738c2e 0x185c03980210116 0x3cc64640738c26 0x1f92043c49f09a6) (w 0x2460cd87c1036a 0x8603980210ba1 0x16644de83330045 0xf4c64684a301f2)) (q (w 0x8426885fb0a06 0x24296849f0c2e 0x16002853b0a6a 0x129a010c6630481) (w 0x26240bd407383ba 0x87c30040ad8b36 0x2ce28d84ee815f 0x315a066c62d046d))) (q (q (w 0x147c33a40db8436 0x7fc23f86e481d7 0x13c0ff40fd8396 0xaa40ff404f8612) (w 0x22082c3370612 0x171426b412d8a6e 0x22dc553815082ef 0x183414082f8830f)) (q (w 0x3fc2668303060a 0x3754145814b07c2 0xdec12a41999236 0x1ca454586a51826) (w 0x312438f87430ec6 0x7142e28a1d08fe 0x67e23c830b01ae 0x2322003c53b000d))))))))) (q (q (q (q (q (q (q (q (w 0x67e457890f033e 0x67a0d1c5c906e1 0xba4003892301b6 0x1e48d8905073e) (w 0x13344ac804b0359 0x4d41c08b210a7a 0x232423c87090ff6 0x24520cfc90510e6)) (q (w 0x131454681bb00f6 0x67c26883fb190a 0x1c43982751246 0x127c27886650a06) (w 0x23ac3d887d71236 0x1fec07f8318800f 0x232423c836f0d82 0x98c18580d7038a))) (q (q (w 0x15ea03dc3fd093e 0xbfc30682d31a92 0x14c011419f86f2 0x8f40cf8203151a) (w 0x1bdc0cc8243074e 0x287438f87170d4a 0x95c4b382631192 0xff403d8873044e)) (q (w 0x127c07b86651246 0x1c06b81c51236 0x30f43d887d711d6 0x23e2003cc3d0a0e) (w 0xed2029c61d0a3a 0x1a03dc305015e 0x13cc004400780a6 0x141c61e40af8a0a)))) (q (q (q (w 0x131a0ccc7d701ef 0x54c138831f018a 0x7a40bf83a90d82 0x74419b80d70f86) (w 0x1a9434286ad0332 0x11e4581871f0dce 0x22346dc88c91236 0x36c48788af11d6)) (q (w 0x30f20cfc7b1000e 0x3f401fc923007e 0xcdc6dc88af121e 0x1ec43eb80d7111a) (w 0x6a648b8b3881fb 0x1f0c2a88bd30489 0x1b3c372871f03d2 0x74434f86a30d4a))) (q (q (w 0xd9414e41ad866e 0x1b840f487c30752 0x1aac354894f0da2 0x45c062817f0d4e) (w 0x35dc0a9803500ba 0xcdc0e88b31035a 0x12d401f80d707c6 0x22342f788af121e)) (q (w 0x1c3eb80fd1b72 0x23240cf88eb0f62 0xd62838920800f 0x315a003c0f7000d) (w 0x67c003803f8b12 0x1763398008800f 0x1e61e84f9000d 0x127c17186411909))))) (q (q (q (q (w 0x315c25a81431622 0x2c440a086650652 0x1c4468143096a 0x127c6428664818b) (w 0x12d40a18b1101fb 0x31461e41178246 0x50c25a8b10818b 0xcdc0274141800e)) (q (w 0x21cc1868980809f 0x1fec0918141009e 0x11e40e580071662 0x17a44cd417f920a) (w 0x127c4a687fb0cca 0x5041848337000e 0x1c3c642801e833f 0x21cc0038129093e))) (q (q (w 0x5fc4918141033e 0x30f448d88eb1192 0x24820bfc0c50fae 0x2cc430d87fb022e) (w 0x127c0374117800e 0x45c4918141187a 0x1be0bf88eb018a 0x13c491845b1879)) (q (w 0x13e48280071236 0x1bc027800b10e5 0x1c3eb88eb018a 0x8f2003c06f04c6) (w 0x139c003400b8486 0x13e4cd87fa800f 0x802003c053000d 0x56411e86010056)))) (q (q (q (w 0x103c1448377077a 0x23aa015c24903d6 0x165c1db405389ce 0x1e07b800680df) (w 0x1ba062c22908cd 0x1be2cf81d9044a 0x28ea07bcc1304a9 0x14ac1d641178b72)) (q (w 0x109c0938c848283 0x37540e0814a82ff 0x354c482419f8f12 0x1c46d864909f2) (w 0x6b406d88c8835b 0x186c491891b1242 0x21cc3e987fa835b 0x1a9449d8181126e))) (q (q (w 0x27d438f87131baa 0xf940e28479143a 0x13e448287d711d6 0x24844ba86490a0e) (w 0x6b431d891b11b6 0x1ec400388c9111a 0x192448241ad8c36 0x6b606d81ac8363)) (q (w 0x241446483151b65 0x1ec40d68873021e 0x1924003892111b6 0x2c0a0f4c61b01b6) (w 0xba40e888af05de 0x236c48d83e508f2 0x6c406d88c9000e 0x14c0d687b103d2)))))) (q (q (q (q (q (w 0x1e243e98872835b 0x296425f847b0616 0x23ac00388db1192 0xbdc6cd41e989f2) (w 0x7140f485171246 0x23ac3eb84f101ae 0x236c0b884f90a0e 0x22340d687b1000e)) (q (w 0x236c48283e5187a 0x7a632488c9000e 0x30f4124817100f5 0x21cc1c080ff035a) (w 0x22343d881e9021e 0x6b401f800711b6 0x3154364838480f7 0x243c4578bd3032e))) (q (q (w 0x6040a5805707ca 0x1ec40dc810b01ae 0x1c46d807b0ff6 0x1a9439387130332) (w 0x874386870b1276 0x1fec28c87b1120a 0x1c46488db00f6 0xfc0d6407b8c92)) (q (w 0x1ee029807b007f 0x35e0e885171849 0x248c32b85031acd 0x43c43981ad01ae) (w 0x1ec4464807b062a 0x66461e800711b6 0xafa06bc90511d6 0xf9406b87fb0216)))) (q (q (q (w 0x1c46488db120a 0x19243d8807b11d6 0xfc30d892109f2 0x1ee0858ce8807f) (w 0x248a06bc3f7014d 0x18041db410b93be 0x27040ee83890272 0x11e408541818cb6)) (q (w 0x232400388db1236 0x93c0b281488217 0xd842a1819305f6 0x1cfc59c887317ea) (w 0x1c6409286d90d5e 0x155448283e70e3e 0x1fec28c8c3f14b2 0x141c32d81810fae))) (q (q (w 0x248401f890f0216 0x232423c800711b6 0x1fea085c88d1236 0x145c28c89230302) (w 0x60467387d6824b 0x95c48241498a0e 0x248c0ccc6f102cb 0x236c01f89210292)) (q (w 0x315c464891b000e 0x343a085c88d0216 0x7744af816301e2 0x42e06d810a8293) (w 0x7ac3eb884d0f11 0x33a20d6c71303ce 0x1fec01087d7036a 0xfc46d888d00e6))))) (q (q (q (q (w 0x11c40b441b9800e 0x31543858a590e4e 0x2324107819707ca 0x5a62c788db115e) (w 0x6e449181f9120a 0x4943fd87d7036a 0x223401f80730042 0x42c2f7800711b6)) (q (w 0x25840a4410b9242 0x42e30d810a8293 0xc9a0dcc0ed02b1 0x1fec089887303be) (w 0x60649080ff0302 0x246c49186f10361 0x1c01f88db0302 0xeec0ac41b19192))) (q (q (w 0xadc619890483bb 0x1e244398cdd0e26 0x843fd802b0226 0x248c0d8817100e6) (w 0x223449081250302 0x232401f810b01fe 0x27d2010c00711b6 0xae02a840f175e)) (q (w 0x6b2010c61b0041 0x24141b08c47129e 0x163c13183051236 0x44c3ac88730322) (w 0x57c0b087fb01c2 0x25840a4892301ba 0x236c4908181024a 0x20c20480ff000e)))) (q (q (q (w 0x2234010861b007e 0x145c08240218216 0x41601a87d680e7 0x8400388db00e6) (w 0x1c4a039c61b1246 0x145c0e58555056e 0x4840dc410b88f2 0x1e2455687fb081e)) (q (w 0xadc3898b7d1266 0x1bc448284790a2e 0x42c3eb88c911b6 0xfc48d86f1120a) (w 0x1cc43989230042 0x42e00388db1192 0x274007c0e1001d 0x76c20780bb02b2))) (q (q (w 0x155414b878908d6 0x1b7c38983a507e2 0x232449185171866 0x103c00781588177) (w 0x1c4c1f8878903b6 0xd8418281911866 0x4842c289050176 0x72c19b8b310ff6)) (q (w 0x232449185170042 0x21cc085800711b6 0x772007c03f00e6 0x3b409081d514c2) (w 0x3b659887fa8177 0x21cc49180210176 0x3c3eb803f00e6 0x64406b8b38801f))))))) (q (q (q (q (q (q (w 0x38430d87591242 0x10244b080dd02be 0xfc090800f0106 0x84076807310e6) (w 0x67438f400f9246 0x195c59c876d18fa 0x1b9438d803880e7 0x1cc48d82a30752)) (q (w 0xc2419b81cb001e 0x30f4464802110e6 0x2ee2db8b3880e7 0x2ec1b089870745) (w 0xcdc0e5891b08f2 0x1e2401f80190a1a 0x84439830900e6 0x9941e540199192))) (q (q (w 0x2ce46b2848b0146 0x6414186570a06 0x1e240ed8179001e 0x6661e803f00e6) (w 0x1ac416d801b0305 0x19ec35f80d90c3a 0x124c1b38363053e 0x2a43e183a91a62)) (q (w 0x1b9c34286ad1276 0x11e42aa871f0e26 0x6e18483370396 0x2ce450c836118f9) (w 0x6c48d8c3d0cae 0x3c48788af0032 0x21cc18483370396 0x1c46d88c90042)))) (q (q (q (w 0x295c2fe8ae88033 0xb541698609138a 0x87c11383950602 0xc200dc12112f2) (w 0x316404980f107b6 0xc9c03b82030036 0xfc00c81210676 0xd843ae4019801e)) (q (w 0xe7c65f8a6d0b86 0x218410183548037 0xc14455823d0c1a 0xa5c11385e305fe) (w 0x170c4958a39120a 0x232423c86210caa 0x1c4c49d8519187a 0x1cfc00d8789081e))) (q (q (w 0x24cc38f86e70e32 0x1d4439891b08f2 0x72c19b80190ff6 0x3c00388db1192) (w 0x1ce01f85490042 0xc411383dd0b21 0x3c4101808d047a 0x24aa018c22d081e)) (q (w 0x24ec46488db0a32 0x1d642338b38811b 0x2184181860d05aa 0x103c03983df0062) (w 0x1b9c19b801b0f12 0x89c38c873f0e3e 0x95c47c86191242 0x24cc389808d120a))))) (q (q (q (q (w 0x1d443981cb08f2 0x3c01f80190ff6 0x1c46d80211192 0x28e200dc91b0a92) (w 0x15ec11e85c3052e 0x130c0fe83bb0406 0x183416982d510c2 0x89c28c82ff060a)) (q (w 0x3c01f808d120a 0x232423c89330e26 0x1d443981cb1236 0x236c01080190ff6) (w 0x8f2018c01b000e 0x119420780b704c2 0x2ce40dd82970f12 0xd841ef897314da))) (q (q (w 0x1864490801b0062 0x2414113825711f2 0x1c7c38986e7011a 0x3c48d84791266) (w 0x146419b81cb1192 0x643fd807510e6 0xfc00388db0042 0x6e0e58984801f)) (q (w 0x3c2c2890507ca 0x643fd85191192 0x36cc00388db0042 0x1e02980db187a) (w 0x3e11e82571525 0x23e400cc6190f05 0xc628b8be48043 0xf9461d87131439)))) (q (q (q (w 0x2b2c1758944807f 0x14e2e28723129e 0x1a627880690011 0x8a039c4790771) (w 0x8a03ac33b0262 0xcec098833b0256 0x24e12b87ce811b 0x1a051c1c508fd)) (q (w 0xefc05140078c2e 0x143428740a385d2 0x14f422e40a997fe 0xfcc00b86f2816f) (w 0x2ee0c48906802f 0x2372063c0c70fb1 0x253c0de40d78a0e 0x87c17f40d98e8e))) (q (q (w 0x37627c88dc81b7 0x2a60e7847b0151 0x38602f81cf02a5 0x21da076c26911bd) (w 0x2372078c865000a 0x21fa085c925000a 0x2a2090c891000a 0x17e3a7871b00be)) (q (w 0x2a6467800511dd 0x223a038c07110e9 0xe3c364412588ee 0x4ae5e98b25176e) (w 0x170c56541318396 0x9628180248293 0x233a0a9c4f911f5 0x13e447740dd81ba)))))) (q (q (q (q (q (w 0x42c06e800502c3 0x23f400288d082e3 0x2364002891e82f3 0x5ee0d2817a8303) (w 0x3720c1c4f91179 0x5445d4189802a 0x4b629e812c833b 0x69645d80051199)) (q (w 0x6b63ed80050f91 0x14f40db85790045 0x13c401283d707f6 0x6c624f84d10966) (w 0x1720a0c5290281 0x17626c81230366 0x6c2095c1c90255 0x5cc0bf41b18a06))) (q (q (w 0x127c26982dd01e6 0x940b9c0070646 0xcf20bfc00700da 0x5401b41298252) (w 0x6ce003817f00da 0x1274143801d0479 0x82451d8c590caa 0x7600383c105ca)) (q (w 0x8541f081fd1209 0x14641d88a590d22 0x248c00e87fb0226 0xb3c0e584790332) (w 0x8241ae87d705ca 0x246c4398d91000e 0x104c2a38d971192 0x14741a282a705be)))) (q (q (q (w 0x1c16e80f30412 0x5fc0d9888d11b6 0x76003806b00da 0x4a036c08b10e9) (w 0x1b4009c36b128a 0x247430f8747129e 0x244c46e810b0a3a 0x743d9839f0786)) (q (w 0x5ac3a3408b800e 0x12d405d88cb0c3e 0x187c695891c82d7 0x20405d816b0b12) (w 0xf0c28b880d00e2 0x12d400e87b3073e 0x31b20b5c0070116 0x15f405d417f87ca))) (q (q (w 0x1ecc1cf83c302fe 0x232c04584b5003a 0x10d469c417f8b12 0x1ff400382cd12f6) (w 0x666038861f0ace 0x741cf83c302fe 0x5ac492808b096a 0x26412f88ca82ff)) (q (w 0x22c1cf83c30c3e 0x232a04cc01d0f66 0x26405d857f17f2 0x247425a839f0786) (w 0x743d9808b02fe 0x12d40b589250332 0xe7c00e83c30116 0x200c58e863e8117))))) (q (q (q (q (w 0x1b64352810703c6 0x187c4ea87510dce 0x1b404cc36b0386 0x13ec1a987d91196) (w 0x22cc3d988dd0216 0xe7c00e83c31226 0x1b6003808b11da 0x24ec21784fb018d)) (q (w 0x1d1c37386d90d4a 0x244c459861f0ea2 0x2ea063c4b511da 0x147448e80c704ae) (w 0xe7c00e83c30f66 0x22e03684b50116 0xe8c2b881910c8d 0xdb419780d1078e))) (q (q (w 0x1d4437380110a96 0x12d404580710c3e 0x1ecc036839f0786 0x2fba036c007003a) (w 0x13442ff8c971162 0x1c24f83530c46 0x11540ab80cc8117 0x1c6c0e28479164a)) (q (w 0x17143a6873f0e9e 0x2e41e3811e8177 0x11f418b878b0266 0x93c316859708d6) (w 0x1c29784cf1196 0x2b7423985ae8173 0x1cb40e082a504aa 0x1aec33c80670d9a)))) (q (q (q (w 0x256c06c80b90d86 0x304c3fe80bb11da 0x15ac2e282f507d2 0x244c45987b30ac2) (w 0x1d4435287d90216 0x1cfc3a3894f0e46 0x22c465861f0e9a 0x2374002820906a2)) (q (w 0x1b4447851d123a 0x152a033c007003a 0x19c045c875019e 0x1b44478257120e) (w 0x12d403c4067800e 0x1c036888f00ce 0x19c189808a80cf 0x743d9806d111e))) (q (q (w 0x198c1c84067800e 0x8ac5e9842c80db 0x175458985070f1e 0x1ebc3d5879d0f4a) (w 0x143da879b06d6 0x1b9c27c80150f46 0x1c6c3a3894f0ea2 0x95203cc61f0e9e)) (q (w 0x304c31686c30256 0x1d1c4a785c502ae 0x1d3439f874f0e36 0x95c3d4408b88f2) (w 0x1e94283878f0116 0x187c03c839f083a 0x1eac3ce851d0f5e 0x97c3d080050f6a)))))))) (q (q (q (q (q (q (w 0x7403380150f46 0x32c0ba836c80f3 0x743d180790f32 0x1e60038067002a) (w 0x22f428380590f8d 0x97c4618015034a 0x8840d040b989f2 0xc841268b730272)) (q (w 0x8c09980fd095e 0xb3c06880fb038a 0x9e416f87eb0f8e 0x14540c78507081a) (w 0x2e443e81830886 0x19c00a81a50a3a 0x1c12f80790412 0x141c00987d48173))) (q (q (w 0x187c3a3894f015a 0x2b404c8dc9002a 0x5430f8747129e 0x60204cc2e9077e) (w 0x2640b0801517f2 0x2e4033851d000a 0x1a0c00b409980f2 0x30b406a80d30a36)) (q (w 0x1154051808b164a 0x11e428387c1148e 0xba41df80151116 0x187c3a7871b0df2) (w 0x9dc23c80f6802f 0x28c04987d50b8a 0x141c16f805f01a2 0x158407780170886)))) (q (q (q (w 0x1b6412f849f0412 0x1d3c3a3894f0ea2 0x1c30f874d0e7e 0xc8409c824c802f) (w 0x117426684af008a 0x1fbc0b78133192e 0x127c47185c505ea 0x10346cb88e904be)) (q (w 0x3ec0118279059e 0x824221818f05be 0x13e44408257000e 0x2e4033851d002e) (w 0x8f200bc09900f2 0xe9c28680ff1712 0x8c61685710486 0x34407d81c50f1a))) (q (q (w 0x141c16f81ad00be 0x6040b88443031e 0x187c04c80170242 0x19c00a80b90a3a) (w 0x1424f80790412 0x10d40be4017800e 0x1c16680cb06da 0x4c46d48da4808b)) (q (w 0x141c0b687bf0536 0xefc23c84190aaa 0x1c6c3a886e710e2 0x219a045c0070e9e) (w 0x54078808b09f2 0x2efc26640938c3e 0xe9c07f80b50a1a 0x8c0f0809d185a))))) (q (q (q (q (w 0x1f8c0e287730ae2 0x365c02f80d101f6 0x103416f844f0f7e 0x110c433818f0a0e) (w 0x187c049885d09f2 0x114431887101e2 0x97c00b817b0a3a 0x19c00a801d093e)) (q (w 0x5e00380790412 0x19c00b825f0339 0x1f240e28a1c80bf 0x1d3c38d81890a0e) (w 0x17c28e88d90c3e 0x5c03c8067002a 0x9425681b6802f 0x1c07380fb0046))) (q (q (w 0x1b6003806c80bf 0x12a403cc05f0f21 0x110c16f80450f32 0x82403687af08f2) (w 0x1c3d4825f0f42 0x1e3c0da80788127 0x110c10482df0a0e 0x24c3da4079800e)) (q (w 0x1e9412b8079000a 0x19c00e802f083a 0x23d43f1402f802e 0x1efc00a80f100be) (w 0x82422182df0a0e 0x21aa03cc007008a 0x219c03c85c504ae 0x149c036887109f2)))) (q (q (q (w 0xc4c104804501e2 0x19c00b8015005e 0x1184038402f800e 0x171c18984770412) (w 0x5400b802f0f46 0x5e003801d00ce 0x743d8402f9242 0x147448d4067802e)) (q (w 0x24e07d82e280f3 0x26600380fd16a6 0x26b42d28c151439 0x17c003847905ae) (w 0x74448285c508da 0x11e41b580eb0ff6 0x17bc2a4863b0cd6 0x2324439888d00f2))) (q (q (w 0x824022806704be 0x95c0038017005e 0x2e64b5881a816b 0x2ee58781171319) (w 0x2ec31984ab0ad1 0x1f405c87fb0132 0x17bc16b860d1b2e 0x2324104804510e6)) (q (w 0x1c12f888d00f2 0x17e02f87fa80fb 0x114439807d0172 0x1e405a8923111a) (w 0x97c464802f00ce 0x34a459c407d802e 0x1f41e080b90ff6 0x97c02288731192)))))) (q (q (q (q (q (w 0x1884446806700f2 0xbc00b80b51246 0x12a402f407d800e 0x21cc48284451246) (w 0x1b448d8479008a 0x110c16f825f1192 0x95c02fc0070412 0x1f428387d7038a)) (q (w 0x3644033802f002e 0x1e2017c02f002e 0x19e10d88c90de2 0x21cc48d8db113dd) (w 0x19c48280810afa 0x86c464851703a2 0x743d88d91000e 0x5c490802f11b6))) (q (q (w 0x2c0c4f9873c80fb 0x26623c84b3079a 0x365c4228d290781 0x183c30584a105ae) (w 0x188410d88c90132 0x43c3604099800e 0x1d443940b583a2 0x34407380fb016a)) (q (w 0x1cc28c87fb0132 0x246c23c820903a2 0x1c10d88c90a3a 0x86c2a484e102ca) (w 0xbc46d801d0f62 0x223403e89231242 0x5c4908d91002e 0x43c0e286c080eb)))) (q (q (q (w 0x21cc3eb80d108f2 0x152c28382df1236 0x86c46482090a3a 0x1c27c88eb0886) (w 0x1ec449088db00ea 0xbe0178017003a 0x714187805f1119 0xbc49085070fae)) (q (w 0x364400b801d0f62 0x5c490804510e6 0x17c03388da80bf 0x24846c880170ad6) (w 0x110c05d4067802e 0x248c490888d12ea 0x3ec0464075800e 0x1d4187809910e6))) (q (q (w 0x1cc28685190ff6 0x2324104851d1236 0x236c48280671246 0x248428387d7038a) (w 0x152427087b1005e 0x86c00e825700be 0x21ca00ec007002e 0x746c8402f861e)) (q (w 0x220200bc0171242 0x138c661401d8462 0xc8c31c80090046 0x1e8a004c17309a6) (w 0x2202fc007006e 0x1c04380070412 0x5c02f85130013 0x5641b9878880bf))))) (q (q (w 0x1a3c07f81af03a6 0x145c1b58613102a 0x19c309888c80cf 0x3cc16f8639065e) (w 0x144c0038209002e 0x57a033c05f002e 0x8c301823d009a 0xb3c1af83dd04b2)) (q (w 0xa9c27d8639069a 0x3cc26d82df0f02 0x1c10480170c56 0x19c0c28513009b) (w 0x17e02f84b5002e 0x5c02f806b0a25 0x5f800e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19949194611137382822494212),(2,17114521721),(3,53),(4,15369691289),(5,869285998554652808),(6,1148557008704381143),(7,38052721489518900605351208181360566294),(8,100609676443681),(9,7748194941939092073475756440084505),(10,16979533911),(11,1876092),(12,15100477541),(13,3579091736498079801373),(14,594280740356652543638118260800),(15,16980230279),(16,15302664312),(17,9798992004),(18,2072782),(19,67297846542059583611342566561849425926),(20,544988886594945056),(21,378851062158303636007877656605),(22,972885831676248197),(23,819721107241639961),(24,4685981958111478079520),(26,10537107576),(27,1031441972680376372),(28,1585329197751181329),(29,1148557009308278985),(30,11007057972),(31,34155954870289455863037974),(33,104465886683271),(34,15369691319),(36,702645112807104545),(37,126457260597391),(38,125909182447769),(39,391225322587115582093265182742),(41,1022576860013924950796606578743),(44,314473343895676560885011423257),(45,12101573059248096681989),(46,968386083560874137),(47,1031394137414754328),(49,1961826287425753689298559800113078265787056847611368775702),(50,716156463324733575),(52,76472528002909975883161735),(53,12953264180),(54,1139543211305869476),(55,1153027620096696477),(56,963870384137904182),(59,10268778629),(60,15368913008),(61,4685909891716984594457),(63,125354795540508),(64,127008962437172),(65,13490135177),(66,34894767842420658075219174058499441811031088185350),(67,118211258556468),(68,1612350795918532687),(69,4204034875558878100372007869303308273899208758),(71,347127895642985765174629101727148219105332),(72,864778000343506977),(73,1031443076353138740),(74,15237474523479363805209),(79,8191322758108935413895),(80,1148544910317838481),(81,71282427402458384919713634523791171604),(83,62569216823395208158838919),(84,1008875593884500054),(85,7121289985950399856799),(86,1720444883825246273),(87,1687709),(89,38387564173818284277743648),(90,240186664709712208074304069652),(91,968389382498410631),(92,34155733401262084455653401),(94,9408979020804720877620),(96,1040449722094067847),(97,4219246330294658315468693994274948),(98,8523413689379119497351),(100,16912424984),(101,118209782014004),(103,106115557154868),(107,117658281279574),(109,104465887019183),(110,117656066457686),(111,824255499839086727),(112,84628386370167902683955217),(113,139100503253044),(114,980554901272097694701622673440),(115,10000425012),(116,1031410636062523525),(117,4685909887870707163161),(118,963839597006733376),(119,1657456617690325089),(120,819724409534857270),(121,10268876852),(122,4685909879623900192793),(124,10537312308),(125,10000310324),(128,15827815375331901579289),(129,551303958872552108944966869015059511828486),(130,8322482204),(131,96718751334929271772938265),(140,72543518886474056333402164),(141,100615582834820),(146,963875881696043072),(148,9371914363979919687732),(150,122609976574111),(152,8215247437653889348809568935223325),(155,77077507516134643362963508),(156,12953460911),(157,15301812311),(158,963870386419859607),(159,9445746381768991645748),(160,15101321431),(162,38387564200847578019405855),(163,38387453349227657217417241),(164,13208945173717668405286),(167,12819341489),(169,125359426076772),(170,115462211051653),(173,38386863053417298578898975),(174,554662426678370931948009996436),(180,40047334120672933935736777157722243094),(182,7646782891502317882228925188669472),(186,81922609283096),(187,4685981960860659744830),(188,1026889992394014806),(194,15034138720),(195,65968618546274667738542343942266044420),(196,1139528361791397984),(198,77380661434342776371798165),(200,12282290311),(203,3579060206902842753046),(205,711654509541597217),(207,693306873603996426530476703764),(209,487303127007551872439282497747231332294700),(211,8449626711987856973876),(212,1148557009375387768),(214,702630819223224348),(216,1139528916714905748),(230,869295344940531764),(242,1031430430359216180),(246,972861641346555956),(248,9445881507352281227316),(253,172884213875453066930966378404622432133164),(259,11074052148),(260,15369281588),(264,93702598165047054264614918),(265,15033172055),(269,15369576568),(271,12282355879),(272,11745419399),(273,15503581351),(275,15503646887),(276,15503515783),(281,15101182072),(284,1148536115768320150),(286,96768164659336),(287,37781330205429911982964758),(289,12953460881),(292,16174817457),(293,1139536064412590180),(294,12483674284),(296,8449410521610939695156),(299,1892581),(301,239478005799084820490659234402415346549747235487424518),(302,5192923331761425220952177470046368),(305,1892553),(313,84627500849890621204365319),(316,103366039732276),(317,125359358943328),(318,5755956174127263834143),(325,99139296554613400769445913),(327,11879702673),(328,15302574166),(332,103366375186484),(339,97867541938228),(341,631421964108125508378056581279),(342,4056838483733592142195866875658265),(343,104465887019143),(344,972865490711117957),(345,130870906009264021897150496),(346,684615321202122776),(347,15238051037011849756759),(354,100615582687284),(355,1157564206884790324),(356,1896049531741986838),(358,12282388532),(359,12550823988),(363,846774597487591476),(364,1148524020133584948),(366,15369576601),(367,103365100077108),(368,103366039601204),(370,139100905906228),(371,103366375276596),(377,8194885795656482901272291365355549),(382,7047507517102942773384),(387,864791743836618804),(395,4665503919507254166315983365726358),(398,11437256077716543168534),(402,314470925711982431899725783072),(406,103364361756724),(416,1711436585461194781),(417,1139494828096168023),(419,77380587633869427754631340),(421,125906363555892),(423,106115556941876),(424,106113879220276),(427,10367579129513874300953),(428,118210654576692),(441,80274080735352),(447,138546787024920),(479,1491011),(480,139100905914420),(481,864774699459551289),(484,6715326497341832101985),(488,819690320177823768),(495,140200551833772),(501,2292174755704676234238833057022001),(502,463918594066161671),(504,12986944728737325260817),(511,100617059221556),(513,1026875694917255192),(514,31132533331943280693420039),(518,124807187562548),(521,124805576818740),(523,38387564200849228427616281),(528,13577312605487772475409),(533,8032775075259019681440898671460412),(536,106115557081140),(538,125906027847732),(542,2535581004224481941993117024755737),(544,1148557006959288372),(545,139101174472756),(548,13209454080476232409120),(553,869298640253255708),(554,12987016787980898770969),(561,1148557009375043636),(563,69823804943402543954854023),(583,1148540514956050552),(584,1026939475719249972),(587,2271810634803806764752606127603721),(588,84628386370167902683971601),(594,97868213100596),(603,125354929758238),(605,9408969986661927780404),(606,67102504287595721525436558),(626,81922609283100),(628,623979815286680679502962737308),(634,21103644608692608973194863281422131204),(649,10201571352),(650,4686017983607143129113),(654,1974501),(656,16107044936),(657,125358687854678),(658,15302656096),(659,864791192133902361),(664,77078356133923174768345140),(674,125357211459648),(675,137999716352052),(677,125906699345972),(681,1080973871396167761),(684,16107995248),(686,1153027618150424628),(687,15436906723),(689,16912416869),(690,1080932088410931287),(694,3568273057008844520987282489614879135558271005),(697,9408979020801700782132),(706,1974503),(711,1974473),(715,106115691282591),(718,887312490618208308),(723,103366039642164),(728,38387564200829984893755414),(733,572010482681241629),(735,15100477468),(736,1002837821979234539649806909472),(740,1612350795918270511),(741,69122147955566191652788911287486849046),(743,1720444883556900943),(745,125357748330568),(747,13503584176538181550126),(751,11611185204),(757,58488181990140950046975194948603789316),(758,314470926228504788307146055712),(762,446468079699696563647250176208109058965570),(764,10330428900450345598981),(765,118210989957172),(769,10268778631),(770,124807187431476),(788,1148557008166969464),(800,968358042658701432),(805,36573585040492992139567121),(818,16980508878),(823,1751936540138848260),(824,118761014583444),(829,1823994134176776196),(832,38387195238940657437827097),(835,77380661420845722727334087),(837,13577312605488041173069),(838,1585329197751574560),(840,279805582297442755326731616278),(842,3547409),(848,3449113),(850,3547417),(855,3547423),(857,633902378470167539337678536756),(860,9408979020803646677044),(862,1135024766794563705),(863,1783483730447679532),(864,29319402856925724011577364),(865,1819512527466643500),(867,14499618272979467206722),(868,14942340130748496445506),(876,3547447),(883,3547457),(888,4685981958111478079561),(891,3449161),(896,8523409190731657134287),(897,8855504620655411175476),(898,77380661294707545067479190),(909,3514721),(912,38387564200849228897583136),(913,3383655),(914,3449191),(919,572010485298741280),(923,103366039478324),(927,3481969),(938,783716505653289012),(939,3416445),(940,80273342496888),(941,38387453493357689371549721),(956,12617670708),(959,29319661138377549862395929),(960,116009483796532),(961,15100510328),(962,1148542163887808564),(963,1031448573240705188),(998,140202833797270),(1011,1616862092596879415),(1030,4685909891719199383577),(1038,11806208974138932191257),(1072,824242854582845560),(1115,14647043593583743614985),(1174,2892057),(1182,3383607),(1186,1720444884228038718),(1191,3383679),(1201,119305065267224),(1202,725145517147291678),(1204,9998612718994336612418),(1210,1157494381789249600),(1211,3800421130838347137049),(1223,8191327264457543114887),(1229,19647258430258387018293270),(1237,84122639728692),(1238,1153060608666992819),(1251,14942159953224739758086),(1260,314470925933212750347128668192),(1261,3579060207452061687830),(1262,34155733495849772466307094),(1280,138553766936697),(1290,125356540370998),(1294,1585329197751541792),(1304,3579028678406580731912),(1308,34156213124710336557350944),(1316,255041944922841821393214185492),(1322,226505905651744),(1327,137454121574547),(1332,29319402897474615412916256),(1334,96718234826099057001496593),(1343,72845455265533977341075592),(1346,963857191877664901),(1347,20856405592772658254225414),(1350,968374535333118072),(1356,62569327548887949571621000),(1363,14647012062339038109700),(1364,9408965504507206557855),(1365,16913301625),(1372,123709958054038),(1389,963870386419851397),(1413,12101573072442572177416),(1416,119305065381912),(1422,11437260579666835742739),(1427,139653278580857),(1432,69825498456095),(1436,16980230264),(1437,9445881522746316783736),(1438,1148557007630442616),(1440,1612358493171146822),(1449,968361341193584760),(1450,210015244132399),(1457,11437233557518913232918),(1466,96718751605150747711701024),(1468,108312969494662),(1471,631425591586592153365460287678),(1491,8781690634858913194150),(1494,8412688190593211465860),(1513,1585320400316342304),(1515,15237582597774652137494),(1516,38386973832963681350451225),(1528,11437445232199427612719),(1530,1153061709319626942),(1556,4685981958111276548134),(1558,36574175444404036694376480),(1560,15301845112),(1561,1860043277261791305),(1564,508966138030858257),(1565,227054990180374),(1567,279805582297411222430007156758),(1571,14093884491596093440062),(1572,4169459609949052469280),(1573,16913301624),(1578,436899197472735254),(1580,1148540514217484408),(1582,1585320400517308441),(1602,972895731106570390),(1607,9408879927867479834831),(1611,999917878962176135),(1614,8523395679382683246727),(1631,13577312605486161862673),(1634,2695489),(1649,5866753748655930482824),(1652,572010484828733462),(1657,125354527105048),(1659,15302066200),(1671,716156463525953656),(1678,34155954870289456265691158),(1684,1148555357825917087),(1691,1396207697464320022),(1714,9445881516149313994911),(1723,84627205701971148200394772),(1736,16979525728),(1748,14905446628856040898589),(1753,16979525660),(1770,900799098364567561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719865 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x232448d86f11209 0x147412b801d0622 0x240268037030a 0x76003806b05ba) (w 0x144a033c141192d 0x7600b805f003a 0x5a02fcd29015d 0x17c3aa40738c26)) (q (w 0x17e00380f30a8e 0x1d608981bf187d 0x85432687230291 0x155c11e850d0e26) (w 0x72c015801b04b2 0x1fec02f87d706be 0x241423c83e500ea 0x232444689231236))) (q (q (w 0x147433682570c26 0x151c16f8185059e 0x240268037054e 0x3cc03582dd0412) (w 0x1c00e80170c56 0x382004c0170a26 0x1c3258499150e 0x7600383508037)) (q (w 0x1e2015c0070125 0xacc1f5403780e6 0x25142d585110eca 0x24140bb89d90e42) (w 0x95c23c80b3121e 0x5c17483bf06d6 0x74410d88c9006e 0x136004807311d6)))) (q (q (q (w 0xcbc38281d70559 0x1a1c30482d704a2 0x1fec29f823907c2 0x2410480ff0212) (w 0x5c315839f0cda 0x3e402689230bde 0x1c039821b006e 0x27404781aa80bf)) (q (w 0x1fec29f81d716a6 0x3a405f87590172 0x15402b8dd50006 0xefc0a8814d0bf2) (w 0x13449185ef05d2 0x1f5c02f821b1192 0x23ac01b800903a2 0x23241ab800700e6))) (q (q (w 0xdc00488eb0436 0x101412d400380e6 0xd9c38f86e70d4a 0x2414001843d18ba) (w 0xba41df81d104ae 0x11e400b8009121e 0x23ac10d88c9006e 0x14440fd400380e6)) (q (w 0x1c842e789450be6 0x13617483bf0b8a 0xf8402584bd0515 0x1fec1c4853f0472) (w 0x8f2025c0ff0212 0x1546ea82431a6e 0x134491804b02a2 0x253c37b873f0682))))) (q (q (q (q (w 0x1c6436c86a50eae 0x1c7c38a87130e2e 0x1f5c48281c518ba 0xc446801d04ae) (w 0x5c475803708f2 0x232448782090012 0xe00380730436 0x171448287010465)) (q (w 0x133c24f8009028e 0x13ec3eb8017067e 0x3fc5a9804e80bf 0xcfc02f89230f9a) (w 0x1f5c267802b002e 0x1cc46d800309f6 0x14bc55c404f806e 0x17e07f81090ff6))) (q (q (w 0x25942978b53062d 0x15241b083750ff6 0x4dc491805f0b62 0x13c4468257120a) (w 0xc267802b006e 0x1cc10d800911b6 0x2f4c2fa4003800e 0x1a4461d86f50e26)) (q (w 0xba41df890507ca 0xdc12b8479121e 0x43c464856103a2 0x23ac004821b0006) (w 0x1c01e403780e6 0xcbc45b842a807b 0x1a943ab82df02a2 0x1c7c38a80d101a6)))) (q (q (q (w 0x287462a81970d82 0x71428e891b08f2 0xdc446801d0fae 0xba41df801711d6) (w 0x43c464890f0412 0x24039821b0006 0x13ec0244037800e 0x1cc2df8036809f)) (q (w 0x271c1a086c280bf 0x17c2e587571492 0xfb41f28977042e 0x243c17483bf120a) (w 0x8fc48d821b1192 0x43c00b80730a3a 0x13c12b80090006 0xdc00480730286))) (q (q (w 0xa2c02a800a806f 0x30ec34e86f502a2 0x24141f28977042a 0x8f2005c10f1192) (w 0x1e2410a824306e6 0x2c1f281c112ee 0x1f5c48d8257120a 0x223400e851d007a)) (q (w 0x86c4648003006e 0x1c004820900e6 0xac03387588007 0x253c39f804c8017) (w 0x1c4c38c87890542 0x11e450e855d1892 0x23ac33481c50792 0x1f5c48782e90c56)))))) (q (q (q (q (q (w 0x1c48d85c50c76 0xac267800a8057 0xf400e8017093e 0x241410d88c90412) (w 0xc3c446851d04ae 0x1c00480030626 0x90c1b9800e8017 0x14c1f286f50516)) (q (w 0xf400588db021e 0x86c464891b0412 0x223428e8257120a 0x240018313061e) (w 0x1c0c2b4400b800e 0xf3406882df0826 0x3e0038a310296 0x10c41c3828d0ca9))) (q (q (w 0x5e00382df0a8e 0x3ec3ac8051013d 0x3754121823d002e 0xf4247800f00aa) (w 0x1c7c3528479093e 0x287438b86f70096 0x1f5c09b88eb038a 0x95c4648209003a)) (q (w 0xc3c446851d1236 0xc4c10d800b1246 0x3e00380090006 0x1c1ec84130f0d) (w 0x1e140d3824c802f 0x8f41108431081a 0x67c3ac80550486 0x5c06880fb0296)))) (q (q (q (w 0x1bdc025800f07b2 0x287438f87170d4a 0x127c09b88eb038a 0xf412b821b1192) (w 0x743eb851d1236 0x248c187888d0412 0x2400183130016 0x25437a400f800e)) (q (w 0x4fc0f887fb0516 0xf9401f88eb0cc2 0x7c200bc0071192 0x1e2447580070cc2) (w 0x43c00b81c1038a 0x2c491800f11b6 0x7448d89050fae 0x2234104851d04ae))) (q (q (w 0xc189830f0436 0x4a2001c0070012 0x8f2004c00701e6 0x79421880430272) (w 0x1c0c8854b0412 0x21cc1a587b08017 0x3e00380730006 0x21ca00bc51f02b5)) (q (w 0xae0018073008a 0x1e241458cc514d9 0xabc1b0814f01be 0xcbc3ac851d1236) (w 0x44104854b007a 0xf9400782cd086a 0x86c464802b11b6 0xc4398081120a))))) (q (q (q (q (w 0x1d62007c00700e6 0x10d4104800b007a 0x22340018873059a 0xe0038073001e) (w 0xa9a005c00704f1 0x1c170400f800e 0xde00382de8057 0x39a01fc00701f1)) (q (w 0x1c07d4043800e 0x12e00382cc808b 0x110a026c007059d 0x1c172404f800e) (w 0x14e00389aa80a3 0xd6202fc00705cd 0x1c1e04067800e 0x1e600383fe80e7))) (q (q (w 0x104a03ec0070819 0x1c25d4081800e 0x23e0038462811b 0x114a049c0070921) (w 0x1c2524095800e 0x27600387368133 0x167204fc0070ae5 0x1c2fd40b3800e)) (q (w 0x2ee00386b28173 0x169a05fc0070d71 0x1c3bc40c7800e 0x34600382d8819b) (w 0x5d206cc007060d 0x1c0e640df800e 0x39e003878081c3 0xdfa074c00703d9)))) (q (q (q (w 0x1c27240f7800e 0x3ee003853081f3 0x3ca07ec0070231 0x1c1a740f3800e) (w 0x1ae003806a8217 0x181208bc0070881 0x1c1034119800e 0x460038010823f)) (q (w 0xa62090c0070bbd 0x1c1964129800e 0x38e00380e28257 0x33a065c0070195) (w 0x1c16240cf800e 0x4de00384028267 0xf4205ec0070179 0x1c1634139800e))) (q (q (w 0x1e0038086827f 0x23aa015c10b0055 0x71c53640878152 0x50610980868153) (w 0x58a03cc07900e5 0x2eb4074812b0316 0x134c079849f0b1e 0x18543fd40e98006)) (q (w 0x51e0018b310fe2 0x1f020a4c0031555 0x51c09c87e50b76 0x15640018cf701d2) (w 0x149400182910006 0x184c61840e98006 0x28520a3c0030273 0x12da0a5c0030a2a))))))) (q (q (q (q (q (q (w 0x52c25b414d8006 0x1f920abc003029f 0x56642e888d0a2a 0x55c43980f50ff5) (w 0xc29280e902b2 0x13444c7802281d3 0x1745d640f58172 0x1c2698123005a)) (q (w 0xc24f80f300ce 0x1760018cf3005b 0x17602e802d0f61 0x17446d80030a45) (w 0x10c09680f480bb 0x52407ac1b10a06 0x2b402c807e8247 0xc30f8747129e))) (q (q (w 0x149c50a81490a0e 0x3d42b140598006 0x1b0a03fc00311f2 0x30c207acbd30b82) (w 0x4553412d8006 0x125c35f802702a2 0x1a9458e8b551b52 0xcc408382530db2)) (q (w 0x61b5830f0746 0x1c7c0988b551b51 0x7441d181070002 0x2d8a000c36b061e) (w 0x3546d4855109ea 0x1c6c051813117a6 0x43b287630db2 0x232448780350fae)))) (q (q (q (w 0xe8c083812d00fe 0x61b5830f03a2 0x2f4c06a818701c9 0x36cc013c71b0146) (w 0x1b9449e86a1163a 0x248400086df0dc6 0xc3c03f88c9025a 0x164439890f06d6)) (q (w 0x3a402e81d1077e 0x9a000c0030522 0x223201ac0a301a6 0x402cc8830c2a) (w 0x600185250006 0x276066809d0045 0x2741978017096d 0xc008804b0196))) (q (q (w 0x2631d80090786 0x5e02180450045 0x2409a80cb01b2 0x11408f800e8013) (w 0x8c02180d88147 0x2406580a3151a 0xc14880010096 0x10c09780d88013)) (q (w 0x12c06580a30046 0x400488cf0087 0x24021887e8013 0x266c3e340018002) (w 0xcbc05c88630fd6 0x49c08e80b30046 0x19c079815d01fe 0xac2004c02d09a6))))) (q (q (q (q (w 0x47405980230316 0x127c0578c85024e 0x2be269806701e6 0x2e4004831110c5) (w 0x574093811d0046 0x3cc269802d015e 0xa41888a148013 0x2bc048800908f2)) (q (w 0x33ca004c003005a 0x2600080090006 0x53400181230ba5 0x2dd407a40298296) (w 0x2b4009808b10ea 0x253c38d829f0536 0x1d1c3a7816d0dce 0x187c23c8c2d0ea2))) (q (q (w 0x50c0e885270052 0x41df85ef0012 0x88c2f28ba68013 0x20403986650b22) (w 0x2de405980b901ee 0x49c08e86410c32 0x17bc057802d02ba 0x1ec403380f311f2)) (q (w 0x68a009cb110006 0x1abc18e819508a2 0x5143f387650db2 0x243c48285c5188e) (w 0xa7c464826306d6 0x1b7c40e81d1020e 0x424187851f17ae 0x3aa014c7fb10e6)))) (q (q (q (w 0xdac3fd802908f2 0x24b4098402990e6 0xc3c0e882f304b6 0x1a8458e802680cf) (w 0x1b7c37186e5127a 0x1c5c08682c8804f 0xbcc14d813100ce 0x7441b58027020e)) (q (w 0x141c2b14027861e 0x232401387d700cf 0x23e4009802900fe 0xefc0048873121e) (w 0xc14880030002 0x162000c0030a4a 0xa4402180010006 0x338c3c440018006))) (q (q (w 0x764055400980aa 0x198c1da40138216 0x165a013c04f0492 0xa603680270242) (w 0x8c02cc11f006d 0x1fe06680df00db 0x12c06580cf0139 0xe7c30a81368103)) (q (w 0x2040a7408b8006 0x92400940918006 0x7403781210cd2 0x1642009c0950fb2) (w 0xcc00d87690182 0x1d4435287c7077e 0x1b200dc0030c3e 0x141c014801b01f2)))))) (q (q (q (q (q (w 0x20404a80cd0026 0x2d0422480848027 0x14342a985548037 0x6c4608c9d0182) (w 0x16200dc8c70066 0x6c022c023008a 0x3bc01a88c708aa 0x1c8c4a7871b0e7e)) (q (w 0x1d1c3a7874d0d4a 0xa4066861f0ea2 0x4c0e28149009e 0x127c31d83130246) (w 0x22c0488081077e 0x40408a150002 0xaa009c6130006 0x334022401b807e))) (q (q (w 0xc009827a8053 0x16d44d6800a8027 0x198c01385970242 0x4c291402b809e) (w 0xc62540138006 0x141c022c013006b 0x21cc13e88ea80b3 0x92036c7fb0102)) (q (w 0x13c014849f016e 0x402288db00da 0x322000c01300b2 0xc47c8013802a) (w 0x1fec0898ce8808b 0x223428387d70396 0x1fa02cc001002a 0x76c0328a7f00e6)))) (q (q (q (w 0xfc423587890686 0x232461987130aaa 0x22340e580590b1e 0x3cc28380150fae) (w 0x543d880010a2e 0x11430c800101ee 0x4c48d40598002 0x492009c00100b2)) (q (w 0x1a04441888d0c32 0xc00084b50026 0x1662c289048027 0x3dc0008013002a) (w 0x4c00a891a8027 0x11430c800101ee 0x203409240138002 0x744397406d896a))) (q (q (w 0x1be28b888d06d6 0x4c037861300d9 0x5407b40138002 0x4a4430807880db) (w 0x1b43d888730266 0x51c009800101ee 0x1be001813a80db 0x5403cc0031401)) (q (w 0x64403980288103 0x1ec3fd4085843e 0xc0c07f8ce880f7 0x21cc0e8804b010a) (w 0x4c040888d1242 0x184c009c00100da 0x4e00180131862 0x1b64468015111d))))) (q (q (q (q (w 0x2482040c2b50f61 0x1e4490408b8d7a 0x1c6038887280f3 0x1f5c01581c500f5) (w 0x22c00a85071236 0xae0358081096a 0x4a03dc5651235 0x2eb2009c0010056)) (q (w 0x4e4009402b8c1e 0x47c01540138006 0xc00e803f0036 0x21407180e08037) (w 0x26c0b38968803b 0x3f43fd81950326 0x22434584210f12 0x1d8435787250e7e))) (q (q (w 0x86410b87650ebe 0x145c2e28c29188e 0xdac17483bf0bde 0x241201fc1cb121e) (w 0x3fc01f808584c6 0x23244b1808302be 0x204079804500da 0x5428387d70026)) (q (w 0x72c192800101ee 0x3dc00a85070fae 0x403680130a2e 0x2f642f6875a807f) (w 0x4c000851703a2 0x4036803f06d6 0x23e412588fa807f 0x4401840458006)))) (q (q (q (w 0x241415b8a548063 0x145c03c80150062 0x1c403680110026 0x51c00084b5007e) (w 0x98c4ee88c88023 0x145c0878417120a 0x5428387d7038a 0xc400e80708063)) (q (w 0x425a80810116 0x4e4008806b0026 0x84c00040118006 0xc0a980018022) (w 0x4600188f90c26 0x600087830c2a 0x600086190021 0x15240c4808b00d9))) (q (q (w 0xc6c0174011896a 0x223403587b08027 0x460088782803b 0x112017c27304b5) (w 0x33c01440318c2a 0x23e409d8178807f 0x1ed2022c0010006 0x248a036c7a3000a)) (q (w 0x446d891b0352 0x5a203cc0450c2a 0x141c0a0819b0a32 0x1c43fd84f90226) (w 0x1e425a801500f6 0x11203cc00101ee 0x4fc05d40898c2a 0x1c310848f0c22)))))))) (q (q (q (q (q (q (w 0x236c49187b1093e 0x15ac2af839f0112 0x2a62048c0030002 0x93404b8025051e) (w 0x11c02686710242 0x141c01480c7006e 0x29406140378106 0xa3c59c841f090a)) (q (w 0x2b6c01b807300a2 0x20c0b1815d03ee 0x50403a88c912c6 0x1fec02984b5073e) (w 0x42838091002a 0x12d4040807109f2 0xde07b80790122 0x552023c00100d9))) (q (q (w 0x2fa028c11f01ce 0x1b600089230c52 0x13740af80511a1d 0xaa028c0530106) (w 0xae00180c70256 0x5403680510b21 0x15ac01b805d0102 0x9200ac00301ee)) (q (w 0x9632b808f1aca 0x7442e4835704b5 0x1a945f8802e806f 0x271c01b872b0db2) (w 0xbe0e8840505e6 0xbc01bc1010dc9 0x21c46485070fae 0x6a427c8b3d1236)))) (q (q (q (w 0x243c00a8013077e 0x248c46d88731242 0x1dfa017c0010112 0x1fec6c8805186d2) (w 0x14e0008923004a 0x2d202ec0890209 0xbcc2b689c708ea 0x34c2f5406d83a2)) (q (w 0x1c6c6bb85f90d1a 0x1b437186e50d42 0x34741f6805d18aa 0x43c48783bf03a2) (w 0x21cc490805300f6 0xbc00a80130112 0x186404489211b22 0x23452f4015808a))) (q (q (w 0x10c018402f8046 0x36a018c015073e 0xba022c04b0726 0x184c018402f802e) (w 0x48417e805e8063 0xc0c17f804107be 0x28c04c802f0322 0x248c017c0450096)) (q (w 0xe7c2b5855f002a 0x5600180010062 0xc60018001164d 0x13a2022c01500b1) (w 0x28c59c8b7f009a 0x2eb4647848f011a 0x2c4400380f30056 0x248c01680af093e))))) (q (q (q (q (w 0x400187b111b6 0x2414131839f0a92 0x158a003c089002a 0x23e40038087001a) (w 0x236c00a89051246 0x1e00180010112 0x23e42ec80bd0ac5 0x236c4918015120a)) (q (w 0x3600180010112 0xc044806711f1 0x236c01d89228057 0xb60008089001a) (w 0x1b040a88057138d 0xec08681028077 0xbcc50e871f0d4a 0x4c439890f077e))) (q (q (w 0x50c01580490fae 0x13e40438479000e 0x246c490802d1192 0xdc0008089001a) (w 0x3448d84f9010e 0x1c490802d1192 0x22409680010112 0x360448044800f)) (q (w 0xb604480150109 0xde23c811313b5 0x2c2c004c05b0011 0x1bdc179867b079e) (w 0x155c38f87170dce 0x11e407f81150222 0x23e401b87fb0396 0x84201dc003121e)))) (q (q (q (w 0x2aa4039807f0066 0x24f438d85550a1a 0x1b2436f86e50d6e 0x1fa019c1cb0ada) (w 0x2aa43c4807300ca 0x10cc2d48c591872 0x54482892311f2 0xc00087b101e6)) (q (w 0x65c62a8032808b 0x11e400a89050076 0xdc3fd80450396 0x24841df890f10e6) (w 0xe7c04688f90c32 0x1f5c49187b101e6 0x1c01688c90056 0xc044800d1236))) (q (q (w 0x2451840338002 0x1c5c37b88f9079e 0x2600184790aae 0x1fc11480a7003d) (w 0x15403080a9065e 0x2c413f8da88077 0x12615180a9197e 0x136079834319c5)) (q (w 0xec03f8401003d 0x1e240548049065e 0x19bc33d8689009a 0x1b9c34a873f0012) (w 0xbb42ab871f0e32 0x241407f81150222 0x11e43d880f3002a 0x1fec30c89210396)))))) (q (q (q (q (q (w 0x232401587d7006e 0x1c006891b005a 0xefc48788f910e6 0x2600180330112) (w 0x1e2428682a31471 0x9b405082ab0bae 0x544828923073e 0xce000891b0a92)) (q (w 0x8a43018467003d 0x4ac03f81191a1e 0x1b1c399803300e6 0x114004819718aa) (w 0x186449080370ff6 0xac3eb808d0396 0x246c01688c908f2 0xefc1cf80f3001a))) (q (q (w 0x5448288f9121e 0x1ec400388731246 0x2600080030112 0x1443fd80250ac5) (w 0x21cc009892311f2 0x400380090112 0x1a94031400d8006 0x43c38f86e70db2)) (q (w 0x155c534829b003f 0xb4464402583a2 0xd9c00f402d8112 0xac3eb8a1d004a) (w 0x3448d802d08f2 0x224439890f077e 0x1c00481d10026 0x1c01088ea800f)))) (q (q (q (w 0x23aa003c0030112 0xbc48440098032 0x3600180010abe 0x3c17e8041002d) (w 0xc41ef81210016 0x34113830305fe 0x1c0258015073e 0x1dc17e812a801b)) (q (w 0x10417e400f8236 0x12c01e800b0046 0x3c0218a850017 0xbfc1ef83950242) (w 0x248c48282270606 0x54003804b001a 0x248a003c001073e 0x360018001164e))) (q (q (w 0x34002813b01d9 0x3e0008003000e 0x1484007858f1191 0xc00385448027) (w 0xe4034877a802b 0x6b401484ad0962 0x35c02780fb022e 0x3400285ef0116)) (q (w 0x1c6c30c80010006 0x22ec189861f0e9e 0x4c0bc80f1008e 0x54035800d000a) (w 0x5603780030002 0x2fd4034838903e9 0xa412e84ad0962 0x3ec31081171676))))) (q (q (q (q (w 0x25d44908507009e 0x223400e8143001a 0x18640008003000e 0x17bc00a88f91192) (w 0x4e00185490026 0x246c01a809f004d 0x34003800f111a 0x3ec0c68b3a801f)) (q (w 0x22344ba8921009e 0x18640008003093e 0x1c2f788f9001a 0xdcc06240158006) (w 0x1f409e81f50b22 0x9745fa81210712 0x45c59d8029068e 0x25d4490804f0c42))) (q (q (w 0x24c446801b001a 0x1c00e814309c2 0x5430c80010006 0x3c2f7808911f2) (w 0xc2a480130812 0x3e001827b0003 0x3c309801101b9 0x340028001000e)) (q (w 0x23e40008008800b 0x2a000c003000a 0xbfc18183df0242 0x1602580a3044e) (w 0x157c01780d1007d 0xc0068001000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h20 h44 h58 h64 h81 h92 h106 h110 h116 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3981 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,Z1810,(R u116 Z2903 116)⟩,⟨⟨Z186,Z4070,Z186,Z186⟩,Z1154,Z2033,Z3333⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,(R (R Z1390 u92 92) u123 123),(R u110 Z2371 110),Z3668⟩,⟨(R Z695 u46 46),Z1585,(R u116 Z2677 116),Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4018 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u101 Z1890 101),(R u121 Z3132 121)⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,Z1198,(R u121 (R u106 Z2096 106) 121),Z3434⟩,⟨⟨Z544,(R Z4165 u124 124),Z544,Z544⟩,(R u85 Z1475 85),Z2394,Z3776⟩,⟨Z764,(R Z1628 u64 64),(R u101 (R u85 Z2745 85) 101),Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u110 (R u101 Z1939 101) 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,Z2205,Z3522⟩,⟨Z564,Z1520,Z2428,Z3830⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),Z2804,Z3946⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4052,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3300⟩,⟨⟨(R u106 Z489 106),Z4133,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1337 u92 92) u122 122),(R Z2274 u124 124),Z3615⟩,⟨(R Z616 u92 92),Z1553,Z2541,Z3884⟩,⟨Z811,Z1765,Z2849,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1818,(R u121 Z2941 121)⟩,⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),Z2046,Z3351⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,Z1395,(R u110 Z2375 110),Z3719⟩,⟨(R u110 Z710 110),Z1589,(R u116 Z2685 116),(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4022 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u101 Z1895 101),Z3155⟩,⟨⟨Z346,Z4094,Z346,Z346⟩,Z1213,(R u121 Z2109 121),Z3452⟩,⟨Z548,(R u85 Z1490 85),Z2409,Z3791⟩,⟨Z773,(R Z1632 u64 64),Z2765,Z3933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z3251⟩,⟨⟨(R u65 Z441 65),(R Z4111 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,(R Z2220 u123 123),Z3543⟩,⟨Z570,Z1532,Z2435,Z3860⟩,⟨Z792,(R u101 (R u65 Z1703 65) 101),Z2813,Z3951⟩⟩,⟨⟨⟨Z174,Z4057,Z174,Z174⟩,(R u85 Z1112 85),Z2009,(R Z3311 u124 124)⟩,⟨⟨Z496,Z4137,Z496,Z496⟩,Z1341,(R u101 Z2322 101),Z3620⟩,⟨Z645,Z1559,(R Z2592 u122 122),Z3896⟩,⟨Z817,Z1775,Z2855,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4001,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z929,(R (R Z1842 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z290,Z4078,Z290,Z290⟩,(R u85 Z1170 85),Z2053,Z3372⟩,⟨⟨Z528,(R Z4157 u124 124),Z528,Z528⟩,Z1401,Z2385,Z3756⟩,⟨Z724,Z1596,(R (R u116 Z2694 116) u124 124),Z3919⟩⟩,⟨⟨⟨Z87,(R Z4027 u20 20),Z87,Z87⟩,(R Z988 u81 81),(R u101 (R Z1904 u69 69) 101),(R u110 Z3192 110)⟩,⟨⟨Z378,(R Z4098 u124 124),Z378,Z378⟩,Z1217,(R u110 (R u106 Z2161 106) 110),Z3491⟩,⟨Z555,Z1503,Z2416,Z3817⟩,⟨Z779,Z1647,Z2790,(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R Z3260 u123 123)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u121 Z1271 121),(R u106 Z2251 106),Z3566⟩,⟨(R Z590 u44 44),Z1539,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3864⟩,⟨Z796,(R Z1737 u42 42),Z2824,Z3955⟩⟩,⟨⟨⟨Z178,Z4061,Z178,Z178⟩,(R u21 Z1131 21),Z2022,Z3318⟩,⟨⟨(R u106 Z500 106),Z4141,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1358,(R u110 (R u106 Z2361 106) 110),Z3649⟩,⟨Z660,Z1566,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3901⟩,⟨Z823,Z1788,Z2869,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4011 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u116 Z1861 116),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z322 u5 5),Z4084,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1190,Z2059,Z3417⟩,⟨⟨Z539,Z4161,Z539,Z539⟩,Z1410,Z2389,Z3761⟩,⟨Z756,Z1600,(R u37 (R u21 Z2710 21) 37),Z3924⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4031 u20 20) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u116 Z1031 116),(R u110 (R u101 Z1933 101) 110),(R Z3206 u122 122)⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,Z1221,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3506⟩,⟨Z559,Z1513,Z2424,Z3825⟩,⟨Z784,Z1656,Z2797,Z3941⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z3293⟩,⟨⟨Z476,Z4129,Z476,Z476⟩,Z1288,Z2258,Z3579⟩,⟨(R Z612 u92 92),Z1543,(R u110 Z2477 110),Z3875⟩,⟨Z806,(R u106 Z1755 106),Z2837,Z3959⟩⟩,⟨⟨⟨Z182,Z4065,Z182,Z182⟩,(R u21 Z1142 21),Z2028,Z3323⟩,⟨⟨(R u106 Z504 106),(R Z4145 u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1366 u59 59),(R u110 (R u106 Z2367 106) 110),Z3658⟩,⟨Z671,Z1580,Z2639,Z3906⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,(R (R Z2885 u52 52) u64 64),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,Z1811,Z2909⟩,⟨⟨Z187,Z4071,Z187,Z187⟩,(R u85 Z1156 85),Z2042,Z3337⟩,⟨⟨Z515,Z4150,Z515,Z515⟩,(R (R Z1391 u92 92) u123 123),(R u110 (R u106 Z2372 106) 110),Z3670⟩,⟨(R Z697 u46 46),Z1586,(R u116 Z2679 116),Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4019 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z335,Z4090,Z335,Z335⟩,Z1202,(R u121 (R u106 Z2100 106) 121),Z3437⟩,⟨⟨Z545,(R Z4166 u124 124),Z545,Z545⟩,(R u85 Z1482 85),Z2399,Z3784⟩,⟨Z767,(R Z1629 u64 64),(R u101 (R u85 Z2746 85) 101),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u110 (R u101 Z1940 101) 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4108,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1226,Z2214,Z3524⟩,⟨Z565,Z1525,Z2429,Z3831⟩,⟨Z789,(R u37 (R u1 Z1672 1) 37),Z2806,Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4053,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3305⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,(R (R Z1338 u92 92) u122 122),(R u110 (R u101 Z2304 101) 110),Z3616⟩,⟨(R Z617 u92 92),Z1554,(R (R Z2564 u49 49) u52 52),Z3885⟩,⟨Z813,Z1770,Z2850,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1825,(R u121 Z2942 121)⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,(R u85 Z1167 85),Z2047,Z3352⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,Z1397,(R u110 Z2379 110),Z3721⟩,⟨(R u110 Z713 110),Z1591,(R u116 Z2686 116),Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4024 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1896 101),Z3158⟩,⟨⟨(R Z349 u69 69),Z4095,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1214,(R u110 (R u106 Z2154 106) 110),Z3454⟩,⟨Z550,(R u85 Z1493 85),Z2413,Z3792⟩,⟨Z775,Z1634,Z2767,Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z3257⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1232,(R Z2221 u123 123),Z3545⟩,⟨(R Z587 u44 44),Z1533,Z2444,Z3861⟩,⟨Z793,(R u101 (R u65 Z1704 65) 101),Z2814,Z3952⟩⟩,⟨⟨⟨Z175,Z4058,Z175,Z175⟩,Z1128,Z2011,(R Z3315 u124 124)⟩,⟨⟨Z497,(R Z4138 u124 124),Z497,Z497⟩,Z1346,(R u110 (R u106 Z2356 106) 110),Z3632⟩,⟨Z647,Z1560,Z2594,Z3897⟩,⟨Z820,Z1782,Z2856,Z3969⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R Z932 u81 81),(R (R Z1843 u44 44) u52 52),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z292,Z4079,Z292,Z292⟩,(R u85 Z1171 85),Z2056,Z3384⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,Z1404,Z2386,Z3758⟩,⟨Z747,Z1597,(R (R u116 Z2695 116) u124 124),Z3920⟩⟩,⟨⟨⟨Z88,(R Z4028 u20 20),Z88,Z88⟩,Z1016,Z1905,(R u110 Z3198 110)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,Z1218,(R (R u106 Z2167 106) u122 122),Z3500⟩,⟨Z556,Z1504,Z2418,Z3820⟩,⟨Z780,(R Z1653 u92 92),Z2793,Z3938⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R Z3262 u123 123)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u121 Z1274 121),(R u106 Z2253 106),Z3570⟩,⟨(R Z591 u44 44),Z1540,(R (R Z2459 u46 46) u64 64),Z3866⟩,⟨Z797,(R u106 Z1749 106),Z2829,Z3956⟩⟩,⟨⟨⟨Z179,(R Z4062 u124 124),Z179,Z179⟩,(R u21 Z1133 21),Z2023,Z3319⟩,⟨⟨(R u106 Z501 106),Z4142,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1363 u25 25) u59 59),(R u110 (R u106 Z2362 106) 110),Z3651⟩,⟨(R Z668 u69 69),Z1571,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3902⟩,⟨Z824,Z1791,(R (R Z2880 u52 52) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4013,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z957 u20 20),Z1866,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z323 u5 5),Z4085,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1191,Z2062,Z3427⟩,⟨⟨Z541,(R Z4162 u124 124),Z541,Z541⟩,Z1413,Z2390,Z3762⟩,⟨Z757,Z1601,(R u37 (R u21 Z2716 21) 37),Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u116 Z1034 116),(R u101 Z1934 101),Z3211⟩,⟨⟨Z404,Z4104,Z404,Z404⟩,Z1222,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3517⟩,⟨Z560,Z1514,Z2425,Z3826⟩,⟨Z785,(R Z1657 u92 92),Z2798,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z154,Z4049,Z154,Z154⟩,(R u85 Z1105 85),(R u101 Z1988 101),Z3294⟩,⟨⟨(R Z484 u42 42),(R Z4130 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1309 u25 25),(R u106 Z2262 106),Z3602⟩,⟨Z613,Z1544,Z2486,Z3880⟩,⟨Z808,(R u106 Z1756 106),Z2840,Z3960⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,(R u21 Z1143 21),Z2029,Z3325⟩,⟨⟨(R u106 Z505 106),Z4146,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1367 u25 25) u59 59),(R u110 (R u106 Z2368 106) 110),Z3661⟩,⟨Z692,Z1582,(R Z2646 u123 123),Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,Z2889,(R Z3978 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3985,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,Z1813,(R u121 Z2939 121)⟩,⟨⟨Z191,Z4072,Z191,Z191⟩,(R u85 Z1157 85),Z2044,Z3339⟩,⟨⟨Z516,(R Z4151 u124 124),Z516,Z516⟩,(R (R Z1392 u92 92) u123 123),(R u110 (R u106 Z2373 106) 110),Z3689⟩,⟨Z702,Z1587,(R u116 Z2680 116),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1892 101),(R u121 Z3143 121)⟩,⟨⟨Z336,Z4092,Z336,Z336⟩,(R Z1203 u20 20),(R u121 Z2102 121),Z3439⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,(R u85 Z1487 85),Z2401,Z3787⟩,⟨Z771,(R Z1630 u64 64),Z2753,Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R Z2217 u123 123),Z3525⟩,⟨Z566,Z1527,Z2430,Z3854⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2811,Z3948⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R u85 Z1110 85),(R u101 Z1999 101),Z3306⟩,⟨⟨(R u106 Z492 106),Z4135,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1339 u122 122),(R u110 (R u101 Z2310 101) 110),Z3618⟩,⟨Z621,Z1557,(R u116 Z2583 116),Z3886⟩,⟨Z814,Z1773,Z2851,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3997,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,Z1831,(R u121 Z2943 121)⟩,⟨⟨Z285,(R Z4076 u124 124),Z285,Z285⟩,(R u85 Z1168 85),Z2048,Z3353⟩,⟨⟨Z520,Z4155,Z520,Z520⟩,Z1398,Z2382,Z3724⟩,⟨(R u110 Z715 110),Z1592,(R u116 Z2689 116),Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4025 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u101 Z1898 101),(R u58 Z3176 58)⟩,⟨⟨(R Z352 u69 69),Z4096,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1215,(R u110 (R u106 Z2156 106) 110),Z3458⟩,⟨Z551,Z1496,Z2414,Z3810⟩,⟨Z776,Z1642,Z2768,Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1969 37),(R Z3258 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),(R Z2222 u123 123),Z3546⟩,⟨(R Z588 u44 44),Z1537,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3862⟩,⟨Z794,Z1712,Z2815,Z3953⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,Z1129,Z2016,(R Z3316 u124 124)⟩,⟨⟨(R u106 Z498 106),Z4139,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1347,(R u110 Z2358 110),Z3635⟩,⟨Z648,Z1562,Z2613,Z3898⟩,⟨Z821,Z1785,Z2858,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,Z936,(R (R Z1844 u44 44) u52 52),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4080,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2057,Z3399⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,Z1406,Z2387,Z3759⟩,⟨Z749,Z1598,(R (R u116 Z2699 116) u124 124),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4029 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1022 116),(R u37 Z1908 37),(R u110 Z3200 110)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,Z1219,Z2170,Z3501⟩,⟨Z557,Z1511,Z2420,Z3821⟩,⟨Z781,(R Z1654 u92 92),Z2794,Z3939⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R Z3263 u123 123)⟩,⟨⟨Z470,Z4127,Z470,Z470⟩,(R u121 Z1277 121),Z2254,Z3572⟩,⟨Z596,Z1541,(R (R Z2460 u44 44) u64 64),Z3868⟩,⟨Z804,(R u106 Z1752 106),Z2830,Z3957⟩⟩,⟨⟨⟨Z180,Z4063,Z180,Z180⟩,(R u21 Z1140 21),Z2025,Z3321⟩,⟨⟨Z502,Z4143,Z502,Z502⟩,(R (R Z1364 u25 25) u59 59),(R u110 Z2365 110),Z3652⟩,⟨(R Z669 u69 69),Z1572,(R (R Z2619 u52 52) u59 59),Z3903⟩,⟨Z825,Z1796,(R (R Z2881 u52 52) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z331,Z4086,Z331,Z331⟩,Z1196,Z2063,Z3432⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R u21 Z1449 21),Z2391,Z3763⟩,⟨Z761,Z1603,(R u101 (R u85 Z2736 85) 101),Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4033 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1036 u92 92),(R u101 Z1935 101),Z3231⟩,⟨⟨Z405,Z4105,Z405,Z405⟩,Z1223,(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨Z561,Z1515,Z2426,Z3828⟩,⟨Z786,(R Z1658 u92 92),Z2802,Z3944⟩⟩,⟨⟨⟨Z156,Z4050,Z156,Z156⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z3298⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1319,(R u106 Z2264 106),Z3613⟩,⟨(R Z614 u92 92),Z1545,(R u121 Z2516 121),Z3881⟩,⟨Z809,(R u106 Z1758 106),Z2841,Z3961⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,(R u21 Z1144 21),Z2030,Z3327⟩,⟨⟨Z506,Z4147,Z506,Z506⟩,Z1384,(R u110 Z2369 110),Z3663⟩,⟨(R Z693 u46 46),Z1583,(R u116 Z2674 116),Z3909⟩,⟨Z883,Z1808,(R u116 Z2890 116),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,Z923,Z1814,(R u121 Z2940 121)⟩,⟨⟨Z247,Z4073,Z247,Z247⟩,(R u85 Z1159 85),Z2045,Z3341⟩,⟨⟨Z517,Z4152,Z517,Z517⟩,(R Z1393 u123 123),(R u110 (R u106 Z2374 106) 110),Z3716⟩,⟨(R u110 Z706 110),Z1588,(R u116 Z2683 116),Z3914⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4021 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u101 Z1894 101),(R u121 Z3144 121)⟩,⟨⟨Z344,Z4093,Z344,Z344⟩,(R Z1205 u20 20),(R u121 Z2106 121),Z3451⟩,⟨Z547,(R u85 Z1488 85),Z2408,Z3789⟩,⟨Z772,(R Z1631 u64 64),Z2764,Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z1958,Z3247⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,(R Z2219 u123 123),Z3540⟩,⟨Z567,Z1530,Z2432,Z3858⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2812,Z3949⟩⟩,⟨⟨⟨Z173,Z4056,Z173,Z173⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3310⟩,⟨⟨(R u106 Z495 106),Z4136,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1340 u92 92) u122 122),(R u110 (R u101 Z2311 101) 110),Z3619⟩,⟨Z622,Z1558,Z2586,Z3895⟩,⟨Z815,Z1774,Z2852,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3999,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R (R Z1839 u44 44) u52 52),(R u121 Z2944 121)⟩,⟨⟨Z287,Z4077,Z287,Z287⟩,(R u85 Z1169 85),Z2050,Z3359⟩,⟨⟨Z522,(R Z4156 u124 124),Z522,Z522⟩,Z1400,Z2383,Z3752⟩,⟨Z718,Z1595,(R u116 Z2692 116),Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z985 u81 81),(R u101 Z1901 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z353,(R Z4097 u124 124),Z353,Z353⟩,Z1216,(R u106 Z2158 106),Z3467⟩,⟨Z554,Z1500,Z2415,Z3816⟩,⟨Z777,Z1646,Z2778,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u37 Z1970 37),(R Z3259 u123 123)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u121 Z1268 121),(R u106 Z2250 106),Z3564⟩,⟨(R Z589 u44 44),Z1538,(R (R Z2457 u44 44) u46 46),Z3863⟩,⟨Z795,Z1728,Z2823,Z3954⟩⟩,⟨⟨⟨Z177,Z4060,Z177,Z177⟩,(R u21 Z1130 21),Z2019,Z3317⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,Z1349,(R u110 Z2359 110),Z3645⟩,⟨Z656,Z1563,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3900 u20 20)⟩,⟨Z822,Z1787,Z2859,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u116 Z1852 116),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,Z2058,Z3415⟩,⟨⟨Z538,Z4160,Z538,Z538⟩,Z1407,Z2388,Z3760⟩,⟨Z751,Z1599,Z2700,Z3923⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u116 Z1028 116),(R u37 Z1911 37),(R u110 Z3204 110)⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,Z1220,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3505⟩,⟨Z558,Z1512,Z2421,Z3823⟩,⟨Z783,(R Z1655 u92 92),Z2796,Z3940⟩⟩,⟨⟨⟨Z150,(R Z4047 u124 124),Z150,Z150⟩,(R u85 Z1103 85),(R u101 Z1986 101),Z3292⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,(R Z1282 u81 81),Z2256,Z3575⟩,⟨Z600,Z1542,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3874⟩,⟨Z805,(R u106 Z1753 106),Z2832,(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z181,Z4064,Z181,Z181⟩,(R u21 Z1141 21),Z2026,Z3322⟩,⟨⟨(R u106 Z503 106),Z4144,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1365 u25 25) u59 59),(R u110 (R u106 Z2366 106) 110),Z3654⟩,⟨(R Z670 u69 69),Z1573,(R u116 Z2630 116),Z3905⟩,⟨Z827,Z1798,(R (R Z2884 u52 52) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4017 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,(R u101 Z1889 101),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z333,Z4087,Z333,Z333⟩,Z1197,(R u121 (R u106 Z2093 106) 121),Z3433⟩,⟨⟨Z543,Z4164,Z543,Z543⟩,(R u21 Z1461 21),Z2392,Z3764⟩,⟨Z762,Z1606,(R u101 (R u85 Z2742 85) 101),Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1936 101) 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,Z1224,(R (R Z2196 u41 41) u59 59),Z3521⟩,⟨Z563,Z1516,Z2427,Z3829⟩,⟨Z787,Z1659,Z2803,Z3945⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,(R u85 Z1107 85),(R u101 Z1996 101),Z3299⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,(R (R Z1336 u92 92) u122 122),Z2267,Z3614⟩,⟨(R Z615 u92 92),Z1550,(R Z2537 u81 81),Z3883⟩,⟨Z810,Z1761,Z2842,(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,(R u21 Z1145 21),Z2031,Z3328⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R (R Z1389 u92 92) u123 123),(R u110 Z2370 110),Z3665⟩,⟨(R Z694 u46 46),Z1584,(R u116 Z2676 116),Z3910⟩,⟨(R Z906 u20 20),Z1809,(R u116 Z2902 116),Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
