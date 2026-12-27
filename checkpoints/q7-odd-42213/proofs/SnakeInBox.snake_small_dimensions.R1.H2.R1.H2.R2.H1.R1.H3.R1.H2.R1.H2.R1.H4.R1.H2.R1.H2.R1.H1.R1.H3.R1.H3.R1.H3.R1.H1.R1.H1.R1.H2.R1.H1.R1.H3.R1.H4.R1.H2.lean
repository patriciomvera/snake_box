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
private def s2722802 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 11879653513) (lf 53331750363153) (lf 3490073)) (node (lf 87420906365063) (lf 103915996995733) (lf 2072781) (lf 3285391)) (node (lf 118208171548823) (lf 69823350956079) (lf 1974503) (lf 126454307012636)) (node (lf 18144022437905) (lf 56630687948871) (lf 2097368) (lf 138550545711156))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 14564352149) (lf 3211569)) (node (lf 1543675923) (lf 104465887019174) (lf 123710025195735) (lf 3506559)) (node (lf 31337759301641) (lf 140200551866527) (lf 2056427) (lf 125354929586206)) (node (lf 88521357631641) (lf 13490512009) (lf 1720444884026638398) (lf 13087801408))) (node (node (lf 13355786375) (lf 12819226767) (lf 999917878962176150) (lf 3522881)) (node (lf 99516071190675) (lf 35738222026805) (lf 9371954918370892693662) (lf 138548129792016)) (node (lf 972865490711117960) (lf 141300197744817) (lf 69826438291535) (lf 15435874339)) (node (lf 8265006124671624773784) (lf 1679437) (lf 141304358904033) (lf 15033983072))) (node (node (lf 110511187370119) (lf 97318390276241) (lf 14564270233) (lf 3490135)) (node (lf 30238247673875) (lf 106115557138589) (lf 15906676933) (lf 10201423896)) (node (lf 10537312397) (lf 1859779) (lf 16175194349) (lf 1925288)) (node (lf 10846928735012479320070) (lf 14027448463) (lf 3260675) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 138553498501216) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 132506252353743) (lf 3440925)) (node (lf 113810124972175) (lf 103366241173652) (lf 1135030266031079580) (lf 3506545)) (node (lf 100615985488019) (lf 96111964126363120197550110) (lf 1876169) (lf 138548935098396)) (node (lf 53328528793617) (lf 118210990497927) (lf 17114816699) (lf 13087719478))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 1613973) (lf 3522869)) (node (lf 14161191059) (lf 35737953558581) (lf 140202833862863) (lf 86871082516496)) (node (lf 10330428896601853558792) (lf 140200551768223) (lf 68727060930637) (lf 131951999451166)) (node (lf 106113677910169) (lf 647245) (lf 140204578693311) (lf 125357211287616))) (node (node (lf 11208417415) (lf 1450033) (lf 15101272279) (lf 3293511)) (node (lf 12147925139) (lf 68723839311925) (lf 193520556818464) (lf 10200834072)) (node (lf 87421711769747) (lf 141300197728417) (lf 140203773452463) (lf 17046683683)) (node (lf 319523) (lf 1712333) (lf 17249050817) (lf 15436636262))) (node (node (lf 110511187370117) (lf 132503030800529) (lf 1794139) (lf 3375457)) (node (lf 30238247673863) (lf 103915996946589) (lf 61029808136231) (lf 139648178307096)) (node (lf 86441664369572614550798358) (lf 55530236715013) (lf 17248952529) (lf 100067638165556)) (node (lf 127005338443943) (lf 16040845519) (lf 3449251) (lf 131954818023496)))) (node (node (node (node (lf 106662426886276) (lf 15772450916) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 132506252353681) (lf 3211559)) (node (lf 26939175854089) (lf 1499191) (lf 53332690001999) (lf 3187075)) (node (lf 118208171532423) (lf 106115691372719) (lf 16174882985) (lf 98966650126366)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 17249050875) (lf 125356540198966))) (node (node (node (lf 1105927) (lf 139654083887216) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 188022797295638) (lf 3522871)) (node (lf 1220629) (lf 4228358203) (lf 140202699612319) (lf 13087408144)) (node (lf 88520954929289) (lf 9371810785588483047582) (lf 8855504637150434525356) (lf 12080021539)) (node (lf 88521223381137) (lf 1679555) (lf 1153061708313116862) (lf 131954281152576))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 123709622509769) (lf 3490121)) (node (lf 99516071190661) (lf 68723570745373) (lf 15101321433) (lf 105563317338136)) (node (lf 981886983952629915) (lf 1153027620231053472) (lf 8855513644349823500462) (lf 1376323)) (node (lf 125906229469349) (lf 1679501) (lf 17248821441) (lf 16107044931))) (node (node (lf 7379454317793297612932) (lf 12282405043) (lf 1843419) (lf 3490145)) (node (lf 47832447049751) (lf 9298023808194401632412) (lf 196819494158374) (lf 100066027552796)) (node (lf 122608365609119) (lf 13490495621) (lf 2056371) (lf 109963242962996)) (node (lf 127005875364007) (lf 1712209) (lf 3211529) (lf 125358687682646)))) (node (node (node (node (lf 2483134469) (lf 15435915366) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 1728659) (lf 3244331)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 69825498701855) (lf 3359103)) (node (lf 7895918115861830975622) (lf 140200686117039) (lf 909419) (lf 13087522846)) (node (lf 35736342700049) (lf 1477220814650114056) (lf 2089087) (lf 131953610063926))) (node (node (lf 4765048839) (lf 16040468655) (lf 122610110882003) (lf 3375425)) (node (lf 29139004497941) (lf 16845889723) (lf 140202699514015) (lf 125353990062096)) (node (lf 7969714099905612644488) (lf 11806208975238511067168) (lf 62129856897103) (lf 13422362659)) (node (lf 106113677861009) (lf 1925327) (lf 141304359002305) (lf 13423370312))) (node (node (lf 9739988966106397196292) (lf 106114751783057) (lf 14564384921) (lf 3359055)) (node (lf 10537312389) (lf 139101174472891) (lf 9445746397715736690848) (lf 117657945423896)) (node (lf 10478020867438799912972) (lf 581699) (lf 1657386792662171728) (lf 15033761888)) (node (lf 1026915284316102788) (lf 100949364644900102929432590) (lf 3187075) (lf 17046683715))) (node (node (lf 112710479126669) (lf 12282388627) (lf 1843405) (lf 3424615)) (node (lf 100615582834835) (lf 35738356211759) (lf 16040911015) (lf 109961632350236)) (node (lf 1318945) (lf 47834058006599) (lf 1024101) (lf 126455917625396)) (node (lf 11342766245) (lf 53331750395977) (lf 3375385) (lf 131955757547606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033262176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 62127843385361) (lf 3522841)) (node (lf 96216999387271) (lf 99517816152213) (lf 1679517) (lf 3375473)) (node (lf 100615582834823) (lf 69823350956063) (lf 1892553) (lf 10469859356)) (node (lf 35736342749209) (lf 56630687883271) (lf 17114833147) (lf 139650057355316))) (node (node (node (lf 13221568645) (lf 16107044971) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 1728709) (lf 3244337)) (node (lf 1812111379) (lf 104465887019158) (lf 123710025162959) (lf 3539327)) (node (lf 84626873552489231146975240) (lf 105015642808479) (lf 1941613) (lf 126454441230366)) (node (lf 88521357631633) (lf 14027399365) (lf 1720444884026638398) (lf 109964048269376))) (node (node (lf 10134610055) (lf 16040583343) (lf 972895731106496662) (lf 3547567)) (node (lf 10268876947) (lf 35738222026781) (lf 1843297) (lf 139647641436176)) (node (lf 17044376608787) (lf 141300197744801) (lf 140203907735759) (lf 1925155)) (node (lf 8265006124671624773776) (lf 5436448781) (lf 141304358904001) (lf 15301640259))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 1777817) (lf 3539287)) (node (lf 47830433718291) (lf 139101174472885) (lf 15906676901) (lf 15771828248)) (node (lf 6936696433977169445004) (lf 1613893) (lf 132507192107185) (lf 16107503728)) (node (lf 10847144907794593103878) (lf 14966972615) (lf 3293443) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 123709085573265) (lf 3522845)) (node (lf 113810124955783) (lf 99517749035156) (lf 1826911) (lf 3539313)) (node (lf 118208171532435) (lf 106115691405495) (lf 1876137) (lf 139648446742556)) (node (lf 53330676293663) (lf 127008023109831) (lf 9372081034554964132026) (lf 109963377180726))) (node (node (node (lf 11074183301) (lf 17046683755) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 118761350267028) (lf 3359031)) (node (lf 12013723795) (lf 31339772813337) (lf 140202833862815) (lf 11275468816)) (node (lf 10330428900450345598984) (lf 7084410014100092207262) (lf 68727060930605) (lf 138549069316126)) (node (lf 123705863954585) (lf 745549) (lf 1153061709118554334) (lf 126456722931776))) (node (node (lf 13355901063) (lf 62126769446959) (lf 14564384969) (lf 3375433)) (node (lf 86321931657349) (lf 35738221912093) (lf 1585320401457250336) (lf 11275534360)) (node (lf 102815008792731) (lf 869299194305052832) (lf 140203773255855) (lf 12080971828)) (node (lf 10773348923200854310916) (lf 14027432077) (lf 141304224686273) (lf 1925187))) (node (node (lf 92919001391241) (lf 7084346957107568115856) (lf 190221820583962) (lf 3408225)) (node (lf 47830433718279) (lf 139100905971885) (lf 196819964190790) (lf 86871887822876)) (node (lf 86441664369572614550765582) (lf 11953940561512599404548) (lf 9445818464107209818288) (lf 105565196386356)) (node (lf 100616656707719) (lf 14966972559) (lf 3514795) (lf 138551887888456)))) (node (node (node (node (lf 872488965) (lf 131956697071716) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 8855446076609906966728) (lf 3227943)) (node (lf 26939175837705) (lf 34638307581975) (lf 69825498701911) (lf 3219847)) (node (lf 118209782210711) (lf 106115691372703) (lf 1646761) (lf 100066161770526)) (node (lf 35736342732817) (lf 1646665) (lf 141304224768189) (lf 126456051843126))) (node (node (node (lf 1543577607) (lf 139654889193596) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 188022327394326) (lf 3277117)) (node (lf 15944596496403) (lf 4228341787) (lf 140202699579599) (lf 109960827043856)) (node (lf 119307280507017) (lf 1581121) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 106113677893785) (lf 1794253) (lf 1148555359906676926) (lf 138551351017536))) (node (node (lf 40133852209159) (lf 11216124826914795126800) (lf 15101272279) (lf 3244363)) (node (lf 10268876933) (lf 95509714816837451367415836) (lf 17248821471) (lf 10201096216)) (node (lf 981886983818403986) (lf 1153027620096835744) (lf 1974385) (lf 1597608)) (node (lf 99517413499013) (lf 1695823) (lf 141303419248833) (lf 16107724912))) (node (node (lf 1155085) (lf 12550840499) (lf 15101288605) (lf 3514795)) (node (lf 47832446984199) (lf 1564735) (lf 1612349146650951718) (lf 105563585773596)) (node (lf 8191210140627843104910) (lf 15369543813) (lf 1859763) (lf 117659824472116)) (node (lf 127005875298439) (lf 53331750412361) (lf 3293455) (lf 126458199326806)))) (node (node (node (node (lf 4630618117) (lf 15772467302) (lf 4630618117) (lf 4630618117)) (lf 11879686285) (lf 14698602707) (lf 3260715)) (node (lf 7674638256168252850316) (lf 11437260579666835849238) (lf 69825364451415) (lf 3383707)) (node (lf 7896026205551422750854) (lf 140200686117023) (lf 1941739) (lf 109961766567966)) (node (lf 53328528744465) (lf 1477224663142154248) (lf 210015244632158) (lf 138550679928886))) (node (node (lf 9597689991) (lf 12819226791) (lf 122610110881943) (lf 3408193)) (node (lf 29138736029701) (lf 16845856923) (lf 8265145767599913156766) (lf 126453501706256)) (node (lf 972865490711134356) (lf 11806208974138999439392) (lf 62129856897071) (lf 14362001443)) (node (lf 123705863905425) (lf 1794243) (lf 17249067249) (lf 14362001475))) (node (node (lf 84122371432583) (lf 132504104607919) (lf 1843417) (lf 3359063)) (node (lf 12147990677) (lf 103916399665309) (lf 1053968771944571074) (lf 123155503644696)) (node (lf 10537361549) (lf 1614019) (lf 1657386792662171696) (lf 15302197348)) (node (lf 1368103) (lf 14027448519) (lf 3195139) (lf 17047249022))) (node (node (lf 918828892453707908) (lf 1482805) (lf 2072801) (lf 3457383)) (node (lf 118207768879251) (lf 35738356211743) (lf 15503777959) (lf 117658213859356)) (node (lf 18144022470681) (lf 56630151028807) (lf 1024053) (lf 12080472116)) (node (lf 11879653543) (lf 62127843418185) (lf 3408153) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 62128917192721) (lf 3375389)) (node (lf 113809185431687) (lf 103915996881045) (lf 2072733) (lf 3457393)) (node (lf 118207768879239) (lf 69823216705591) (lf 1892521) (lf 15771861020)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 16980598971) (lf 105565330604086))) (node (node (node (lf 10000375941) (lf 16108052592) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 1728661) (lf 3391797)) (node (lf 1812127763) (lf 100617260679318) (lf 140202833862871) (lf 83572547584016)) (node (lf 10330320810210796666888) (lf 140200551833775) (lf 68727060930661) (lf 10604077086)) (node (lf 106113677910173) (lf 13490495625) (lf 141304358985951) (lf 117660629778496))) (node (node (lf 11208351879) (lf 16040452239) (lf 999917878962077846) (lf 3178821)) (node (lf 99516339626131) (lf 35738221977645) (lf 193520556818512) (lf 85772107743256)) (node (lf 32437673631771) (lf 106115557105825) (lf 140203907735727) (lf 16107044899)) (node (lf 8265006124671490523280) (lf 7315497029) (lf 17249050865) (lf 15302418532))) (node (node (lf 92918464454789) (lf 132504104607917) (lf 123709622395033) (lf 3359067)) (node (lf 30238650343447) (lf 106115557073053) (lf 15369543845) (lf 131951596797976)) (node (lf 1302559) (lf 55530505183301) (lf 17248952557) (lf 16912810108)) (node (lf 100617059377319) (lf 16040714439) (lf 3326211) (lf 13422649416)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 132505178595473) (lf 3522847)) (node (lf 113811198828687) (lf 846776247694688404) (lf 53332690034775) (lf 3252619)) (node (lf 118209782145171) (lf 106115691405471) (lf 1974473) (lf 10603487262)) (node (lf 18143888220177) (lf 118211393151111) (lf 2072701) (lf 117659958689846))) (node (node (node (lf 13221666949) (lf 17047576702) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 1761367) (lf 3424567)) (node (lf 14161207443) (lf 35737953558553) (lf 140202699612375) (lf 105562780467216)) (node (lf 10330428900450345582600) (lf 9371810785588751548574) (lf 139104396091565) (lf 139648580960286)) (node (lf 106113677910161) (lf 12175328519692063703106) (lf 1153061709118554302) (lf 12885778496))) (node (node (lf 13356032135) (lf 62126769446957) (lf 1777879) (lf 3424585)) (node (lf 99516339658901) (lf 68723839311917) (lf 1585320401457250336) (lf 98966247473176)) (node (lf 120407194837147) (lf 1153027620231151792) (lf 9372026984762366017742) (lf 12215189558)) (node (lf 99517413531813) (lf 1679557) (lf 17248952545) (lf 1597547))) (node (node (lf 110511187435657) (lf 8855301943827497320616) (lf 1827035) (lf 3440993)) (node (lf 47832447000599) (lf 139100905971869) (lf 196819964190758) (lf 11275567132)) (node (lf 105014166282391) (lf 13758963909) (lf 2056419) (lf 12080144436)) (node (lf 127005875314855) (lf 16040714383) (lf 3547567) (lf 139651399532616)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 7315234829) (lf 1761491) (lf 3309863)) (node (lf 6493974569610265067656) (lf 1396149973103861798) (lf 53332690001951) (lf 3391869)) (node (lf 118209782145159) (lf 140200686117047) (lf 1080990369708572840) (lf 105563719991326)) (node (lf 53328528777233) (lf 40136939708425) (lf 17249050813) (lf 12214689846))) (node (node (lf 2617319431) (lf 11879702695) (lf 1540282755446259734) (lf 3244351)) (node (lf 29138736029715) (lf 12819341499) (lf 122609976598687) (lf 117657408552976)) (node (lf 88520954912905) (lf 11806208975238779568160) (lf 1957999) (lf 12885426211)) (node (lf 123705863938201) (lf 1695939) (lf 17249067261) (lf 139650862661696))) (node (node (lf 40133852209157) (lf 106114751783081) (lf 123709622509721) (lf 3293515)) (node (lf 12147957909) (lf 106115557187765) (lf 141302345490593) (lf 13087473688)) (node (lf 1286173) (lf 1597507) (lf 62129856716849) (lf 13423149128)) (node (lf 125906229502117) (lf 5302181903) (lf 9482770506746634698944) (lf 16912449603))) (node (node (lf 86321394720901) (lf 12148170899) (lf 2072795) (lf 3539297)) (node (lf 84023517546408279781031942) (lf 35738356244535) (lf 15504007335) (lf 10469531676)) (node (lf 8191210140627843072142) (lf 8412634141899923931268) (lf 1728691) (lf 123157382692916)) (node (lf 819750800968704134) (lf 62127843434569) (lf 3326223) (lf 14362173526)))) (node (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 14430134419) (lf 3309867)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 69825364418639) (lf 3441023)) (node (lf 1253401) (lf 105015911309471) (lf 1958123) (lf 117658348077086)) (node (lf 53330676293657) (lf 1477224663142137864) (lf 210015244632126) (lf 139650191573046))) (node (node (lf 10134560903) (lf 11745419407) (lf 119311441649815) (lf 3440961)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 9371954918371161194654) (lf 15771762704)) (node (lf 972861642219094152) (lf 106115691421873) (lf 69826572574799) (lf 15033172003)) (node (lf 123708011454617) (lf 1925339) (lf 17249067233) (lf 14362894422))) (node (node (lf 92918464454791) (lf 132503030849681) (lf 15101272217) (lf 3424599)) (node (lf 12147925125) (lf 139100906021045) (lf 1876069) (lf 125354526933016)) (node (lf 12684861595) (lf 1630403) (lf 1657386792661942320) (lf 15436415078)) (node (lf 56628540203047) (lf 14966989007) (lf 3227907) (lf 117661166649416))) (node (node (lf 1171471) (lf 11363464596172608667668) (lf 1843357) (lf 3506535)) (node (lf 87421443301511) (lf 69823350956087) (lf 1071983720075411622) (lf 123155772080156)) (node (lf 35736342749213) (lf 56630687899719) (lf 827445) (lf 15772057652)) (node (lf 11342766217) (lf 62128917192781) (lf 3424537) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 114912858284177) (lf 3391773)) (node (lf 96217938927759) (lf 103366241173668) (lf 16980222109) (lf 3482023)) (node (lf 118209782161559) (lf 69823216672799) (lf 1974501) (lf 131951865233436)) (node (lf 35736342749201) (lf 118211393167559) (lf 17114816731) (lf 12214362166))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 1777813) (lf 3424565)) (node (lf 10134659219) (lf 104465886920854) (lf 123710025162911) (lf 85771570872336)) (node (lf 10330428900450345598996) (lf 140200551833759) (lf 62129722662989) (lf 15771877406)) (node (lf 88521357598865) (lf 7969930299079227113608) (lf 141304358756543) (lf 123158187999296))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 999917328870719638) (lf 3227975)) (node (lf 10537312403) (lf 35738221977629) (lf 1585320401457250336) (lf 86871619387416)) (node (lf 50029859676187) (lf 141300197728433) (lf 140203773452495) (lf 16912449571)) (node (lf 303139) (lf 7315496973) (lf 17249050849) (lf 15435874371))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 15101272217) (lf 3318163)) (node (lf 47830836387863) (lf 139101174472877) (lf 1892455) (lf 138548666662936)) (node (lf 34636696870935) (lf 42336097181701) (lf 16175177937) (lf 17047027838)) (node (lf 96218610196615) (lf 13893165199) (lf 3350935) (lf 15772221512)))) (node (node (node (node (lf 1597587) (lf 15301697636) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 123709085556881) (lf 3227941)) (node (lf 927837191354310790) (lf 103366241058964) (lf 69825498701915) (lf 3449251)) (node (lf 100615985488007) (lf 140200686117051) (lf 1974441) (lf 11275583518)) (node (lf 35736342732825) (lf 127008023044231) (lf 208915598770236) (lf 123157516910646))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 188022797295686) (lf 3506487)) (node (lf 7748434236364146507923) (lf 35737953542169) (lf 122610245099679) (lf 9664225296)) (node (lf 88520954929301) (lf 9371810785588751483038) (lf 139104127590573) (lf 1376291)) (node (lf 123708011454623) (lf 1695949) (lf 1153061709118423230) (lf 15772155968))) (node (node (lf 7305658333200028598407) (lf 62126769446929) (lf 14564384921) (lf 3457353)) (node (lf 10537345173) (lf 68723839311901) (lf 193520556703776) (lf 100065759117336)) (node (lf 102815008776339) (lf 1153027620231151776) (lf 9372026984762366017710) (lf 12886278208)) (node (lf 99517145063557) (lf 1941709) (lf 17248952513) (lf 1925315))) (node (node (lf 110512261243017) (lf 8855234388183685070992) (lf 1794203) (lf 3473761)) (node (lf 47832446984211) (lf 7084401006900703232156) (lf 1612349146650951718) (lf 98966515908636)) (node (lf 122606352326807) (lf 15369576645) (lf 2056403) (lf 13087703092)) (node (lf 100617059360903) (lf 8781650092566125265038) (lf 3383707) (lf 123159664394326)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 1794259) (lf 3162411)) (node (lf 7674566190327676371080) (lf 1396149973103861782) (lf 69825498701903) (lf 3416479)) (node (lf 6715326495144419672198) (lf 106115691307167) (lf 893035) (lf 10603749406)) (node (lf 53330676293661) (lf 1477224663142154308) (lf 1153060609606910140) (lf 15772074038))) (node (node (lf 2617368583) (lf 12819243183) (lf 1540282755446259734) (lf 3350935)) (node (lf 15944596496389) (lf 12819325083) (lf 140202699579551) (lf 123154966773776)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 69826572574823) (lf 1597475)) (node (lf 106113677893777) (lf 1794255) (lf 141304359002353) (lf 13422362691))) (node (node (lf 40133852274697) (lf 97318524493969) (lf 14564384969) (lf 3342667)) (node (lf 99516339626117) (lf 106115557187741) (lf 17248821409) (lf 109961363914776)) (node (lf 10478020867438799962132) (lf 565315) (lf 62129722499121) (lf 14362673238)) (node (lf 125906229436549) (lf 7449731087) (lf 3162371) (lf 16913031292))) (node (node (lf 95118293082253) (lf 12550856883) (lf 1794205) (lf 3359079)) (node (lf 87421443301523) (lf 69823350956091) (lf 16040911047) (lf 13087506460)) (node (lf 8191210140077751713934) (lf 1630279) (lf 137454121795762) (lf 125356405981236)) (node (lf 1035923583082487942) (lf 62128917192783) (lf 3277079) (lf 15772336214)))) (node (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 1777875) (lf 3178801)) (node (lf 7674638256168252833928) (lf 105015642742935) (lf 69825364418591) (lf 3473791)) (node (lf 31337759301653) (lf 140200551866551) (lf 1925347) (lf 123155906297886)) (node (lf 53330676293649) (lf 13490512069) (lf 210015244501054) (lf 12885450816))) (node (node (lf 11208302727) (lf 16040452263) (lf 999917878962176198) (lf 3506497)) (node (lf 86321931657363) (lf 1548349) (lf 9371954918371161129118) (lf 131951059927056)) (node (lf 972865490711134344) (lf 141300197744829) (lf 69826572574767) (lf 15301640227)) (node (lf 8264866511433774596240) (lf 1053962173398220994) (lf 17249067201) (lf 15033172035))) (node (node (lf 92919001325703) (lf 106114751766697) (lf 1777865) (lf 3473751)) (node (lf 1237015) (lf 106115557138605) (lf 15369789605) (lf 126454038577176)) (node (lf 12684894365) (lf 1728707) (lf 1657386792527724592) (lf 1376363)) (node (lf 56628540137479) (lf 16040730831) (lf 3252619) (lf 123158724870216))) (node (node (lf 9961593105863934074886) (lf 103915996995749) (lf 15101173917) (lf 3539303)) (node (lf 100615985504407) (lf 35738356146207) (lf 1892581) (lf 125354795368476)) (node (lf 53328528793629) (lf 47833655336967) (lf 2105561) (lf 131953475846196)) (node (lf 11342749833) (lf 62128917192777) (lf 3473689) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d60be82fb0669 0x19b241bc37d085d 0xa3a41cc5fd0d1e 0x20ee06b81d305d2) (w 0x167a41ec2710545 0xc64106483f860e 0x196c21a430f861e 0x210609585f90bde)) (q (w 0x10fa421c4950869 0x1a6c32d48458966 0x18aa424c64b108f 0xa5c2fc884b8d36) (w 0x1a5c34a484d824e 0x213e07681268d2b 0x262428c5370b39 0x214e1df807b010a))) (q (q (w 0x17e242ac56f0b55 0x21662188857908e 0x19742f4869d0b3d 0x216e07882968bd3) (w 0x4242ec69b0d31 0x10aa42fc0f701fa 0x210a430c0dd06e2 0x171c3d3484381ce)) (q (w 0x17443d948638b92 0x832432c8631012 0x4fa186c30d062e 0x117c3b843178352) (w 0x118c22f86d690cf 0x181e34b860690d3 0x21ae2df85b50f65 0x21ac41985c90f69)))) (q (q (q (w 0x21be34d866890db 0x21ce26688718d32 0x1332313c68f0c4d 0x19c426648758cd2) (w 0x197a2f5c63f0bd6 0xa9a43bc67b0d0e 0xc9c1514879864e 0x21f6437865a90f7)) (q (w 0x21fe2f7865b085d 0x19c2440c87d085d 0x220e31f86718ce6 0x1102442c5eb066d) (w 0x21cc2cf4887894e 0x222e2c185969113 0x167a446c27110f5 0x1a6c31c488f85fa))) (q (q (w 0x224e42586389123 0x83244ac0d50ddd 0x3543a5489784be 0x226e34d86829133) (w 0x4f244ec8930671 0x3543c0489f81aa 0x228e06a87829143 0x1952452c0d50efd)) (q (w 0x8141d6861d0cce 0x22a60f582a4914f 0x324455c2750511 0x22be1ea842e915b) (w 0x20fa458c1cd051d 0x2252459c4cb10e2 0x6843874895819e 0x22de1388288916b))))) (q (q (q (q (w 0x189245cc2170419 0xe2422146258d2e 0x22ee17682888d2f 0xc7c10648bd81b6) (w 0x22464488698863f 0xa9233bc69b0ced 0x187410248bf8aea 0x1a6644d86988c3b)) (q (w 0x10c244dc89110a1 0x19a432dc5ef0cb6 0x42461c4cd1183 0x41407d87198e32) (w 0x217c38e48c58202 0x22ea42fc8c50f7a 0x124c46148bb84e2 0x231e2bc87e0918b))) (q (q (w 0x132a464c57d0fc1 0xbf414a48cb832a 0x233e2bd86e6919b 0x198a468c0cb0281) (w 0x234e31884370bda 0x1b1a46ac57d0db9 0x1a3c32e48d78316 0x10bc46cc69d0cbb)) (q (w 0x62c181833891b7 0x1936347864c91bb 0x23861cd88df8cda 0x160c2d548e3899a) (w 0x18b6347862c91cb 0x167c14a88e78d3a 0xb74175820c91d3 0x18aa476c28911d7)))) (q (q (q (w 0x9c4145486f90de 0x23c62bc86dc91df 0x167a479c493085d 0x126444448f590e2) (w 0x179c2f248898606 0xc7410f820c8bcb 0x9c441e828b0512 0x1a8433884c48bcf)) (q (w 0x1986339866091ef 0x167a455c0c51155 0x9dc10648f985e6 0x22ee06b88ba91f7) (w 0xcd247ec3ff0999 0x240626488ff9106 0x133a440c8810991 0x21f4264490387fe))) (q (q (w 0x241e2c4820c920b 0x1942484c45f0ea9 0x17b430146518ce6 0xd44172830c8c07) (w 0x4aa485c1a506a6 0x1014266490d81be 0x177c2ee8002921f 0x177e13882868bbb)) (q (w 0x2332318c5ed0c61 0x17b431448cd855a 0x7560ea85de8bdb 0x1d8a314c8df099d) (w 0xffc1cb491187fe 0x186630c82049227 0x832329c6530759 0xb6c106491585aa)))))) (q (q (q (q (q (w 0x1a1c34242db85d2 0xe5a48bc66f0d0b 0x16ec417491991be 0xac144491b8b6a) (w 0x247e10f8288923b 0x248615782ad0ed1 0x24843c282ab0ed5 0xbf444e88cc9247)) (q (w 0x193e343864e913b 0x249609688cd8bfe 0x249e1ff84050d65 0x133a494c0570d55) (w 0x24b6096892b9072 0x24be0ce81910de5 0x175e2ec85d70005 0x241a2ecc1910991))) (q (q (w 0xab43a749078a42 0x1a3c2fe49318e9a 0x24ce093863d0bfb 0x1c4a49ac5830b59) (w 0x154096493781ce 0x24ee22687569273 0x133249ec5c90e9d 0x9c4476493f8aaa)) (q (w 0x15e43ad41f583ea 0x13224a0c1d711db 0x18ac14c49438cd2 0x15ec3cd45ef8bde) (w 0x251603b809a8c57 0x251e21a887d0999 0x1c6a4a4c8cd0255 0x15ec3b2494b81ce)))) (q (q (q (w 0x1d5c2498766929b 0x106413c8576929f 0x254e19085b292a3 0x133a4aac3ff0989) (w 0xffc4a349579106 0x256e031809692b3 0x11024aec4410ead 0x8f404a495f882a)) (q (w 0x256e03a895a92c3 0x5024a9c58912a5 0x93c19b496380de 0x245616f891492cb) (w 0x20ca10fc21f05e1 0x24cc19d49678af6 0x25a620a842a9267 0x25ae24f83030b3d))) (q (q (w 0x10d24b6c23d011d 0x24524b7c37d093e 0x25c61a8834f04b2 0xd3c1a98263061d) (w 0x25d6229858092e7 0x15c44bbc217050d 0xe6a4bcc21d0b2e 0x2340b9497b8806)) (q (w 0x25f629b859a811b 0x25fe0a28147114d 0x168a4c0c68f0d39 0x116c2c045a391b2) (w 0xcbc104826c9307 0x824197426d846e 0x15241064985840e 0x26262e88974930f))))) (q (q (q (q (w 0x2476138891d0bbd 0x4344c5c41d0885 0xb5c172820c931b 0x9cc0ec828685cb) (w 0x2334092498f8412 0x13415248cd8736 0x11bc0a949918096 0x504010828a9327)) (q (w 0x127c41f499581a2 0x26064c08678907f 0x7da33dc6870cf5 0xa8415182350206) (w 0x20cc24f872a8d0f 0x37c15249978ff6 0xad410f499983b6 0xd4210fc28b0512))) (q (q (w 0xb7c48a830d046a 0xd4c131830c9337 0x21c123499d869e 0x24544cd830d04b2) (w 0xa824cdc99d05be 0xc2c106499f83e2 0x268e0a582bc9343 0xa8246cc8d90861)) (q (w 0x11244af49a5862a 0x7c010828e934f 0x1fe41be87e89353 0x22e611b88b89357) (w 0xd4c144828f04e6 0x26be06a842a935b 0x26ba0e9c1d30619 0x8e42d649b1882a)))) (q (q (q (w 0x17962f280029367 0xcba4dac1f30549 0xc9418f49b7856a 0x26e610582f0863f) (w 0xa824ddc1d70515 0xc942d689bd847e 0x8ec15249bf8b06 0x16824e0c271107a)) (q (w 0x14dc19b89c39122 0x20f44e089b6938b 0x247e48f828a936f 0x271e00380050235) (w 0x76c4e4c2f3054d 0x135409f49cb8b42 0x273626b814089ab 0xcdc320c6430c81))) (q (q (w 0xc0c19b49cf8d46 0x274e18f883c93a3 0x25aa4eac37d09e1 0x26da46cc49f11b2) (w 0x9c414489c10bce 0x275e18a883c8bcf 0x26fe13889bf11d5 0xa2c215836f03b1)) (q (w 0xfc022809493b3 0x2a6054857693b7 0x27760d7830d06a1 0x16824efc0490541) (w 0xdf429b84f31302 0x19e6347867893c3 0x1a3e17382d90419 0x278e34782391269))))))) (q (q (q (q (q (q (w 0x10aa4f2c53509f9 0x273c4b549e78046 0x190c30649cf8606 0x16bc2a289068c1b) (w 0x3fc43d49e98b62 0xc842d749eb84e2 0x165a4f6c907041a 0xa244d685710a36)) (q (w 0x46a4d6c2e3069e 0x7624f7c27104ea 0x25b2110c0270442 0x14842c5496d808a) (w 0x153628e854c8b17 0x153a2a8c51d0aa1 0xd741c8454f8a3a 0x136e1b084da8723))) (q (q (w 0x14c21bac35b06e9 0x146c29945318a36 0x26c622789b08a67 0x78a0f0c1c903c1) (w 0xd5c1b541e38392 0xe161ac838486d7 0x256a0e3c1c70395 0x39c4b741cb8362)) (q (w 0x25be175897892b7 0x22ba4bcc1ad1339 0xab444e48af893a 0x26761a389e2913b) (w 0x214a4cdc1ad1335 0x178c0014853801a 0x176e2ed80028bc7 0x812001c5e10005)))) (q (q (q (w 0x186c10245e18c2e 0x185e32a83ac840b 0xf621d6c6570759 0x199423543d98cb2) (w 0xf6634d83d888d7 0x1802235c69b08d5 0x190c30546018ce6 0x178634885e08c17)) (q (w 0x183a2edc6930bb5 0x1a34309460f8d1a 0x186e34686468c27 0x812001c6810005) (w 0x199c2f942058d02 0x190e33386488be7 0x185a2f1c6670bc5 0x18dc2fa46178cce))) (q (q (w 0x18de3e780108beb 0x421dac3b50021 0xd6c008435f86be 0x191e39b801086b7) (w 0x42324c7cd0021 0xd74008435586aa 0xd861b0801086bb 0x421d8c3b10021)) (q (w 0x1d4c00843bb8776 0x195e3e280108cab 0x4232cc7b90021 0x1f5c00846658f42) (w 0x19ce3ed80108ccf 0x42340c7d30021 0x1e24008468d8f7a 0x1a4e3e480108d23))))) (q (q (q (q (w 0x4234dc6d50021 0x1dbc00846d58f82 0x1ac635880108e6f 0xefa008c6f70021) (w 0x241df400f801e 0x3600683be8013 0x26721dfc18b1111 0x14429433d867a)) (q (w 0x247c01081d88def 0x3e41ad47538516 0xbec42d476f8206 0x1e8631882968f13) (w 0x272c27647b98d46 0xbc414447bd8a6e 0x1f062b88589123e 0x7443e2c2750515))) (q (q (w 0x1f3618f82a28f93 0x1f3e06180d30ca9 0x1f4e3b8837d0ef1 0x23942d782430655) (w 0x14dc3bc47d78b06 0x73c14547db8efe 0x1952444c27110a7 0x26824cec10301f2)) (q (w 0xd4c1a7825904c6 0x272e0ce89029343 0xa1a4f1c44b0855 0x263c13989f18056) (w 0x25bc11b820d131f 0x25be4d68353069e 0xe724d6c3ff0739 0x88c29846298c52)))) (q (q (q (w 0x16024fac3cf13e7 0x160c2d749f7889a 0x25be171896e93f3 0x263e139898f0511) (w 0x96613182590419 0x167a4fdc0e10bb9 0xff41d649fd891e 0x9cc4d143f787ee)) (q (w 0x14d424585aa9347 0x145c28c855a93ff 0x3d400185f69403 0x3d643884c88007) (w 0xa8a2fbc0e1052d 0x280e13881130626 0x14c2502c48f0991 0x8143194a07879e))) (q (q (w 0x85c0ec420585a6 0x18ce017837485a7 0x282618384990b41 0x178a505c3871089) (w 0x14dc2754a0d8166 0x340078664941f 0x16e44fc46658012 0x20403b80949423)) (q (w 0x145c28c85589427 0x27ee07489fa942b 0x167a50bc1130e29 0x155c2674a1990ba) (w 0x1a5e08886968aaf 0x167250dc4b50889 0x222a50ec2290456 0x14b41874a1f8b72)))))) (q (q (q (q (q (w 0x288e2db88e49443 0x13b2512c32713f1 0x22da113c22b044e 0x12dc395422b85c6) (w 0x1fc0b54a279066 0x28ae017835a9453 0x24007800d0cad 0x19963d78664945b)) (q (w 0x28be21583cd0911 0x28c6175852d1115 0x26a519c98f0419 0x3c1ae4a3582b6) (w 0x16de2db8a30946f 0x3c004800d0d19 0x237c1ce4a398fee 0x276251dc4cd11bf))) (q (q (w 0x218413a80c9123e 0xe2408a844293b3 0x238647084ce947b 0xcd2519c8eb1465) (w 0x168251fc5fd0c7a 0x270c19c4a4190ba 0x290e42582969387 0x27a62e1830f13d1)) (q (w 0x29162ff864f0739 0xe62523c12b0802 0x18040954a4986d2 0x29361bb84449497) (w 0x293e21583cd06e9 0x25a528c0070192 0x22420684890346 0x3d42cf440d876e)))) (q (q (q (w 0x1cac24c883294a7 0x177c48e81d894ab 0x23ac296859694af 0x16a42bb4a59841a) (w 0x10e421d84db107a 0x9c42dd85810a02 0x26dc4c28a568b53 0x10e42bb49b7907a)) (q (w 0x16a42c085210a3e 0xdd221cc2710b76 0x10ac1e685a98012 0x125c247861694b7) (w 0x125c247865294bb 0x2906520866894bf 0x222a530c11310f5 0x88c2ef488b8b6a))) (q (q (w 0x29962da89f894c7 0x104a533c5250abd 0x90c48a4a6987b6 0x6b44bc899b12e2) (w 0x99412d820c9337 0x996518830e84b7 0x16c2518c5710515 0xb7c48a830f0a92)) (q (w 0x15c44bb820c94d7 0x16c42d7834d0a92 0x20e4266497794d6 0x237c2624a6b825a) (w 0x36c06e801091bf 0x29b408886ea94db 0xb841474a6d81b6 0x1c6c4cd86b294df))))) (q (q (q (q (w 0x266c35c4a718fce 0xe2451b4a739022 0x97404d4a37870e 0x29d6521863884bb) (w 0x132a53bc0c906b9 0x2182265c55f122e 0xbf45214a79882a 0x147e28f84da94f7)) (q (w 0xbf453d86390671 0xd842d2857694fb 0x10aa4c6c98d087e 0x27c41444a7f8192) (w 0x2a0642e859c93e3 0x222a541c2430aa1 0x226c19c4a85879e 0x2a2620e835e950f))) (q (q (w 0x21c626488710b35 0x9c45304a8b8a6e 0x151419485ac94c3 0x295e4df8a56951b) (w 0x2a3e06d82db0511 0x165a548c0810129 0x160c4df8a5714c6 0x39438e4a578b6a)) (q (w 0x89e113833894c7 0x2a4e07282fb052d 0x5aa1c2c0390709 0xa5254ac0e505f6) (w 0xa6214ac2f903ba 0x18642f189fb03be 0xe5c3db4a978c3a 0x26a54cc35906ae)))) (q (q (q (w 0xa8200ec09d003a 0x12b421f4a9b83ca 0x2a7e22c8580953b 0x1d52550c4950e1d) (w 0x1004266406d80da 0x15f43ad4aa38336 0x1602553c509154b 0x14244764aa98b8e)) (q (w 0x119455487651557 0xcb41058330955b 0xcc62de8580865b 0x1d2a557c4ff11d9) (w 0x1d92558c75b0afa 0x58403d4ab38af2 0x27410d802507a2 0x3f432a4025812e))) (q (q (w 0x2174428416181ee 0x2ad601f86548437 0x1f3a55bc4671551 0x4ec09f84430082) (w 0x13aa55cc107082a 0x1d6a55dc65f0cf6 0x15e43ae8abd89fe 0xcdc31c885d10a2)) (q (w 0x1d9c3b18303049e 0xb3c4c185bd0b9a 0x1c3c37686ab0e9e 0x6ac0da81bb037a) (w 0x6d623d876502f2 0x10da55fc37d0eb9 0x1d7434e837d0cba 0x1d5c24f84ff107e)))))))) (q (q (q (q (q (q (q (w 0x2ac07d870f0ea6 0xf406f865501ee 0x9c44ca899c907f 0x2b0e2ba89ae9583) (w 0x504562c9950046 0x20fc233874b1132 0x4ec0a08ac10e9a 0x1d2c19887671132)) (q (w 0x2ab43aa857b08ce 0x6d60da847b0eca 0xcc241fc8ed0ec9 0x141c4764aad88ce) (w 0x2b1e2bd88989583 0x2ad2564c0410721 0x16fc2c04ab584f2 0x2b3620086aa9597))) (q (q (w 0x1d94567c5c90b01 0xaa43a7857b15a3 0x4fc01f82a495a7 0x2b563e780d3133a) (w 0x168256bc5c91299 0xdf442e875d13ca 0x124c26688e30cd2 0x2214127876293cb)) (q (w 0xb1c24a85810b76 0xc5443c874f0e1e 0x65420089e50ece 0x1d5415386ab05e6) (w 0x18401f805b0082 0x1d5c09f857300a2 0x1d3455c899d15aa 0x34c0da875915a6)))) (q (q (q (w 0x279606786ed0f9e 0x1d341548ad70e9d 0x10040c488c295ab 0x1c3c3aa86ab092a) (w 0x3fc3ab806900c6 0x37c0a08ab9133a 0x2b4c3a64ab98276 0x6d43ac89e51572)) (q (w 0x4f4028839893cb 0x19341be843501be 0x19a4336875d108e 0xe4c1ba84c909fe) (w 0x10ac1e6836302f2 0x2ae61d2842a8733 0x1014569c8730b41 0x14343ae87630a6e))) (q (q (w 0x1aac38783070a06 0x2b2c0dc81a90ece 0x26743a682a90e9e 0xe643aa8ab9027a) (w 0x27940bc81b50eb2 0xa9401f813c8733 0x195456a899d1573 0xe642ba84190b02)) (q (w 0x4f455a88788733 0xaa43a6899d10f6 0x253c3878acb0e9e 0x10b40da8759092a) (w 0xf8c236800e956b 0x110c220804106ba 0xaa43a6899d027a 0x10ac56b83cd0e9e))))) (q (q (q (q (w 0xe643ab89f7082a 0x3ec32a43998ec2 0x1d5c20a8441020a 0xe661cc848b156a) (w 0xaa43b38acb0e9d 0x41c387874d0932 0x1d6420a84410202 0x279a4cec48b036a)) (q (w 0x3fc43d813d0aea 0x1c3c3a782a90e9a 0x1d5c4a784951596 0xe640da8759133a) (w 0x230e1ff88c2956b 0x132256ac4850dd9 0xdf44404ad99182 0x2b763aa875d15b7))) (q (q (w 0x15f43ad850909fe 0x27940bc81b50eb2 0x41c3a64ab5956a 0x8c3a7813d0552) (w 0x27dc20a842b15ae 0xe661cc8ab50eae 0x8dc04c856914d1 0x70c19783b300f6)) (q (w 0x169c0b884bf130a 0x1340238277054e 0x110451e8991071a 0xde44a341718886) (w 0x85417f8167114e 0xffc2658885078e 0x6c0098a3a82cf 0x92c126861c8027)))) (q (q (q (w 0x51c0a181670bc6 0x4e1ff8013028a 0xa9c0f988370eb9 0x1aac127888505e6) (w 0xffc009870f034e 0xc43af87510e5e 0x5e42648669108e 0x1d8c2838aa48027)) (q (w 0x182c0ac81570026 0xb1c0bc84c90cea 0x4c55387548027 0x1d340b887570027) (w 0x1d6456b874f0552 0x4bc09a80b1036a 0x1bb43e780d313ca 0x282200dc399019e))) (q (q (w 0x4c3a6413590e6 0x1d3c20a82a90eae 0x1d642c08ad70036 0x279409780b1036a) (w 0xe6406786ed0f9e 0x15441db81528027 0x7bc0f985b302ee 0x21e42b88277008a)) (q (w 0xaa43a6887b064e 0x1c3c2c0874f0b76 0x1d5c4a784951596 0x6d43ac848b133a) (w 0x30c3e789e5025e 0x13b200dc399019e 0x1684022c69d0cf2 0x50e20a8170825f)))))) (q (q (q (q (q (w 0x1102009c01b0025 0x158c50f401b820e 0x24d42a2868f069a 0x51e5508756828b) (w 0x5020b3c5b91269 0x211c41b417180c6 0xbfe2e28580842b 0xe6608388bf0885)) (q (w 0xf1e245849512b9 0x1254265c37d128d 0x10743ab454587fe 0xe422b1c495078e) (w 0x110c220856987c6 0x19524aec41d10f3 0x50407b80fd00c6 0x27960d3899d8276))) (q (q (w 0x16c0d380fd027d 0x14e41bd84ea9477 0x14e629b85a086f7 0x195251ec3030932) (w 0x28ec4f280d10182 0x157448b84ce93cb 0x14406f813c954b 0x1d541be88e10866)) (q (w 0x211c27f85090eba 0x111255ac4cf0cd2 0x158c3ab835f1322 0xf1e2458495078e) (w 0x65438789e50d55 0x1014462456382fe 0x6e43b387630d56 0x2620dcc5b90b96)))) (q (q (q (w 0x1d5c0dc81c3080e 0x37c07e81050086 0x85c030813d0282 0x1d6411081d906ea) (w 0x342b184e5005e 0x28ac23a84810dda 0x15d413a89af090a 0x1d643b08289051e)) (q (w 0x4c3a580d5036a 0x6e62c085950b02 0x101e01784e503b1 0x62c09d80fd0e1d) (w 0x1d8c1ff8ab502f2 0x26ec28387550caa 0x10543ab883f0a12 0x3543ac85750832))) (q (q (w 0x3f409d45638e96 0x1254267870f02f2 0x192c327887f0cde 0x6d43ac837d072e) (w 0x1d2c4d7836301aa 0x10409e45cb8026 0x172c3ab81050886 0x1d8c13a83ff0caa)) (q (w 0x141c3aa828b0eba 0xdbc1b984e509fe 0x26bc06a81b50eb2 0x172e47680130e96) (w 0x1d9400981b50ac6 0x19520dac74f0372 0x4ec4ca8141007a 0x15d420c82890692))))) (q (q (q (q (w 0xf40a0456381aa 0x158c2e548c58276 0x1d94009874b036a 0x27fc27540138372) (w 0x16020dac37d106e 0x247c0ec40138026 0x118c00941b98516 0x1aac0c4870e8027)) (q (w 0x1d841a789730636 0x14dc2d1456382f2 0x125426645a3906e 0x8d404a45cb8316) (w 0x19ac2644973810e 0x265600986cb033a 0x1952121c2431379 0x75c4dec109021e))) (q (q (w 0x15e446c875b0e1e 0x15da0ebc75701be 0xbc423b858b09be 0x163410582710512) (w 0x15e43ad82070666 0x10540eb458b91de 0x24c44e088ef0b16 0x1b2c157874b0666)) (q (w 0x177a2c5c7670026 0x1954178811503ae 0x162c05380dd01b6 0x82c103858d0ece) (w 0x1d2c19989311382 0x75e00986cb055e 0x162e05380dd0ca9 0x37c0868ad90ead)))) (q (q (q (w 0x25064a0865493cb 0x7bc2c588ef13ca 0x27040eb83250542 0xccc4988271033a) (w 0x4c36582af0e96 0x7be4dd88ec83af 0x19522c5c27101ba 0x1d2c2c5819d13ca)) (q (w 0x1b2c1998931055e 0x25435549e58026 0xcdc09282490126 0x564320860300e6) (w 0x87c26480b10cea 0xf415081c105e6 0x27940248043021e 0x16340ce84c301be))) (q (q (w 0x1bb416789950c0e 0x24c413881d7151e 0xabc3a587610666 0x1aaa049c0130d96) (w 0x5ac4ed81250122 0x21ec38781c101ce 0xcdc2cf82490ece 0x1904301860d10ba)) (q (w 0x130c26486750cd2 0x32432a82f3054a 0x2c40ac80730b16 0x1634049883d043e) (w 0x2a3c37682cf033a 0xccc498827103ae 0x1b2c157874b0ec2 0x1ce4ca86070026))))))) (q (q (q (q (q (q (w 0x1134048c4150885 0x19544c880730eae 0x24c41e821f0192 0x1d840eb8a8f0b16) (w 0x1d2c199893104e2 0x163400986cb055e 0x24e2ca89f680e7 0x23ac4e080df15b1)) (q (w 0xa2404987570ec2 0x1cc3b2819d04e2 0xabc3a583331262 0x19520ebc0130d96) (w 0x75c2c5c0dd0192 0x4c36582af0e96 0x9c44ef883c932b 0x279604e86aa93bf))) (q (q (w 0x10144f249ff8802 0x9b62a9826d07e2 0x28cc3aa823713fd 0x9b43b185070a1a) (w 0x7044c283bf07e2 0x10c087803d0e1e 0x26544ef84c30ec2 0x9c40398765117a)) (q (w 0xabc3a583331262 0x9b63b380130d96 0xa9426f84f509b5 0x16442ef826d0aee) (w 0x10942c085950b6a 0x1cc3b281d7084e 0xccc49882710ec2 0x4c36582af0e96)))) (q (q (q (w 0x10ec23684ba80e7 0x964137416f82de 0x59c1a68239043a 0x109c14741d78ec2) (w 0x75c1878223043b 0x75e171876104e6 0x1d5a132c2650289 0x1240fb426d93ee)) (q (w 0x109625b870e84df 0x242a21dc83704d9 0x1bb416bc2d704b2 0x6442b1870f0d56) (w 0x1b2c3b081850336 0x211c21d44db8026 0xffc26d84cd0cd2 0x14243b1875d0eaa))) (q (q (w 0x1d3c2df850709fe 0x137e2bc875b00e6 0x152c3a6816f054d 0x59c4fc82ab047e) (w 0xcf4187874b06a2 0x1d84173868f05c6 0x16e456780130d96 0x14d4124855a82df)) (q (w 0x8fe2dc8167069a 0xaac3a581d7050d 0xc54187874d0446 0x1b2c3b08763047e) (w 0x75e29185b90026 0x1a140eb8a210289 0x5bc44584c90cde 0x136c2618761159e))))) (q (q (q (q (w 0x1d3c26f87650b72 0x12432a414580e6 0x5be15182a1014e 0x14dc0ebc4ff0eb9) (w 0x143421d8754847f 0x1d7429b87630b9e 0x15e4438875b09fe 0x5143b380730e9e)) (q (w 0xcf62648669108e 0x166c29b85070ec5 0x1ef43b1443b83ae 0x3b43aa874d0a1a) (w 0x1b2c218883701be 0x9b40a287670026 0x137e039874f0b92 0xc2208fc11f15b1))) (q (q (w 0x11ac43882330566 0x177431a865313fa 0x39c07180eb06f2 0x180c09288e101da) (w 0x1324334885d0cea 0x4841ca84348613 0x211c1b483650612 0x47e08f84c90cd2)) (q (w 0x47c46f812115b1 0x1d8c1ff89f70eae 0x1d7428185010eaa 0x172421d875b09be) (w 0x19dc42e833d0eca 0x1cbc2648669108e 0x4c365875f0ea2 0x5143b380730e9e)))) (q (q (q (w 0x4862e489f6823f 0xf62184c0b90249 0x211c29e8379115e 0xe5655d8434867b) (w 0x6de0db825906a5 0x13c21ecc45f0b01 0x26a404c443b90ee 0x15620ecc24103b2)) (q (w 0x172441f446b8d32 0x25f226fc0730e9e 0x137c0eb84f591ee 0x1cc3a785cf0ec6) (w 0x1d520a2c1450ece 0x1d8c0a283ff0a12 0x137c039874f0b9e 0x75e16b8978828b))) (q (q (w 0x1aac0c886ed028a 0x47c0c2870f0336 0x1d3c3b080130d96 0x8e4172407380e6) (w 0x69418d834f0b62 0x1254136411f9216 0x90c483414580e6 0x8e618f85b10b5e)) (q (w 0xa8416bc4f903ed 0x1c3c19385b113be 0x1d8411c8207028a 0x1d2c13880730916) (w 0x1b2c498874f055e 0x162c0f741458026 0x19540a285b50eca 0x277c138887b0212)))))) (q (q (q (q (q (w 0xabc3a58931064e 0x51600986cb0e9e 0x10ac145891f080d 0x9c422684150b16) (w 0x24c43a782af0e96 0x12543ab80130d96 0x7be03981450e1e 0x1408a844d078d)) (q (w 0x1c3c24a875703de 0x1d2c1388073028a 0x1b2c498874f055e 0x113422241458026) (w 0x179c2c582711322 0x253c24c870f0226 0xabc3a581450ece 0x1b2c3b0874f1262))) (q (q (w 0x516039848b0026 0x74c0d682590695 0x264c0b941d3851e 0xb8448a833f010e) (w 0x9cc13a865503a6 0x266c0d6858b0916 0x1d9c24c870f0ec2 0x2520e9c14500e6)) (q (w 0x42c32a8021004e 0xcfc1a3808702ea 0x74c144828b122a 0x122c3b081ad1336) (w 0x1264387894f028a 0x9e2c580730ece 0x229c0e9c3050b39 0x1d6c2958529047e)))) (q (q (q (w 0x1a5442e85790b1e 0x894267866b0cd2 0x1cbc3b082bf122a 0x125c247875f0ea2) (w 0x12643878a030e9a 0x25020f7c14500e6 0x7bc144828f04ea 0x173c3b28763080a)) (q (w 0x253c3b381450b92 0x1aac0cd858b00e6 0x27dc00986cb004e 0x24a2013c073129e) (w 0xdf438788e11336 0xffc4fb8757092a 0x14243b1875d0eaa 0x1b2c3b0850709fe))) (q (q (w 0x16fc26d80730026 0x27a428a41ef828a 0x15c42c4891f12ee 0x1254387831b0b5e) (w 0x27dc22f858b0eae 0x16fc565848b0ec2 0x9c0a2807303de 0x25dc55f88e0804f)) (q (w 0x1aac2c4840100ae 0x1c3c18d899b0b5e 0x117c3ab8755092a 0x4c365876113ee) (w 0x136c56580730916 0x257a0f7c1450b7e 0x1c3c0888239889a 0x7bc3b3894f0932))))) (q (q (q (q (w 0x9e039848b004e 0x253c0f7c5bf0b5d 0x15c42ba804d088e 0x8fe24582a3054e) (w 0xc4c3b384990e1d 0x43c0a34305862a 0x26920a3c23f022a 0x16c42b8824305ae)) (q (w 0x54a11fc5bf0b5e 0xedc0bb8175034a 0x115c0fb8391047a 0x9e4223844109f6) (w 0xa8c153857504ee 0x253c24c870f0226 0xc140a3823f0ece 0x9c3a582ab0e9a))) (q (q (w 0x1cc24580130d96 0x5bc45b4027828a 0x10ca039c27113e2 0xdf42194145908e) (w 0x5be2e88982828f 0x1d620bacac10ec5 0x90e013823f9306 0xb5e0a2864b0735)) (q (w 0xc16013816f0eb1 0x25ea1a3c9810b39 0xba40ea43c780ae 0xabc039874a83ab) (w 0x1b2c18289310e9e 0x171c55940738026 0x2af401387590486 0x9c415089df03ee)))) (q (q (q (w 0x24c43a782af0e96 0xba600986cb060a 0x278226dc0d71375 0x1d5c3878303093e) (w 0x136c32a810d0212 0x15e43ad85090eaa 0x82c0f882f10eba 0x1cc0ed82e9040e)) (q (w 0x9c441e89df0542 0x1d9c49882af0e96 0x1d942e687630b7a 0xc143a782430b8e) (w 0x9c3ac80130d96 0x1d5c46c870e80e7 0x179c06f810d0212 0x1d8426d8655018a))) (q (q (w 0x90c2de876704e2 0x1d3c157874b1262 0x1d6400986cb060a 0x162c10f42e9804e) (w 0x1d2c498827105d2 0x1d3c12185c7055e 0x1d6400986cb060a 0x242174c073004e)) (q (w 0x43c15244df822a 0x256c279870f03b6 0x14243aa853706fa 0x214434e86790cba) (w 0x1d2c13884ff0eba 0x1d8c49882e9055e 0x1d9c03982f30b9a 0xc143a782430b7a))))))))) (q (q (q (q (q (q (q (q (w 0x9c3ac80130d96 0x1d5c22984de80e7 0x9c4174899100e6 0x1d3c49882af0e96) (w 0x1d6400986cb060a 0x171c3b288ed004e 0x4e01387590486 0x10ca013c48d15b1)) (q (w 0x19c468407381da 0x144c28283908487 0xa2413a8a2a85d3 0x2e40934305851e) (w 0xab40ce812689f3 0x14f62bc87c28a47 0x17a22adc2ad0671 0x1d422b1c49305fa))) (q (q (w 0x16022c8c7d10a1e 0x1e84331463588c6 0xd5c1ac89128d33 0x1ef60e8828e8f43) (w 0x22be007800906a9 0x4f245ec1a90275 0xb9c2cb48d180de 0x13aa297c52f0b06)) (q (w 0x1d4246cc537068e 0x15542d048df8a26 0x23de42b81268aab 0x250622083e30885) (w 0x294a4adc44d0881 0x10da4bbc19d05f6 0x114c44348f791ee 0x3941558296910f)))) (q (q (q (w 0x26462318ace92f7 0x264e0d3806b026d 0x5024cac3cd0855 0xe2c42249a98046) (w 0x256e259895a93c3 0x13224f2ca750669 0xadc2d749e98316 0xd6446c42b78576)) (q (w 0x236628287508577 0x10da4fec53d0fa9 0xc1c4bd49ff81da 0x280e46f87b692f7) (w 0x1f52510c50b0ea1 0x12c2204a2b8af2 0x142c29e4a33887e 0xe34222453d8ea2))) (q (q (w 0x62c19c438d8222 0x11345194a7585f6 0x1242214ab5882a 0x2afe02b812a9577) (w 0x2a0e2d58a830b5d 0xa2256bc493111d 0x2b7e4d785750b2a 0xdbe1b7841513c5)) (q (w 0xd2a4f1c19b121d 0x63c19a434b861a 0x2b8e0c1833495c3 0x10740574ae585f6) (w 0x2be07d80c104ea 0x22be3e5800d115d 0x1f42573c2fd052d 0x23643e342bb8576))))) (q (q (q (q (w 0x1f643cf82fd0576 0x16042de85cd0ba2 0x106c51942bb8f0e 0x236606183548f0f) (w 0x13ac33e86511531 0xaee22d82ba95d3 0x193c15d87a10f7d 0x160c0da47a19406)) (q (w 0x1f64325867713fa 0x27dc3dd88f31532 0x1d44282850b0f8e 0x197c46f87b707fe) (w 0xaec3df83590f42 0x1e864248a98836b 0x21263db83ff106e 0x280e1ac853715d1))) (q (q (w 0x1f1a54cc2fd0b39 0x1edc1ff8a030a0a 0x1f542da87d911be 0xaec3df81b50a7a) (w 0x34c46c41b58ea2 0x6d60da85908577 0xcd22c8c48b0999 0x125426448d9832e)) (q (w 0x2ba61c8843e9407 0x265424483b708da 0x2bb620d844095d7 0x2122577c2790549) (w 0x16d43df87d90926 0x40c55c4af1956e 0xa9c1a181429573 0x10402684d3027e)))) (q (q (q (w 0x137e08184df156a 0x27f4579c5b50b01 0x124c46f884895eb 0x28842318af50fb2) (w 0xffc3d0842e9093 0x21243e385030f6e 0x118c57a87d90926 0x28aa217ca2106b2)) (q (w 0x10bc3e886350b8a 0xaea217ca210f86 0x10ac06980cf09be 0x11640da89f7082a) (w 0x27f2217c42f0f76 0x10bc3df8ab71442 0x137e02682ba885f 0xa2a3d0c1ed0549))) (q (q (w 0xb409e47b781aa 0x1041cc402d8046 0x7ac3a84399807e 0xaec20c89948f87) (w 0x140c0f9837506aa 0xd640ed84f10f8e 0x1eea0f9c42f036a 0x11d445742bb8882)) (q (w 0x1104221899507c6 0x14f43ea844f082a 0x9e43e183549093 0x118c0da842f005a) (w 0x122c24982ba8f87 0x1abc1278405110a 0xa9c17989851476 0x1bd416381970f86)))))) (q (q (q (q (q (w 0x9e4242876d06aa 0x10bc016857504e2 0x2bcc3ec8ab70f7e 0xbfc3e88acf0f3e) (w 0x14f43ea81b508c6 0x7cc27f87c68577 0x23cc32f867b09e2 0x7ce0ed846306b2)) (q (w 0x105422184df1091 0x10bc01681f30f76 0x2bcc3ec8ab70f7e 0x7ce29e87d508c6) (w 0x50e1cc8143027d 0x1a8419b85550b95 0x211c33086410cd2 0x50c3dd88f30cc6))) (q (q (w 0x65c19187170932 0x1db41aa820d058e 0x9dc13c82bb0dea 0xa9424282f304e2) (w 0x1e7c3e881f3054e 0xbfc01687bf0fb2 0x2adc5798acf0c6a 0x6d43e5835908c6)) (q (w 0x50e29e87d5085e 0x1f443e38af113f9 0x41c3dd850f0a0a 0x50c3b7837106e6) (w 0x1d440da8635085e 0x53e0a782bc8287 0x2a220f9c3211345 0x9e62228441071e)))) (q (q (q (w 0x78215dc255112d 0xaf627584f10462 0xcde0cf818b0d51 0x1a6a1aac19d11ad) (w 0x1b8c004800d001e 0x137e18f8934885f 0x212c278c0ed052d 0x2e424287068a7b)) (q (w 0x5ee0bd84f88aab 0xae015801f0405 0x502357c41b1539 0x154237ac06f08c2) (w 0x10c2122c24507da 0x142c39747178926 0x1dbe3a385790e7e 0x18c43ddc6a310a1))) (q (q (w 0x275443b84348f87 0x109c56747cb86fa 0x2b62115c22b1093 0xbcc52948858926) (w 0x15e439f4897907a 0xa240538646915f 0xa840f288eb123a 0x9c43a1883d13be)) (q (w 0x237e015888891af 0x23ce39c87cb0e81 0x1cec2898505093e 0x261606f81c9022a) (w 0x724289850511e5 0x1cec4d1c49f11e7 0x237c4c28647021a 0x1c343a4872f01be))))) (q (q (q (q (w 0xc8c11d8237064a 0x268c4c7423b9382 0x1c3406f8333065e 0x191c08a873b021e) (w 0x24741388289014e 0x16643a1823b11d6 0xcbc1158734865f 0xc7c0e68a568457)) (q (w 0x1d0c11d88eb050e 0xae4054432f84e2 0x7b410686470a3e 0x9c43a181cd03d6) (w 0x1d2411582a50e5e 0xa1c144891d065e 0x9c43a1823b11d6 0x2a40e8872e8153))) (q (q (w 0x1d0c11d88eb050e 0x235c39740a984e2 0x28fc09340a98152 0x8ee28588ae8457) (w 0x2a6a15cc3ff11c1 0x8ec3a3432f8622 0x1322054c72f0152 0x118c4d7423b8932)) (q (w 0x1c3606e88528c8f 0x29e23a1c1151151 0x5f419a47478896 0x2186230886090a7) (w 0x272457c48b0861 0xa2a46bc4110376 0x14c42cb48df8aea 0x18c4179829c930b)))) (q (q (q (w 0x27543a4867f14ca 0x23cc3a0848b0926 0x3b414ec1c90a0a 0x11ec39e80a90e66) (w 0x23cc4fb873a91e7 0x23cc289873891e7 0x144231889e91e7 0x37c33e86510736)) (q (w 0xa744ea837d07fe 0x143c39c87410e8a 0x1cf40e485130a0a 0x1b2454f873b08f6) (w 0x1cbc054873311e6 0x1b262e28744853b 0x11239cc5c90539 0x1160e488510a6e))) (q (q (w 0xbf402285050e81 0x1ccc39785b50e92 0x1ce439a829d0152 0xa3a022c29d0d92) (w 0x239c2ce40a981a2 0xa7622983308393 0x166a022c0450edd 0x10644ec46c98926)) (q (w 0xd2e0d4834a8e67 0x258a39ac1851405 0x158c38b446588ca 0x15f439f473981da) (w 0x114398872f0a16 0x6ec20884d8808b 0x4fc1a182a689b3 0x50e0a186d28687))))))) (q (q (q (q (q (q (w 0x256a297c5b90a5d 0x160c3e046d3882a 0x1cc61568a928e5f 0x257239dc1831529) (w 0x29c536400b8016 0x1cfe1568ae48e7b 0xcf2206c3af0819 0x170c132433d893a)) (q (w 0x12f41db84c084cb 0x130620c8a50897b 0x262a19ec3f50679 0x2dc50643f5814e) (w 0x285c3c245c3808a 0x1d16287874e8e83 0x10ca3a4c85700e5 0x49a3b7c37d01c6))) (q (q (w 0x13941ba47c190b2 0xdf42754857805e 0x227e24f872090b3 0x15da479c8111459) (w 0x38c218495b8b06 0x41407d867292bb 0x262e06e8a7692c7 0x5c24d1c0ef0531)) (q (w 0x37c3e5417181a2 0x280e2bc880893b3 0x283622e81bd0281 0x80c48a81e915d5) (w 0x6a41a283bd138e 0x140a0813d145e 0xb84171827100ce 0x218406a81cf051e)))) (q (q (q (w 0x20320f4c70d0aea 0x218640f83458af2 0x12220f4c46303d1 0x20a250bc3b10776) (w 0x288640888298af2 0x28ae24c84950ff9 0x28ac38e84930e59 0xebc1db84889457)) (q (w 0x28fe0f38202945b 0xdd21a4c3490c69 0x265421583758a26 0x3543de82890aea) (w 0x7fc1a481408f7b 0x7a423187bd01aa 0xaec51f820c8693 0x28bc50b83bd00be))) (q (q (w 0xd24145857504ea 0xb7c17182d505c2 0x118c0f480d50f7a 0x13f428e898683d3) (w 0x101420087e88693 0x1ef62da88e489fb 0x2324c3c87312f9 0x1f24260408d8652)) (q (w 0x10422247c98192 0x126c2cd4a17807a 0x25fe022897e8b37 0x176a2ebc0450bad) (w 0x1142f245db808a 0x177602285dc8bcb 0x18722f1c0450bc5 0x11430c461d808a))))) (q (q (q (q (w 0x178602285e08c33 0x229a001c0450005 0x11410248a7808a 0x27ee02289fa840b) (w 0x2b8a022c045152d 0x118c36c4a3f8606 0x118c3724a51889a 0xc0c24c859e94db)) (q (w 0x29e6289876494ef 0x28605080a302d1 0x1b02051c57d1025 0x8ea544c7eb0802) (w 0x62c53b86a10ce2 0x2a4e29b812e94ef 0x157254ac4531551 0x3436a4a9787fe))) (q (q (w 0x2a6e402800f0012 0x10ba54ec5e50759 0x59c4fc846d07d2 0xb8c50f83cf0b72) (w 0xb8c10e858082cf 0xb8c50f82230b72 0x59e0b386e3061e 0x87620e810d0881)) (q (w 0x7c1d3c3c9074d 0x257a1e7c36d132a 0xe44222495f820e 0x39c3e0427984f2) (w 0x1244246865295c7 0xa8c0f288fa95cb 0xaac27848fb854e 0x146c290859695d7)))) (q (q (q (w 0xa241828ac28a37 0x502561c0d5118a 0x2ba2578c13f014e 0x13ca574cab5082a) (w 0x16fc2d64a4d949a 0xa8413782a295eb 0x2bde300817a84df 0x2be6285857911e5)) (q (w 0x10c257dc37d072d 0x3b453e4afd81de 0x158c21a4a7d833a 0x286431c45638926) (w 0x22fe45f84409433 0xa9a57fc2710541 0x3cc2194b018226 0x67419c4b038706))) (q (q (w 0x142c2da8a20960b 0x28ec12186369443 0x9c43db424395e2 0x1c9c58087968c6f) (w 0x2c06179830305fa 0x2c1e2218ac90271 0xe4255dc04d1575 0x354144404d809a)) (q (w 0x2c2e1ff89869613 0x1ee42d04b0d8926 0x2c3e24980ed05fa 0x1852588c847028d) (w 0xaf615e8b138bc6 0x124c2b184e911d1 0x3b417e82ad161e 0x23a61ff887489d3)))))) (q (q (q (q (q (w 0x146c171857d0ef9 0x142c3b0477d8b92 0x20a43be8b159022 0x197441b477d962a) (w 0x1b2624986c90d3a 0x20de24c8185130d 0x1e5c19389f70975 0x1b8c0ce8901055a)) (q (w 0xbcc26888050c6a 0x2a0c2d68af30916 0x1ebc1de83b90a3a 0xafc28785050efa) (w 0x13121dec5210a36 0x13461ff84c58926 0x19c4268847b1009 0x134629b88590cfa))) (q (q (w 0x20b426889f70fed 0x1f9c282881b077a 0x20a428788250a26 0x28841dec50b1022) (w 0x1ac12144d18ec2 0x1b8c35e87270e0a 0x6740cf818b032e 0x76c580424382f2)) (q (w 0x19dc42e84ed0b42 0x2ba228dc4cd0cd2 0x14dc1dc851b0916 0x90c58687f707fe) (w 0x20143be87af0afe 0xef4268882d0b8e 0x144c3f3850f104a 0x20a43b085051036)))) (q (q (q (w 0x90e3b0850b1022 0x25f21dcc0cf0275 0x240a1dec37d11b6 0x11c1c844d18ce2) (w 0x146e24989fe808f 0x179228ec3f9099d 0x1562290c0e301d6 0x25f235ec55d0426)) (q (w 0xd941cb46e390ba 0x3b401a82988e0b 0x1c9e1fe84ce806b 0xc0618082f70c39) (w 0x13ca3b0c53710b1 0x8cc276477d83b6 0x34c09e4233845a 0xee60d983b88f2f))) (q (q (w 0x1c7a3d7c5591045 0x18433347e793d6 0x1f9e3f3878e80c3 0x1b3437381670dd1) (w 0x1fde47c82a282cf 0xa8c18583110419 0x20402748058486 0x137e12184de809f)) (q (w 0x157a18fc243063d 0xfde1fb83ad078a 0x10ca408c3151421 0x1f9c36d481b81de) (w 0x3be07782968fcf 0x832187c243061d 0x90c37b420d8486 0xc36121830c8def))))) (q (q (q (q (w 0xb6a412c2431215 0x90c48a42db8486 0xb9612182e49053 0x22e20fac24303e9) (w 0x90c4bc482d8486 0x236e12189dc9173 0x23aa347c2430d1d 0x90c4f648eb8486)) (q (w 0x179e12185e691f3 0x274a485c243137d 0x90c4b849158486 0x1f3612187cc92e3) (w 0x25ba004c2430011 0x90c4d0496f8486 0x966121825892f3 0x3a006c2430019))) (q (q (w 0x90c52c400f8486 0x26fe1218a5a9343 0x2a3a2d4c2430b51 0x90c13249d38486) (w 0x266e121899a84cb 0x295a12dc24304b5 0x90c51b49dd8486 0x75e12181d693db)) (q (w 0x6da08fc243023d 0x90c15d41b78486 0xd2e121834a8577 0x202a121c24311f5) (w 0x1cda3f3c7750fce 0x43c15348fb8012 0x1bac4f5870a93ff 0xbe430e4a118de2)))) (q (q (q (w 0x28de00786669443 0x23ee007800d11f5 0x295e004800f0ca9 0x23e21e2c3c50ab1) (w 0xca410648f9951a 0x1f5e13987d694b3 0x28de004800d146d 0xb0616082c50c39)) (q (w 0x1bb252dc2cf0dd9 0xb6c45848b5916a 0x252458c325063e 0x6bc3894a8d810e) (w 0xc8c18e820c951f 0x59e0b386d09603 0x24007800d0021 0x243e0cf890e962b))) (q (q (w 0x1b1406280d70d35 0x2c6613888a8962f 0x83252bc00d14ad 0x9c43d0430b8616) (w 0x78e11681e28f43 0x1e3a077c9a301de 0x7ac4ff422d951e 0x17c07e813693ff)) (q (w 0x2c6e12f830c951f 0xc2a46dc2bb11b5 0x17c101430b8622 0x43c36a431183ce) (w 0x13b440c4b1d8212 0x2c7e28c81db03da 0x6ac09d4b21854a 0x21dc0a34b2381fe)))))))) (q (q (q (q (q (q (q (w 0x157648b855c90ef 0x40c07c8ab70ccd 0x2c9617985e8922f 0x9c448f88050bcd) (w 0x9c41978828900b 0x227e44f83bc964f 0x7ce106890703e5 0x284a039c43b00e5)) (q (w 0x21f40a3443b80ba 0x19c02f8666920f 0x33416d828e9427 0x2b962ee8ae49653) (w 0x222a345c6410d15 0x1b22595ca850a62 0x241c4e546c98a6e 0x3b41568ae6920f))) (q (q (w 0x19ec34f8850965b 0x7341064b2f85fa 0x2cc6144828f04e6 0x2b6221dc2610875) (w 0x15e43d44ad9830a 0x14ec0ee84ec9667 0x11cc23f800e966b 0x1a2e3458338966f)) (q (w 0x2b6259cc31b03dd 0x92c19c4ad9892a 0x21be43789ca9677 0x4aa2a5c54b0b65) (w 0x2c442fc4a45948a 0x1a6634c81469623 0x4a259ec0f70d01 0xdfc54e412980a6)))) (q (q (q (w 0x90e5808242967f 0x2d0607e80f70ce5 0xcea4f4c49513d1 0x13b2441c4cf1106) (w 0xdf416b4b43868e 0x2d160c1812685af 0x2a761c183811539 0xce25a3c9810a71)) (q (w 0x2b9a5a4c19f049e 0xbd45104ae78552 0x2d2e18185389443 0xe6a4e2c24f1389) (w 0x15744874b4d8802 0x2d122aec405049e 0x2c6c1a7490f81ce 0xc3a0d7c1af06a6))) (q (q (w 0xfa44fc452f8a5e 0x9621f4c5830b5a 0x6b44bc835105b2 0x144c3af42d98626) (w 0xd34296830c92f3 0xc2c15049f98b2e 0x2400686589637 0x39c1164b45801e)) (q (w 0x158426f422d81da 0x15860c786fc89bf 0x296226fc52d09bd 0x217444743218642) (w 0x2d3e2a8893494b3 0x295a5a8c0ff027d 0xfa45a74b538962 0xb0612582c0969f))))) (q (q (q (q (w 0x257a386c2710e19 0x12e4046495f889e 0x2ba62268ae8811b 0x137a0f9c2db03e5) (w 0xab453e44df8aca 0x1f5e13887d68acb 0x2c3a1acc3591539 0x15c43fb4a7d855a)) (q (w 0x600080ee8fef 0x260a077c35707ed 0x68c21d43578b8e 0x10ee0738ad887ef) (w 0xa5a077ca0101dd 0x15c0964a0185e6 0x127c5a54a9d8332 0xaa442d88e715b3))) (q (q (w 0x63c093485b85fa 0x17be2f785f8961f 0x2d560cb819d0d89 0x152a16ec2dd131d) (w 0x4e22a5c4b90652 0xd40954b5780c6 0x2cc64758b30806b 0x1d322b9c5730545)) (q (w 0x43c3394b5985fa 0x11d42408a5696b7 0x2d7e27f8ab096bb 0x49a18ac31507d1) (w 0x39c2668b619072 0x17cc30a4b63892a 0x2b8e24a8ae296cb 0xb0619a82c10671)))) (q (q (q (w 0x8325afc50516bd 0xfec2ac4b67846e 0x11d42408b1496d3 0x9341804b6b890a) (w 0x23ee24088fa96db 0x2dbe16182cb0c39 0x2db619a8b6d0675 0x166c1d6852716d1)) (q (w 0x166e42387168a4f 0x196a027c05d009d 0x22bc5324b6981da 0x84419d48af9016) (w 0x24ba108c2c504fa 0x124c5b442c5890a 0x2b9c17988ae96d3 0x17e4425884715d6))) (q (q (w 0x140c3aa48af81da 0x2dce28187de96e3 0x196a5bac5050d95 0xd9459f465b81be) (w 0x2dba1b2c39d0736 0xe762938b6d0a7e 0x1d6229fc0ed0e2d 0x121437c471788f6)) (q (w 0x1dc4289874a967f 0x125446085ca8ee3 0x24de076893696db 0x1ef25bbc5050ecd) (w 0x12ea5bcc5470972 0x23ea25dc3af0766 0x65c26448fb88ea 0x2df612786aa96f7)))))) (q (q (q (q (q (w 0x34c36a4b7f8ec6 0xddc0274b818186 0x25e04080969707 0x1a025c2c57d0ffd) (w 0x640e34b878186 0x71e05c87c08033 0x1f0607682ab0322 0x2bac1558af70c5d)) (q (w 0xfe43824aeb81e2 0x2bde42587888e0b 0x210a5c4c50b0e95 0x824195487d90fa) (w 0xc1c5754209840e 0xa8c0ed89d88657 0xaac37449d98542 0x25241cd4aeb8f3a))) (q (q (w 0x2e2e31a86ca9293 0x14d43188a011269 0x3b421a83950cc6 0x23e4387493586fa) (w 0x160c49a848b092a 0x2e2c13289310b6e 0x16de28687550522 0x16de2db85010eb9)) (q (w 0x141c2db89dd0e99 0x27cc2cb45b78ece 0x159c0ec81be91f3 0x165c4fc89a10a5a) (w 0xa2414785710442 0xb7412d8427069a 0x2b3c31a848512de 0x7663a2850705c6)))) (q (q (q (w 0xa24147857111f1 0x2b3c1718481084e 0x81c2b8898484b7 0x12042138b310512) (w 0x275216ec2e30b02 0x211c33b84351332 0x120454d452d86fa 0x63455f456788ea)) (q (w 0x2e4457812691f3 0x22be07682ad031e 0x1f5c14b848b11a5 0x2cc41be85770a96) (w 0x109c20f88010a3e 0xab43ba8af30a0a 0x1d642c180ed115e 0x1bf43d383e905e6))) (q (q (w 0xe5220fc567090a 0x2d4a2b3c5350916 0x64436f47d78972 0x289437848af8e02) (w 0x19a44f448d38e16 0xc6c387493595ee 0x213e0c8884e8637 0x1a924b7c0ed0f15)) (q (w 0x20124c2c6c5032a 0x28824ccc0d501fe 0x268619d8335049a 0x2cea4eac0d3170d) (w 0x27a64d08b6f05f2 0x118446849f38c2e 0x145c28c87ae88c3 0x23465b789a08f5f))))) (q (q (q (q (w 0xe6c1cb801706d5 0x1c4c408871486d7 0x27e624287009023 0x1642f8881b0bb5) (w 0x2c0c1cb839b002e 0x27ca00bc14306fa 0x3b40a340598e4e 0x51e07684f88287)) (q (w 0x2d6a1cbc6e30cd1 0x2d7c36f44f98212 0x1c9e2f18b6e8be3 0x1ba240dc5c316dd) (w 0xb1c4294a019146 0x2cee06e869a90a7 0x2342524c0551491 0x2d4e0c78b0f0b86))) (q (q (w 0xaf61be876f0579 0x13ca5adc3590289 0xa4e33b81450526 0x24e20a1c8470285) (w 0x184430a85db0b86 0xd601a8b5289e7 0x18462e189390bc5 0x1ec20f6c1ed15fd)) (q (w 0x124c3d587a3077a 0x2bfe1de87669273 0x1d643ae894f0ec6 0x19dc15e4b6f885a) (w 0x14c02a8669108e 0xdf415ec8e3099a 0x94c2f0861e970f 0x17862da8b6e84a7)))) (q (q (q (w 0x250a2b1c0ed0ac5 0x158c3a682710a5a 0x1d640ce85b70926 0x2ac45c581d906fa) (w 0x17842e281d98a2a 0x20120ecc75d03b2 0x19d40588603121a 0x1d52296c4cd14d6)) (q (w 0x14040ecc35703b2 0x19a457b870e8ac7 0x1d345ae89cb16f2 0x1d8c5c5876713ba) (w 0x7642b1875516be 0x277420f878e8b6f 0x16dc5b986db1016 0xccc0ec8b5f0026))) (q (q (w 0x2d7c0ec441f8c6a 0x178c2f2839c8b6f 0x1d34296805300aa 0xcf4342895d0a7e) (w 0x19bc320884710ba 0x67426686750cd2 0x1d8c5c586ed07fe 0x2dc43af875b0ea2)) (q (w 0x121400984930b32 0x158c20f85b703b2 0x2654319433d8eb2 0xa3c1448575135e) (w 0x16541cec0d508c6 0x7c42c581f4883f 0x2d7c13889df0542 0x7d65ac876683e3))))))) (q (q (q (q (q (q (w 0x7c60ec82f303e2 0x253c3a68b6910e9 0x10b436589110ece 0x1c9a29fc75516aa) (w 0xce419a895d0496 0x19d43348641108e 0x14b4266805300aa 0x1bb4365894f07fe)) (q (w 0x1d543af87510ec6 0x4c29f8b55085a 0x7645af848503e2 0x18c59e41f18b6a) (w 0x28ec4ea81410276 0x107c558452d834e 0xcf42b1875903e2 0x1d3a19ec93d03e3))) (q (q (w 0xcf40f88b5f04b6 0xd5c0ec850103b2 0x95c4b0820283b3 0x6c403a81cf1652) (w 0xffc3d741f180d6 0x15f4407425b9046 0x14fe02682a6867b 0x209a2b1c0dd1375)) (q (w 0x113457985b78af6 0x134434445e19056 0x25e43f283ff142a 0x6142c085bb1046) (w 0x187e3fa8a610e4a 0x138c11184df0a61 0x242c2ef888b150a 0x1dec226861e8447)))) (q (q (q (w 0x1e5414e88030bc2 0x137e370882b0fea 0x1054271c449087d 0x20ac22c8af28bc3) (w 0x1dec2d3883c8c3f 0x257c083857b153e 0x20ac26f861f104e 0x1dea26fc7f50f2a)) (q (w 0x25e43f2461f8af6 0x2c7c4e4463384b6 0x1a26282881910a2 0x22fc179848b0b41) (w 0x1a243af4727854e 0x18cc341867710ba 0x2adc17f88031046 0x1d7a319c459020e))) (q (q (w 0x110c55d83e305d2 0x41c15185750882 0x15e440742e988b2 0x4bc40c84ff07c7) (w 0xba417981db0a32 0x13ba097c633104e 0xddc27d8819068e 0x1464097848b088a)) (q (w 0xbcc0ed8459020e 0x9c430f412f85d2 0x18cc413812f054a 0x1922097c795020e) (w 0x2ad4138898b1376 0x15e43bd880f0bc2 0x209c229821d0af6 0x8763ca87f508f6))))) (q (q (q (q (w 0xafc48e82c90ef5 0x22ac3a1864885d3 0xba43bd870304e2 0x28fc2bd82bf059e) (w 0x1684351875f0c82 0x14642e887ad0606 0x1b8423d88270b02 0x4c28583e285d3)) (q (w 0x112423d882705d2 0x87424584a70e4a 0x1e543fa84df025e 0x19dc0898b20843b) (w 0x96c41b86830e4a 0x2064287882307fe 0x25e43f2875f0a0a 0x1b8440182710fea))) (q (q (w 0xcf4285875e84b7 0x4bc10e825b0ef6 0x4be3ca87f509be 0x87640485cd105d) (w 0x133212dc21510e9 0x12d41c842e9833e 0x1aa219ec4410886 0x1ab21f1c1990306)) (q (w 0x6061f187150302 0x128c2288387087d 0x11260028116888b 0x560958015024d) (w 0x11460ef838300e5 0xc3226fc2fd13c9 0x2652173c8b905ce 0xb5446d44ef8aea)))) (q (q (q (w 0x6be00981af05be 0x10fa27dc575087d 0xa2228cc35d06be 0x9ec15f82cf112a) (w 0x187e10a86688bc3 0x462319c37d12b1 0x173c2c04649814e 0x85e10b834c8d13)) (q (w 0xabc05c8b11161d 0x1c0e2bd87368d5b 0x19523d7c5050ca9 0x15f439b47f58a16) (w 0x20de2be8656901f 0x110a43ac5b5169d 0x1054083895f0ad2 0x15e432b4569889e))) (q (q (w 0x22fe33885909173 0xc02345c68b152d 0xe1427548db94ba 0x224c582438589da) (w 0xd742714893852e 0x1ac32a490b86be 0x2b9c39b80cd0282 0x1a4444786a30c62)) (q (w 0x115422180df020e 0x61c2178b150d62 0x19cc38c818302fa 0x242c24584a5094e) (w 0xec41da835d0776 0x110a252c17906be 0x217c1af835d089e 0x2a6c0ce818b085e)))))) (q (q (q (q (q (w 0xec41da83bb094a 0x113c21744a5885a 0x242e2da89f6911f 0x24362c082711319) (w 0x110c25b89b1022d 0xd6c226890d087e 0x199c381835f06ba 0x113428c41179216)) (q (w 0x2d2c3d786928e07 0xffc266866910ba 0x12fc28c84570cb2 0xed41dd84c30932) (w 0x45c3398719094a 0x1ebe28588b88a33 0x2a5433388b98caa 0xed41dd85191536))) (q (q (w 0x1b8c34945198762 0x133433486550a0a 0x115c54d865907fe 0x111c22188870916) (w 0xd741dd85190226 0x12941af83b1076a 0x224a223c1170ce6 0xa5a22bc2ad05fa)) (q (w 0x122c38145198c5a 0x14e428286928c5b 0x1c0e06f85188cb3 0x110c22988fd1535) (w 0x144c5a247038e06 0x1a843388703110f 0x195431686590d3a 0x111c34882fd055a)))) (q (q (q (w 0xec41da835d0776 0x45c33984a506be 0xed41d8888f088f 0x33458a462d8776) (w 0x199c16482cf0e6e 0x1ac0dd8aa90282 0xce412786b10caa 0xeec53d8639066a)) (q (w 0x199a32cc3b1076a 0x4c55487038f5e 0x41c25f86910cb2 0xd7422180df0202) (w 0x45c33984a506be 0xed41d88447085e 0x10fa252c62d0776 0x12941af835d0c5a))) (q (q (w 0x217c3168442894b 0x111c21784a50606 0xd741dd81170ce6 0x10b41af83b1076a) (w 0x10be226842a822f 0x23ca223c61b0709 0x2b3c33385790fea 0xec41da81170cca)) (q (w 0xd4a08bc44d0776 0x27da252c34f105a 0x1dc0b144bf8b7e 0xed41dd88868c37) (w 0xcc2316c6550762 0x122c541465988b6 0x19cc31985830b6a 0x2a6c00886c90322))))) (q (q (q (q (w 0x3b43818357090a 0x1a6c28286930aa6 0x18b41ad835f0c8e 0xec41da81171472) (w 0x2be433346478776 0xd84364867312b6 0x18b41af85050d26 0xec41da81171472)) (q (w 0x191c34882710776 0x2a6c1ab8702822f 0xeec1d883b5022e 0x195c4078655022f) (w 0x28ca1b0c6550a16 0x128451943b18946 0x19043018b528777 0x1244d2462d855a))) (q (q (w 0x1a32024c27113ae 0x2c62323c0c101a2 0x40c34646578206 0x19c346466581f2) (w 0x8cc113469180be 0x265442b842a844f 0x18ca349c28f0467 0x165431a47039456)) (q (w 0xe760e88513073a 0x2d0402184bd07dd 0x342a7813d12c6 0xe8c1cf83a508ea) (w 0x107c18284ef0a06 0x139410382eb123e 0x171456f8407005e 0x118c1ab839d0c6a)))) (q (q (q (w 0xe762bc88168087 0x10c419876703a2 0x20ca021c7831146 0x15d414485790b2a) (w 0x205c2898a4f0b02 0xe8e2bc8832873f 0xfbe070861111a1 0x180c33b82270a46)) (q (w 0x63c33a86690c82 0x2c444274227855a 0x122c55a87fd01da 0x20ac1568227099a) (w 0xffc0c780310fb2 0x13e438187fc844f 0x1e74152874301be 0xd5c0c7880b044e))) (q (q (w 0x1fb42bc883310da 0x143c28981f91062 0x19cc2c085051042 0x36c06482830e16) (w 0x205c0e7839f0162 0xb741d1422783a2 0x1ed440b850f0afe 0x19a44e542dd8f06)) (q (w 0x143c4188143073f 0x116c40586e905ba 0x117c3f6844d0ffa 0x90e27c82428287) (w 0x15c0f08b6500fd 0x28458942dd80a6 0xdc0928a4903c2 0xf5c16e86030c9e)))))))))) (q (q (q (w 0xbcc118860d02d6 0x1f2c1ca86630cbe 0x614073884313b2 0x9c4121872d1456) (w 0x1f641be81430f3a 0x1fb440b87830dd2 0x1ff422d880b08be 0x16542ea40a1889a)) (q (w 0x2842828820824b 0x7440e781cd044e 0x10e02186e90f06 0x28624883791081) (w 0x252021c0430ecd 0x27320a1c09f07c2 0x205a113c0d30042 0x1d9c28582438afa))) (q (q (w 0x12441f9894685bb 0x77c2f7812a8747 0x105421743d780a6 0x142c121804287c3) (w 0x106453f40438ece 0xb44295858e8487 0x2bcc198880885a3 0x202c1ab8832880f)) (w 0x20fc463080e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096762224659),(1,212945636025492529259076435972),(4,119860593524869),(5,8486475169636828758163),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,1376313),(10,10330428900450345598981),(11,6937396204247692443323926531211280),(12,1315106069726666765),(13,8191327264458147291289),(14,7674638256168252850309),(18,7674566192526900969608),(19,436899197472735254),(21,792726454291046533),(22,972885831676248197),(26,1961826287425753689298559800113078265787056847611368775702),(33,17047003262),(34,3456759802610970293229149224906298101430632452),(35,1035941177416278159),(36,1148524020133961863),(38,1035941177416278183),(39,59848063818106017361830023),(44,32156604294336873187008631993215293213108999553053),(48,76169742915970285777748092),(54,756688859769675848),(57,3800421130838347137049),(70,9408771818932743168154),(72,118761685827734),(73,16980304061),(75,62870046294216368882516103),(80,1967609157000026101533576614035464),(81,131956697071669),(84,846776246755074181),(87,968373436022988947),(119,1010270297401675909507230244912),(122,210562987048992),(139,6678482543293225795697),(143,9445881505703013900445),(144,16980304065),(146,9482770500148490928317),(148,84627500849874128328622087),(151,7181353014),(154,314470019017617724775464173599),(161,7637744768020833730696),(162,227054990180374),(163,693272718202672635502240440345),(167,75564874335441879278280851),(176,756692158841544836),(179,5608377720134768689176),(183,1843393),(184,7969808679346279424133),(186,11275313264),(189,84626873647068122326442006),(192,864777999537676313),(215,9445746381770468876345),(218,1491011),(219,9445602263833949479057),(220,8412530547011919970436),(227,232759023588502154495438037014),(228,170982581846078),(229,7674552683927042113669),(233,1720444884026351671),(234,1031424932129906845),(235,1153027618150523025),(236,1139536063473451095),(240,1324087980348203014),(241,1324114369768120326),(244,1008912431551160473),(246,1040435979809628329),(247,1148555358832697534),(248,6678482549341814923397),(249,9408654724793481027741),(250,1144014372185055295),(258,307041168527758110209454997532),(260,864796144030818462),(262,12483674284),(264,792374714829082662683344633876),(266,1860043277261791305),(267,9445602264933595455653),(269,1860056472676524094),(270,1157563651021733984),(271,76169411045732989051043988),(272,125355601207437),(273,1153061709319430325),(275,9482639882561197908101),(277,160950945671164970507236982804),(278,58337386136381010359820311),(281,972892981656068244),(284,14899929238),(285,1585336894332600351),(287,17181245536),(289,118760410620051),(290,131957436235919),(297,33853833920188962826453008),(300,106115355779217),(301,31133418946813199999639584),(302,72845455265533976401526924),(306,1148557009375207605),(310,17181245526),(311,8486358058452854882472),(316,549710667369995835210221011076),(329,124825649622825273462874167),(330,11437445232199427612719),(334,17114603735),(347,1153061707239088283),(348,4169401049959085899784),(349,106115355779241),(350,140212453967637467543171905156974983249945),(352,8194885795656482901275589967519776),(354,1139516265350832153),(360,1711436585461194781),(361,1026918033095172228),(363,3800421136337113104392),(364,9445872482560169468049),(365,103915996954781),(366,17046683701),(370,106115557081245),(371,9445872482560706338961),(372,12986944728737795022865),(383,16980517080),(384,14905541226988472623148),(386,887312492832915590),(388,84626762872026988114264072),(389,106115691372716),(390,106115691282591),(391,140200686117036),(392,6494042136800291659911),(394,9445881522746383933623),(395,7969862721992052097160),(397,1148524020670726174),(399,140200551833772),(400,140200551743647),(405,38386604753960420403027993),(406,1144019871287656606),(407,869295345343258793),(408,17114603736),(411,711647912471830561),(414,569517707998579934007720591494),(417,636366469308212113727013699720),(418,126459139039334),(419,197370860912702),(420,77077544414117043620905126),(421,7121289985950399848601),(426,711652310518341665),(427,2072801),(428,262474421489161483201370275844),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,80273342496881),(434,3657466509065925752195006043365936717879115780),(437,99143871148963304418385990),(439,125908511432852),(442,1026932878448337028),(445,1612350795918467145),(450,108210888628097959395442760),(454,8191327264457945768071),(456,1035941177416278150),(458,4058747618660606066710),(459,1589840495034294366),(460,7969961814377993674887),(462,139653278580861),(463,15200626076825776824345),(465,29319661214948090383171606),(467,7969916788280345002120),(470,15053020595190753755202),(472,8302007728900404797575),(474,113809252466820),(476,972883632921452694),(477,8302021240249378291847),(478,4685981958111276752969),(479,572010484359241759),(482,13577312605486631723077),(483,12101573059248230965265),(487,7969939308477706453125),(491,255037713055279355440497082375),(492,2097353),(496,14430011540),(497,711647910324084761),(500,1153061709319626942),(503,1961803823506102849459480448224586518935529353112981790726),(506,972895730300788883),(507,6383334645262242160775),(515,140202229071968),(518,623994625845537117522585813128),(527,84121096257632),(530,1148540514955755550),(540,77077913358019462908272821),(541,53332152672281),(546,1013428127752904905),(547,119999095960961311260131400),(548,6715326495144419672197),(552,463918594066161671),(555,38386973733878991520210966),(560,905316444102901908),(562,8301940149613870915732),(565,1724940787072729168),(594,9445602263833949544608),(605,1008928926440464542),(606,1144037465621446814),(607,17114521793),(608,1026939475719528595),(610,1585336894333050960),(613,255044968012293734397047472150),(616,1932106369059069984),(618,77681785949494568201404552),(620,77380144799411771630887057),(621,1031423832416821381),(623,38385793119740826197688342),(625,1013431976379171014),(628,38387195238940657437827097),(631,118761014583444),(632,11437373172956122243097),(633,49020961600016990358915219482994688006),(634,4685981958111478136912),(637,999917878962077875),(638,1080973868241920017),(652,1896049531741986838),(653,103367843486942513972305945),(654,1585320400316342304),(655,15436906723),(656,15089828501747556081668),(657,84628386334138555909193748),(659,4549872033103966266778950729439387015143039042),(662,8855410020321540055152),(663,1148557008569901247),(664,1080994217999302828),(665,1135037413527748780),(668,14093884491596093440062),(670,15237402452140289875993),(671,69520835587228885514117270),(674,279805582297411222430007156758),(677,1148555357825917087),(678,1144046262788341966),(680,1080995317645164718),(682,9335133426783810166805),(683,12987016794579310878752),(685,96716463925153332906426393),(686,4169459609949992132625),(688,8264843959344669401113),(689,125906229543045),(690,38386973832963681350451225),(691,8818548026580757168150),(692,8486470657789723353222),(697,124807321936022),(709,99517077823622),(712,1585389670891126816),(717,1860056471602651158),(721,38387564200847579160322110),(724,8412697195593711812805),(731,16912310325),(737,14942159953224739758086),(741,12986944724889504325663),(747,1751936540138848260),(748,1585320401456832537),(749,1769950938648330244),(750,1787965337157812228),(751,103366375415972),(752,6678523079537558298685),(753,1823994134176776196),(754,1842008532686258180),(755,9371810781190369230996),(756,188574767759422),(757,1445708813008764960),(758,3547445),(760,98966247882776),(761,3318031),(762,3350799),(763,11437260579666835742739),(766,3449113),(768,3514649),(769,3547417),(771,3416349),(773,3547421),(774,3547423),(775,3252517),(776,67297846542059583611342566561849425926),(777,3252519),(779,14942340130748496445506),(780,1783483730447679532),(781,56825896815999337094086801),(782,1819512527466643500),(783,1589827299619561545),(786,3416373),(787,3449141),(788,3579028678406580731912),(789,138550679355445),(790,589387837002604726374606239248603918024710),(792,3547447),(793,279805582297442755326731616278),(794,2097305),(795,100617461989529),(800,3547457),(801,3318087),(803,7896021699202881994838),(804,7895918115861831000198),(806,3449161),(807,3481929),(808,3514697),(809,14610298737421724516418),(810,92368775725188),(811,824258248953766023),(812,2089185),(813,227059285344343),(814,3449175),(816,3514711),(818,7896030706402270937174),(819,1134987379439861884),(824,3514721),(827,3383655),(828,3449191),(829,3481959),(832,1080944183911415920),(834,3481969),(835,69520245214845787398537369),(836,16175005889),(837,2292184661340426184624100681842720),(838,963850593599782998),(839,139101174472878),(840,7895967656007152246870),(841,7969939305728054829204),(842,3416445),(843,7969961829224622055559),(844,31133049917342388127719446),(845,684627416702812184),(854,255041944922882352690147565590),(855,1148538315999994054),(856,657604719426961424),(862,1657386792661942317),(868,4685981958111478079561),(873,140202162643094),(874,1008886589873487968),(881,1860056472676524126),(890,905316444572688532),(891,4422080338314117699579800034803847),(898,12101519029247312207942),(902,100617462030469),(907,16979918944),(908,711649014467035166),(915,945851479941213921694813511790),(919,9408969986663605567636),(920,1396151622303997977),(921,972888032578699411),(922,1585320400987086873),(924,4685909891719199383577),(925,86441664383096057816621070),(926,7932915186250788618268),(927,11806208974138932191257),(928,7932964725840985636894),(929,968374537145360519),(930,16174809152),(931,118210990350469),(932,1265559328744988697),(937,8412530547011919970441),(944,13208440776058034905161),(951,12618036865012607426579),(952,12080185396),(958,1612380483202375750),(963,999919528296767623),(964,11437373174605389684767),(971,972861642218995845),(976,1040432131384615062),(987,99517749035161),(988,1724912745901907990),(989,1945624865596563518),(990,140204713033950),(992,29319919505384022590332953),(993,1400689310684733502),(994,99516809379987),(996,972887482822893715),(997,3800452665382795526166),(998,1148518522240204950),(999,92369245610118),(1001,8486403092793753395252),(1003,1148540514217558175),(1005,8855473082259450224692),(1011,67704494910301063121977368),(1018,125903880372356),(1019,14094442976435948740702),(1026,1144014922813980820),(1032,77078356052819889910890526),(1037,2150098845719558013830939430526982),(1042,1153027619291390109),(1044,106115557138606),(1046,105015844151461),(1050,96716463916146683877253149),(1051,1026900988382969909),(1052,2892057),(1053,99517413433477),(1054,104465887043734),(1055,16913301672),(1057,12618009843414641926169),(1058,9408812373322977894598),(1059,3383639),(1060,16980123797),(1061,3383607),(1062,18740416487078581047050260),(1063,693275741660924309344107044884),(1064,1720444884228038718),(1065,96716463925153882997776413),(1066,1153061708313116883),(1068,1612349146651091017),(1069,314470925933311831188131192863),(1070,3383679),(1071,689133764974657566),(1072,138553902006374),(1073,141304223498304),(1074,141295566454848),(1075,119309091799092),(1076,14563213336),(1077,141304357945408),(1078,141295700901952),(1079,11474383773936447397913),(1080,572017632325910560),(1081,1724931989905735712),(1082,9408979020254427988142),(1083,1616848896913907734),(1084,69521204589670402100478086),(1085,1148518522240098454),(1086,13023838213036252061721),(1087,227055460081734),(1088,436900846740488224),(1089,29319402897473515901288480),(1090,572010484828733462),(1092,824258248953725061),(1093,140204713017532),(1094,1148518522441425046),(1096,3137857),(1098,84122639171612),(1099,55315034644333737204760608),(1100,92369245610036),(1101,1445725306958438462),(1102,38385793097218428873474073),(1103,564548415169990141318080946249),(1104,1134991228737126452),(1106,1080948033208582196),(1107,262470492037476332793191841836),(1108,824256599686299783),(1109,103366241001619),(1110,12617949331),(1111,8486204919017993150497),(1112,77076068480927015890034836),(1113,38386973864497125079121951),(1114,756693258352181276),(1115,103366375415956),(1116,80273342496893),(1117,1139511323186667653),(1118,7969862721992052097172),(1119,1932166842198655008),(1120,194070111248406),(1121,34155733495849772466307094),(1122,972865490711117959),(1123,125357748363336),(1124,125357747929141),(1125,12986944728737794727953),(1126,198092471764557110219083251720),(1127,138548666081304),(1129,633901772863275852881807720476),(1130,125354526547992),(1131,72846082459332233862955144),(1132,96717644530288698296041501),(1133,2576128492272046993798201755557932),(1134,96718751479049957943935007),(1135,116010624778388),(1136,3579028678406714949640),(1137,29319919473868721944264712),(1138,1153061709319880926),(1139,3137847),(1140,15200626076827186176032),(1141,139100905971886),(1142,15302197373),(1143,100617461989524),(1144,125354527137816),(1146,194072325898302),(1147,232759024105024499357919133716),(1148,84627500849876327553220625),(1149,139102046814260),(1151,13023694084103609974816),(1152,29319919406308679548862496),(1153,1585329197751541792),(1154,188572754493472),(1155,279805582297411222432221700118),(1156,14563999816),(1157,17114833111),(1159,84628017399257631876653076),(1161,12101573072442572193860),(1162,1148518522441531542),(1163,8301859076023881072764),(1164,1589814653826416708),(1165,141304357945456),(1166,103366375415941),(1167,99517749108884),(1168,819754092590473241),(1169,864791196093325337),(1170,12138209819673881640968),(1171,900799097895395409),(1172,756683907134595081),(1173,154487893917728),(1174,29319402856925724011560968),(1175,864776896871931929),(1176,864791195288018969),(1177,160950341060645181805954252820),(1178,3579060199205120696351),(1179,819741999438700567),(1180,594280739471172763566899650624),(1181,14563999830),(1183,106389641590200916993515552),(1184,972895731106570390),(1186,62870636653085369849487502),(1188,198092471764665200458632183816),(1189,7379409246058533036055),(1190,16912810037),(1191,1144031964371361887),(1192,137454121574547),(1193,1148548761762881695),(1194,1585329197751713865),(1195,176478126473248),(1198,1540282755445891091),(1199,122060220588185),(1202,96718234826099057001496593),(1203,139654889193525),(1204,118761685811348),(1205,1720444882482896927),(1206,113260906135695),(1207,7379517332449589927959),(1208,9445602264933125587089),(1209,52896666541324006669254792),(1210,17181712599),(1211,38386973864488878741905433),(1213,11437553313092724842521),(1214,1720444884228038750),(1215,2150128559605231334346751075393563),(1216,3137895),(1217,2097377),(1218,5756068777312087449624),(1219,38387564200849228897583136),(1220,15101255873),(1223,1026924081684324520),(1224,16980123801),(1225,6235715653377287422097),(1226,118761350340756),(1227,9372081014208897974367),(1228,1144014922814054553),(1229,1153027619626934417),(1230,65288193085862103666032785),(1231,1040435979809603759),(1232,8194885795656482901274490455908384),(1233,11437373169657520111635),(1235,123709958054038),(1236,7969880736940317376645),(1237,8855401035659521876039),(1238,12101573072442572177416),(1239,972892981387763865),(1240,118210654806169),(1241,9445881521095975510191),(1242,1040432131183132807),(1243,628942455813065196065067876502),(1244,9298023808193663434908),(1245,1031423832416747653),(1246,824251101457080452),(1247,68916815471342982381764756),(1248,100617462079638),(1249,314470018906806646048475709472),(1250,2576145825245948775514051426123793),(1251,963870386419851397),(1253,12987016787980630630425),(1254,9482639882560392560776),(1255,38386604799000266108305439),(1256,96718751334932020552007711),(1257,99517749117085),(1260,57430728741723228324159561),(1261,6494006103054195196039),(1262,9408979013654204031144),(1263,104465887043719),(1264,9408879927867479834831),(1265,12987016787982039588881),(1266,19647332235249631732432918),(1267,972892978166177925),(1268,8194885795656482901272291365355549),(1269,1148518522441425049),(1270,8043748802220925706372),(1271,7896021713497137275014),(1272,103366241173637),(1273,3568273057008844520987282489614879135558271005),(1274,131957302001829),(1275,2097367),(1276,139103656787996),(1277,14647012062339038109700),(1278,16913301571),(1279,855784545857036423),(1280,1143996227424518168),(1281,138553498312800),(1282,1585336894333083680),(1283,131957302001836),(1284,14093884489946423025695),(1285,9408812373322977894601),(1286,1013416029299310728),(1287,1612358493171146822),(1288,54709649410832983379918876),(1289,9297920205609078169724),(1291,999917878961578119),(1292,176480139853886),(1293,7969961827575153287318),(1294,210015244132399),(1295,1148557009039663292),(1296,14905446628856175190060),(1297,1148557009375576286),(1298,9445881522747390484639),(1299,9298163434072474353694),(1300,389327891109150983242244042177918649106438),(1301,1144031963700273247),(1302,138553499181212),(1303,76170591758970140002320532),(1304,138000857333908),(1305,999917878962176135),(1306,62870636594536925292011662),(1307,1135026966690889852),(1309,972864940955279495),(1310,115457101755155197662339103),(1311,96718751334932021088870425),(1312,1589840494832894014),(1313,1860020734723022870),(1314,198092471690878224163793977352),(1315,1967574491353752809556903534403592),(1316,12101519016052702519301),(1317,15827558634415791980552),(1318,886432171481282684980134993958),(1319,8412688190593211465860),(1320,14563328024),(1321,572010485298741280),(1322,9372080983420290474079),(1323,119860593524904),(1324,1860056471401144375),(1325,756690507694350397),(1326,122408425186410819356295234),(1327,119688342092277903713206338),(1329,7895918079571503816727),(1330,140204712902846),(1331,13577366650332836921392),(1332,8855446076609772716231),(1334,131955958874136),(1335,869294244891959444),(1336,77378632022259989718745104),(1337,77379665039928123292680208),(1338,96717644530285399425548319),(1339,69825498456095),(1340,16913080444),(1341,15237582597774652137494),(1342,38387453493357689371549721),(1344,227057674862654),(1345,77380661420845722727334094),(1346,140204712763580),(1347,314470925933212750347128668192),(1348,9298059812248247607377),(1349,4685981958111478136864),(1350,53199193144132843315757192),(1351,6235720160275651002503),(1352,53198639737299335484866695),(1353,4685981958111276548134),(1354,16980386007),(1356,1720444884026400823),(1358,84627500890423567606513681),(1359,17181630617),(1360,756691605327175767),(1361,12986944728737324933137),(1362,4169459609949052469280),(1363,13490257973),(1364,16980386008),(1365,13490258045),(1366,17114603673),(1367,15503523965),(1369,16912810085),(1370,14899929223),(1371,16980385945),(1372,7969817696441138839687),(1373,972895731106242695),(1374,15503523940),(1375,84627500849877976820662289),(1376,16174612605),(1377,972880885753053337),(1378,7969808679346279358597),(1379,92369245610109),(1380,1035941177416278153),(1381,17114529985),(1382,756683908745666633),(1383,16980312257),(1384,118760209186940),(1385,38387453493361538668937248),(1386,16979918876),(1387,14093884482798926438455),(1388,115457101755155196991250463),(1389,3800466180030908145696),(1390,69520614082128731387387936),(1392,96716463925156082222342169),(1393,29319661111342756347977748),(1394,2150175607069896720337864199553028),(1395,11437553318590417379350),(1396,1035949974515990728),(1397,9371765728147973546037),(1398,999919528296767638),(1399,100616455241875),(1400,972865490711109768),(1401,17114833112),(1402,1148555359906439358),(1403,15237402453789557317663),(1405,12101528030949210136644),(1406,1540282755446136851),(1407,76772988160501108053827657),(1408,105015642783903),(1409,1540287703248461831),(1410,96717644530288698027540505),(1411,38219686411668413205998678092641648788),(1412,103366241173657),(1413,38387564200849228897525792),(1414,38387564200849228427763744),(1415,84627205701971148200394772),(1419,6678405983748827086872),(1421,869295345343234214),(1422,8264965591174996852832),(1425,8302007711304795758740),(1426,188579062997086),(1427,869298644213735593),(1429,9408979020254293754028),(1430,11437553330685716389913),(1431,13245334264205453828151),(1432,1139510223205376148),(1433,125357211492416),(1434,1612350795918270511),(1435,123708883837075),(1436,1148555358832697503),(1437,6678405983749633261592),(1439,139101643276316),(1441,572017632728301606),(1443,13245334264205454065726),(1444,96718234970215894479208465),(1445,115457101755155197461012511),(1446,12101501001654192971784),(1448,7969817686545936883848),(1449,29233155004771096109321830248753300217136857399302),(1450,702645111263600673),(1451,65287897906426778783719557),(1453,8376897640729629046573412863066116),(1454,16980230312),(1455,1892532),(1456,13023653535211940134932),(1457,240186664709671662481907589140),(1459,105015844151468),(1460,15237582615368918556697),(1461,16980230172),(1462,3579060207452061687830),(1466,15503392792),(1467,17047543934),(1469,1585320401457127453),(1470,756683909819277361),(1471,1080956279209861169),(1472,1008890439170834528),(1473,51083240913905368058355783),(1474,125359358738485),(1475,17115778072221370549703599503903555609),(1476,15369404468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722802,get4 s2722802 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722802 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2217c5050ec9 0x10ba272c42b09ae 0x168c40f44f986ae 0x1fac2c0821d09f2) (w 0x119c20f849f0606 0xe6426a421d86ae 0x1d921ccc4670472 0x119c48b813f00be)) (q (w 0xd5c06980c30cce 0x29e410e872a89ab 0xe643fd84d50356 0x130c2c0891710ca) (w 0x34c061866708ce 0x118400944d586ae 0x216c12788a11386 0x143440f882f0a6e))) (q (q (w 0x1b0417e821d0a06 0x6ec3d9872b132e 0x2ab40bc81bd0356 0x10b4261841f06ae) (w 0x30c509876489f3 0x119c27c813f0276 0x21942c044f986ae 0x15f428588148a57)) (q (w 0xd5c3b283571142 0x20bc28787648a9f 0x284c0a045ef86ae 0x216c39580f70356) (w 0x107c2f7854f09f2 0x119c282881f0986 0x13941ba441f86ae 0x25d420a83e1132a)))) (q (q (q (w 0x119c285841f0ff6 0xd5c3b2854f06ae 0x107e1ab876486eb 0x1fec08383990ad1) (w 0x107c2828513043a 0x160426a8b230e56 0x119c26183750f36 0x284c4e6421d86ae)) (q (w 0x119c2c085130f92 0xd5c10e88a10f02 0x1eda10ec3570eca 0xd6c1d280ab0466) (w 0x135c09d88c50282 0x135c4624375935e 0xdd61ba841906be 0xdd411388df09c9))) (q (q (w 0x130c10e852a844f 0xe1c004421d88ce 0x15e410e437593da 0xe9648587808733) (w 0x12e4264887d0e21 0x134433e441f8916 0x14d42a188590efe 0x1bbc0c8841f0f7a)) (q (w 0x1de43e9848511f6 0x118c3ba86cd16be 0x1dcc22d886708be 0x1cd21d2c781074a) (w 0x2bca20fc53d0cd2 0x1c421d2c781074a 0xbf41a344d18202 0x111e2238618868f))))) (q (q (q (q (w 0x1de226aca810cd1 0x13963bf86c916be 0x1dc41d287830a0e 0x76428784e489f3) (w 0xe4c1d2878309f2 0x19d2272c7810ee2 0x1bbc12580530c5a 0x121422b89491206)) (q (w 0xddc08987691242 0x8e421f871101be 0x674569848b0932 0x1e0c3c0877b0eda) (w 0x1dcc20a844d074a 0x115e3b883ff09ca 0x122c24c84d10471 0x1344439853889a3))) (q (q (w 0x1b3424286ef032e 0xe943c187db08ae 0x143c3bf83ff09ce 0x1134567876b0ee2) (w 0x115e3c084e50ee6 0x1c4408989ff0679 0xbcc17e83030ed2 0x1054567876b08ae)) (q (w 0xe943c18781089a 0x13943b987710726 0x24ac54e433d89ce 0x14143bc43a58802) (w 0x1e0219ec74b067a 0x15e419e877506ae 0x269a19ecb890eee 0x2ac2bb44578226)))) (q (q (q (w 0x1abc3c383908157 0x15402985dc8723 0x1054227843e89a3 0x13e624c88b289cb) (w 0x2bb2295c8551089 0x10fa2a7c4590202 0xf6c2eec44d082a 0x17be20288ca87b7)) (q (w 0x133218bc101062d 0x288a316c499030a 0x110a32fc5430966 0x34c4f3438f871e) (w 0x1b362ea89f68ce7 0x2ad411c80a706b9 0x66c55f40a78bba 0x1bbe52f84c886bb))) (q (q (w 0x194a2d3c5a7054d 0x156a381c0b309a2 0x2604507455b85fa 0x224419a47119696) (w 0xad410c8b668e6b 0x2b2239bc203056b 0xe864a084430742 0xd22340c3610d01)) (q (w 0x60c37543498b12 0x1da608189b48e97 0x9c448f87cd0bcd 0x1adc0c3871e8bcf) (w 0x1db62bd87fa8ed7 0x295a3b8c57b0fd5 0x2cea3b9c47108f2 0x27ac4cc47758192)))))) (q (q (q (q (q (w 0xa5c0f182988eef 0x52e0a5817283c7 0x2a7a14cc5b90629 0x41c33243158b92) (w 0x115e25384568b73 0x1dd22a7c4af0a9d 0x6a4547466581aa 0xeee20d83ba8353)) (q (w 0x14aa111c5b50445 0xf741ed441b8966 0xd262b6834887b7 0xe8a0a3c2ab028d) (w 0x6145b1437986f2 0xe960cd83a48747 0xf5a295c941160d 0x65c02c43d781d2))) (q (q (w 0x15b61568b5280b3 0x26e23bac0090d01 0x15ec40f4779840e 0xac615882968ef7) (w 0x63c17e87351531 0x20a410b82868eff 0x13dc2a485710692 0x1e4210bc5b10b5e)) (q (w 0x104412e43498af2 0x13de268861884bb 0x5a4165837b12fd 0x1cfc07283c103ba) (w 0x1cac51b8a9302fa 0x128425187090fd6 0x209c23e8513094e 0x19e430686410faa)))) (q (q (q (w 0x207c29c86a30d3a 0x143c41782fd0a0a 0x13c43fd41698916 0x14e4351863102d2) (w 0x143c282882f103e 0x5a624582fd055a 0x149a196c16d0659 0x29241de8521093a)) (q (w 0x19ec32886830d3e 0x1d8429b867d0cee 0x87420386e71066 0x130c3ea882708b6) (w 0x20bc3f5837d102a 0x1414285850f103e 0xdee3fd87650a26 0x14dc3fd887710b1))) (q (q (w 0x141440f84071066 0xbf415686988943 0x14863518a9889e3 0x20bc25085130fd5) (w 0x1d94261845b0a1e 0x874373437b86f6 0xddc1a384ea843b 0x20cc29b816909c6)) (q (w 0x1054287882f053a 0x1c2444d885282d3 0x1c343c0847d055e 0x20cc22b872b0606) (w 0xa762618865053a 0xa7452784d3014d 0x144c20a81690f36 0x25d4432850f105e))))) (q (q (q (q (w 0x142c282881f0986 0x8743b2837b08a6 0x664127855a82d3 0x9e650b8278843b) (w 0x284a14ec19b0d81 0x76c4d1437b8f92 0x18603480608943 0x1a62c384b10b5d)) (q (w 0x134e40f86c90fd5 0x16cc12785351549 0x1cac0d3816d0d82 0x37c31985450916) (w 0x20cc09e81410e5e 0x1f241ff8b0d1426 0x143c41785130fd6 0x14143d9881f032e))) (q (q (w 0x5a4231880903d2 0x13ae3b284e38e12 0x149e08280fb0ccd 0x14ca11bc23704d5) (w 0x10ac11b856b09c2 0x13642d888550412 0x11742e084a90a86 0x5a440442378812)) (q (w 0x1bd41bd814084d7 0x1821bdc76501aa 0x35409e84610e66 0x1f24509813c80c3) (w 0x1026030876501aa 0x13ec04c850114d1 0x23c236821915d2 0x1de45168a2f05e2)))) (q (q (q (w 0xa2c0af82730386 0xf340178029060a 0x1054082852706e2 0x9ac26180d51362) (w 0x23e1bd84090262 0x144c3f58a890995 0x1fec24a84e30362 0x7a4282808f103e)) (q (w 0x1cac20480df0eca 0x5e413584c301aa 0x13ac3fd408f86f6 0x23c0d080d50202) (w 0x8446f41b186f6 0x13aa1e6c0d50ce6 0xdec04781a101aa 0x18401682788813))) (q (q (w 0x28b44d881b1027a 0x130c20a8a2f08da 0x23c0d080d504d6 0x118c20487fb06f6) (w 0x10540538a4e805b 0x65c167888280c3 0x92c17c8b04811f 0x9e624688808363)) (q (w 0x13321bdc0e70a89 0x32c5ab440987e6 0x10d400a83588197 0x4a6074812888c3) (w 0x11a254c2490039 0xf9e1ba804787ce 0xcf203dc3cb00f5 0xb8c19e44cb9052))))))) (q (q (q (q (q (q (w 0xeec1d8800c89b3 0xeee2bd88148763 0xab40ce88ff1395 0x138e2bd833c89c3) (w 0x964131830d0295 0x98e03a809884b3 0xcf21c7c105071d 0x4c456244eb8e5e)) (q (w 0x15ec41741318266 0x13ee07b86808267 0x1d52299c5791025 0x144c3b145498a1e) (w 0x31c340456b8fd2 0x15ec0b440c781b2 0x1a662bc87ea8b83 0x15ac2a4c50d0a91))) (q (q (w 0x1bd62568aec8ad7 0xa3a399c30512d1 0xb8e1718a1f13ea 0x1e0608a810d0d01) (w 0x104a016c02d0dcd 0x116c3ac441387be 0x1e1e2bd826a8f07 0x106a1e5c3cb0825)) (q (w 0x1c4a209c5470716 0x124c24a879d1672 0x14143a6441b8916 0x89e06a82268f5f) (w 0x1d5a3e6c505155d 0x5a428181d9152a 0x1f4e28284ff0f9a 0x1c3a3edc325133d)))) (q (q (q (w 0x2d744a0811314ee 0x10543a78af30ece 0x13fc41f8121089a 0x2aca3d7c7af0a0a) (w 0x1d5c3ad850303b2 0x1d6428284ff0f5e 0x9aa3d7c5050fa6 0x15e43d9480f8af2)) (q (w 0xd7a414c7a9102b 0x16e09c80cb00b6 0xcf4065c0db14dd 0x3b41568b0e8273) (w 0x180c33a89ca86bf 0x14c27981e29083 0xcea0f1c12b0166 0x1a5431f858f0426))) (q (q (w 0x84e16685fb0c02 0xb3657b86690b95 0x10d2279c4fb0275 0x2b9a079c0f306fe) (w 0x122c06f85a111ce 0xdfe17e843f0886 0x1d62221c8f10dcd 0x89c2c044fb8a0a)) (q (w 0x138c5ba84fb08ce 0x2dd427d8ab704d6 0x13ee399833c844f 0x286a2d0c5050e9d) (w 0x19cc29345cb8202 0x6cc1dc80cf0282 0x141456841b3882a 0x1d6c2bc84630b42))))) (q (q (q (q (w 0x141436584ff0a0a 0x1cce2828abc8b43 0x13ca144c2890679 0x13ce0d38a3b02e2) (w 0xb3242bc0cf0dd9 0x1f3421742cd87fe 0x23740cb86ea885f 0x2645bf47cd8672)) (q (w 0x29ec31c87cd0492 0x37c1ee83eb05fa 0x172c4a085dd16ee 0x16a4011838b13c2) (w 0x1214527802908ea 0x89c20a89690902 0x1ebc28285a10026 0x10bc280873309ba))) (q (q (w 0x30c1c78680844f 0x1404113841501a6 0x13740ec87568187 0x10bc39985050186) (w 0x140c28286cb08c6 0x89e47a893e8187 0xe3e043832902e5 0xe3c0f982db0c35)) (q (w 0x7ca0a4c0c50292 0x58e1c7816300ee 0x1d92217c0ed14c5 0x15d40dc45a194b6) (w 0x2bcc41f41b9949e 0x186e2d0874e8b53 0x10a621184290d25 0x1d92399c00d0ee9)))) (q (q (q (w 0x14145678775955e 0x17e453d874e8f9b 0x940c089290246 0xfac25a803d0382) (w 0x29c06f868107ba 0x1a4c4a080b101ba 0x12042ca87570e66 0x16642ea81d908ea)) (q (w 0x1f3449887d3023a 0x1ebc14885050186 0x14042c084ff0982 0x13fc28285a8804b) (w 0x76420a87568247 0x48c5bb85d5004a 0x140c3e687d30a0a 0xcf4280858109fe))) (q (q (w 0x9628185050eaa 0x1c3a091c80f0ffd 0x24c40c0c74f126a 0x1d5c2a587590522) (w 0x10a44f08a3105b6 0x30c3d78423005e 0x13fc26087330372 0x14043e685d50a0a)) (q (w 0x121406d84770906 0x10ec387402f8fa6 0x15d44e9854b0eb2 0x25a421587570ade) (w 0x141406185d5005e 0x140427f84c10e66 0x121406d84770906 0x1ca2017c7d30f9a)))))) (q (q (q (q (q (w 0x19a438a871b1396 0x152c179853d083e 0x6020dcc5470b5a 0xa340ae815f011a) (w 0x6e42b785710466 0x104c3ab82911262 0x13fc2608733005e 0x11dc24180db0a02)) (q (w 0x30c3d785050f9a 0x15c4119828c811b 0x6062d5885502bb 0x1c3a0aec56f02b9) (w 0x5742d682f3083e 0x23416d81810972 0x1d5c2a382911262 0x1304399802f0826))) (q (q (w 0x120c06d850109fe 0x30c28287cd08ee 0x1f4c28287590f5e 0x1d6439c8828805f) (w 0x23606187af0eae 0x177452784b50891 0x23420a838b1282 0x1304399802f16ee)) (q (w 0x11dc241850109fe 0x1f34012848501b6 0x4743d782910fa6 0x140c19e85050186) (w 0x2cdc2398732804b 0x3c399402f88fe 0x14143c18024811b 0x6062bc87fe82bb)))) (q (q (q (w 0x1fc20dcc93b0049 0x14140dc428d8af2 0x66c4b886a68373 0x85a1c5c1790322) (w 0xda45bb83650942 0x204c2458493091a 0x19d448184c71046 0x17fc301884b0c9e)) (q (w 0xd740508a450bf2 0xa440da80570802 0x1ebc00980ed0a02 0x30c0dc857f09fe) (w 0xcf4282815d004a 0x10c44cd8aa08143 0x240c33488470d56 0x3b428080a10ec6))) (q (q (w 0x30c0dc857f0f5e 0xcf4282815d004a 0x30c2bf838b0143 0x85e19e815d004a) (w 0x2dda1aec5050dd9 0x3b420f88850636 0x85c17987af0026 0x30c0dc835d0322)) (q (w 0x292a10bc50502ba 0xa5c1a9862f02f2 0x28218dc2f3105a 0x24a418d834f02f2) (w 0xb84065898f036e 0x4c27f857f042e 0x1ebc0dc80ed0a0a 0x286012833d0186))))) (q (q (q (q (w 0x1dd2065c4fd0d7d 0xcf20dbc505090a 0x120c04641b981b6 0x1643b1421788ee) (w 0x1d7c3a78291036a 0x180c33a86010c7e 0x1344095850100b3 0x6d4273884b0002)) (q (w 0x3b40ae892f0522 0x1bb405087af0186 0x1342000c613036e 0x17e41af812b0166) (w 0xa440da86530002 0x30c076815d125e 0x1d7c050874f0f5e 0xd7a000c1b70dda))) (q (q (w 0x19d4318860303c6 0xde401380010a3a 0x139c076874f0dda 0x24bc3d78291036a) (w 0x57406180a1036e 0x1414012844d0eae 0x428289308003 0x1ebc14880a10186)) (q (w 0x448480248003 0x11343ee40018a0a 0x2904264402588be 0x30e22f87ea8143) (w 0x576542846d0119 0x2d7a0dbc57d0fe1 0x232000c00104f6 0x21320f1c4750902)))) (q (q (q (w 0x18c44bd431b8556 0xb2426f43538d46 0xd9628588c686bb 0x2b821b4c2ad0efd) (w 0x129c3f8438b855a 0xd940b443dd8e42 0x27421b2c51306ae 0x15e40b44413849e)) (q (w 0x10a606487c48847 0x10c6181889b147d 0x107620e810b0881 0x10ee4bd83070f85) (w 0x11ce38781830e9d 0x1d8c24584ab15fd 0xc0c24c80a088ff 0x15b2050c19d0a6e))) (q (q (w 0x934158820503be 0xcd4573829b0496 0x190431886030672 0x44c3a681f50a42) (w 0x1d440ce80a10e1e 0x1d3c06f875f0026 0x14dc2e387590b92 0x43ae85c50ec6)) (q (w 0x2863b285b50ece 0x7d438787b91411 0x1b2c08381010e9a 0x1d8c3ac85370142) (w 0x17142e3874f0ece 0x1d9400985c90b6a 0x28606f80010eba 0x1634050843d0b01)))))))) (q (q (q (q (q (q (q (w 0x1aac4948b4c8143 0x1aac4948a46840b 0xb8419e429b8026 0xb86283875a8563) (w 0xe4c2e781d904d9 0xb842a484dd0eca 0x1054222426d9582 0xce61de875485c3)) (q (w 0x1d7448486c91275 0x1d8c0b787590002 0xfa40f1443d84da 0x16fc0ec852f0943) (w 0x11343ab843d0ece 0xdaa253c26d08be 0x9421b5c5250a52 0xdac2ac855f0a76))) (q (q (w 0x13442eb86230c8a 0x193434282d10ede 0x1540298695108e 0x19a4336866f00ae) (w 0x64426782b90cd6 0x1c3a168c37d07fe 0x210c10281d783ae 0x1d9c2df865d0c9a)) (q (w 0xb44376837d087a 0x11343ab84a70eca 0x117c3aa84630d96 0x9b43b1816f0eb2) (w 0x1d4419980010eba 0x6140eb86aa840b 0x1d9c2df84cd1546 0xb4437683ff087a)))) (q (q (q (w 0x118c365844d0eae 0x19b43a883330eba 0x1d6425387650eaa 0x422f820502de) (w 0x1c3a0ebc26d0ec6 0x75c2458495023e 0x129c3b282d10dda 0x11343aa86cb0eae)) (q (w 0xccc3a8845f08c6 0x9b43b180010eba 0x1d9c2df816f0eb2 0x75e565811f887a) (w 0x8160b982591469 0x295a12cc11f0b01 0x120c23b89450112 0x1b2c561833c85a3))) (q (q (w 0xdae0bc81910af6 0x1b2c4a781010771 0x1d74202819b09ea 0x1d6413687630002) (w 0x75c3b3811f02de 0xf6c26287568773 0xee435582d107e2 0x1bb4241847714ae)) (q (w 0x2144350867106d6 0xbcc19f830d0682 0x1d6408f80010eba 0x1d9c136876302de) (w 0x96612c817903ae 0x1b24168caab0ea9 0x1d8c000875d0eae 0x12d4102433f8ece))))) (q (q (q (q (w 0x1aac044833f07b6 0x120c23b83b914ae 0x75c0b7875904da 0x2672102c25902f2) (w 0x1b2c3558a3b0f9e 0x8143768191032a 0x5e408f816f0eb2 0xffc0368140832b)) (q (w 0x1bb435584f5019e 0x5fc0c484990d96 0x1d740ca870f030a 0x1d6413687630002) (w 0x75c3b3811f02de 0x1d1c271406d82f2 0x28b40858ae906c2 0x8e420a8a330e1e))) (q (q (w 0x21c4245894f0932 0x1d7429b87590b1a 0x24a20c4c7670002 0x1b2c1b08aa50952) (w 0x40408583ff11c2 0xddc1f38755034a 0x105451983750e1e 0x12641ed82390bba)) (q (w 0x21c452b848b129e 0x14dc3ac848308ee 0x6243b380010eba 0x5bc08f81d700da) (w 0x2b3a036c26d0ec6 0x1b60368765023e 0x133a08fc3531411 0x1b243b3416f96c2)))) (q (q (q (w 0x65624587c08313 0x75e249819110e1 0x12cc42283e511c9 0x226442786ca840b) (w 0x22f212cc0130162 0x27c419e426d8202 0xd061c385ca867f 0x1c604e801d00e1)) (q (w 0x1952168c3ff05a1 0x10544ca83cf07ea 0xd4c01e83a686a7 0x282c52b809106da) (w 0x112c35784150896 0xd8642e8a9886a7 0xdcc3b382370a29 0x3ec0be865509be))) (q (q (w 0xec44a086ed01be 0x26543b9847d0b42 0x4c036842b0e9e 0x163420a84550522) (w 0x8aa11bcac70e1e 0xd7419e80db0c36 0x2c42c6801301ca 0x1b2a1b5c333060e)) (q (w 0xdae1b58387958e 0x60c0be88570d95 0x1b43a7436b86d6 0x19643b3436b86d6) (w 0x6e21b5c36b074f 0x1d3c2c6861b0592 0x4c072822a8593 0x1d640c582fb0162)))))) (q (q (q (q (q (w 0x1b4164874f06d6 0x250452b422b870e 0x10541d0436b8dea 0x37c3ab8001027a) (w 0x4c14b878914a2 0x212c17d86cb0456 0x1d3421c84e2870f 0x265425b870f0456)) (q (w 0x10542868ae90a0e 0xec61d78001089a 0xebc20a80d5137d 0x116428685070766) (w 0xbcc41e81f48767 0x122c2c5811114a6 0xebc20a8ae9132a 0x6741d887670002))) (q (q (w 0x1d3c19e83b30d96 0x90c32a43b980da 0x10541b687470d2e 0x186a121c33d0772) (w 0x1a8c3208a3f0906 0x1c3c18184990b3e 0x1b2c1d887670026 0x1d944a6833d0766)) (q (w 0x90a1b6c06d0e9e 0x1d944a6836d089a 0x105456389948487 0x10921b6c765089a) (w 0x277c3a681f50e7e 0x1d3c009833505e6 0xe241a943b180da 0x25f448187670eaa)))) (q (q (q (w 0x18e431f885d0ce2 0x162c053848b0762 0x6742bd833d01ba 0x2654164836d0d96) (w 0x90c3b1844d082a 0x1d3c000875d0eca 0x22344a7424380da 0x1764387874d01be)) (q (w 0x19c4487884f024e 0x4c31e863f0bfa 0xdb63ab806d0e9e 0x229c33a84910bb1) (w 0x96401386030426 0x277c3a680ed05ea 0xcd419d82f30452 0x1b2c3768b5506da))) (q (q (w 0xb2444c80db0b16 0x1d7c00987510162 0xcf43ab806d0e9e 0x176424186ec8427) (w 0x3b42f3874c8763 0x11821d9c06d01be 0x19a4301884712ba 0x1d7c00983b10cea)) (q (w 0xf0410983b3004e 0x674000875d067a 0xec63ab806d0e9e 0x26843bc88b70e99) (w 0x16bc2dd87630aa2 0x1cbc19a82f30b66 0x43af80130c36 0xebc241806d0e9e))))) (q (q (q (q (w 0x1d7c3a884910c2e 0x1d3c0ce83b3004e 0xec4245894f00da 0xcf43b283c10426) (w 0x2df21d8c2430eae 0x20d43b1870f09e6 0xcec0fa874d0b76 0x1de40cb88d904de)) (q (w 0x178424186ed043e 0x118c31a84ef1612 0x400983b10d96 0x84c19e806d0e9e) (w 0xec63b283c10486 0x1aac4a9848b0bdd 0x16ec27987630aa2 0x2b5c1c387670e1e))) (q (q (w 0x1de4178826f0e9a 0x247c24186ed043e 0x118c31a84ef1612 0x1b43a780010d96) (w 0x84c19e8757075e 0x21743b283c10486 0xec431f86710c72 0x2cc1ac843285e3)) (q (w 0x9c1e0875f0dda 0x1d3c0ce80010eba 0x120c121875700da 0x6741d98127002a) (w 0x18f442385fd05e2 0xcf410983b10c72 0x1b43a787650026 0x15ec12187570782)))) (q (q (q (w 0x33419e40158eca 0x90e5638764819b 0x11642a7834114ad 0x28fc1818a1885e3) (w 0x122c52b84af0e1e 0x1d3c00982391282 0x28621a0c41500da 0xd6651f83030932)) (q (w 0x162c3a6835d0679 0xd6438781110226 0x674009834101be 0xd0603682c90e9e) (w 0x2ad41acc58b09c5 0x4541ac4387896e 0xe1c387822b0e9a 0x5436583410ece))) (q (q (w 0x1d9c1b587650486 0x543b284150682 0xcf2115c2430d96 0x4c5714341907a) (w 0x2c43ab874f033a 0x16412c435980da 0x20f4034874d0b76 0xdb41d4833505e6)) (q (w 0x674009833d0426 0x1b416487570e9e 0x1c3c23b86ed08d2 0xdae2bd80b106b2) (w 0x96402c85bb056d 0x20f40bb874d02a6 0x22c1b6833505e6 0x162c06483ab0dda))))))) (q (q (q (q (q (q (w 0x15ec19e821301b6 0xdac52b83d30972 0x67400983590e1e 0x2c416487570e9e) (w 0xf0c109405980da 0x6742bd8159099e 0x1b405882c90e9e 0x180c33a85fb0c0e)) (q (w 0x15ec19e80db0dda 0x15ec44b833c8117 0x1643a68767129e 0x22c09380df01da) (w 0x67405880130eae 0x8aa02cc06d0e9e 0x90c3658059089a 0x14aa02cc0150eca))) (q (q (w 0xbc422c800b00b6 0x1bb435586cb0202 0x65c0cf819d0e1e 0x1d3c00081790316) (w 0x2ac32a405b80da 0x295c1c485870dea 0x282c1b883530a3e 0xe42045c41506de)) (q (w 0x2462055c3b7095a 0x1d3c3b189cb07fe 0x141c06dc75500da 0x18432a80fb0d96) (w 0xdcc4764061889a 0x12cc025837700c2 0x2ac52b86d3108a 0x5400087650116)))) (q (q (q (w 0xf841b18415089a 0xafc349404b80b2 0x1d341ae84df067a 0x4c11c801b01be) (w 0x1054226806d0e9e 0x72c56684f88037 0x41c38786550e9a 0x12d41f580fb020a)) (q (w 0x295c517894107b6 0x130c3b2801b08da 0x1054226801500b6 0x1d54025876700b2) (w 0x11b425a8a568037 0xa4206829a80c3 0xddc32a80db0046 0x177457480df0216))) (q (q (w 0x1c3c0308239156a 0x1d5400d86cb14ee 0x130c036874f0002 0xf841b1801500b6) (w 0x56025876700b2 0x1d9400a836f11d9 0x9d419e401580b2 0x2aac0008adc8037)) (q (w 0x1254036874f0316 0x5c40b040238e1e 0x118c4a6833d0276 0x16400a87570046) (w 0x67c35581790eca 0x1b43a7819d0d96 0x4ec1e681608053 0x118c2bd833d0282))))) (q (q (q (q (w 0x12e0aa8165116a 0x1d6c28489070ea9 0x1d3c000875d0af2 0x253419e83b300da) (w 0x1d94011804b0d96 0x5d400a875700b2 0x1014047404b8eca 0x118c27986ab16fa)) (q (w 0x154c036874f0026 0x155c2c7405b867a 0x17ec30186950cea 0x133a030c933024e) (w 0x14a45ad408b85a2 0x19ac33486950b1e 0x18405b80b30116 0x16c36583b3004e))) (q (q (w 0x186c0ba894d067a 0x8c014804b0dda 0x4c02c80150eae 0x43ae87650ebe) (w 0xcf2011c06d0e9e 0x2e41084029923a 0x73419e404b831e 0x16e143833c80b3)) (q (w 0xcf2030c28b0679 0xb5419e408b9076 0x36e16f833c811f 0xcf206ac0d50679) (w 0x35c19e410b851e 0x316062833c81af 0xcf2060c0c10679 0x34419e40c98192)))) (q (q (q (w 0x37606e833c81a3 0xcf20a9c1cf0679 0x9ec177416184e2 0x72e13f833c82ef) (w 0xcf20e6c2830679 0x9cc19e41cf8502 0x7460e8833c8427 0xcf2115c2850679)) (q (w 0xbac19e424385da 0x9c62ef833c84b3 0xcf2139c27b1245 0xb6c19e42759176) (w 0xa06477833c84ff 0xcf2141c9eb0679 0x247c19e42859362 0x87e10f833c850f))) (q (q (w 0xcf2145c8eb0679 0x270419e428f922a 0xade4dd833c8537 0xcf2164c8890679) (w 0x1d4c19e42d193de 0xb6e45b833c85ab 0xcf216fc4c10679 0x99419e42eb93a6)) (q (w 0xbb64cd833c84cb 0xcf2177c9df0679 0x29cc19e42f1936e 0xd764ee833c86b3) (w 0xcf21b5ca710679 0x75419e436d8e7a 0xc16182833c83ab 0xcf2057c0af0679)))))) (q (q (q (q (q (w 0x1edc19e436f89b6 0x7a60f4833c86e3 0xcf20b8c1710679 0x1c3419e43738f92) (w 0xe26402833c870f 0xcf21c8cb270679 0x1e8419e43a9962e 0x7ce0f9833c8757)) (q (w 0xcf21d8c8ab0679 0x284419e43b39162 0xee6584833c876f 0xcf21e1cb310679) (w 0x9ec2f841ed83da 0x7c60f8833c84f7 0xcf20d7c1af0679 0x45c19e42238446))) (q (q (w 0xf3e349833c822f 0xcf21f0c6570679 0x12419e43e5915a 0xf9e2f3833c8093) (w 0xcf21f5c7770679 0x158c19e43f18cca 0x1016518833c87eb 0xcf2054c0a90679)) (q (w 0x18dc19e43cd879a 0xb6016833c881b 0xcf2212c6470679 0xb8c19e41318262) (w 0x10ce279833c85c7 0xcf20a4c1490679 0x10a419e416382c6 0xe1629b8384867b)))) (q (q (q (w 0x10a608781090d19 0x1d5a21cc9251359 0x112e3f8843d8a16 0x11560ee824b1139) (w 0x2ec02a83670871 0x17dc0e98045114e 0x123c24b884b10ba 0xe7c29b83ff15a6)) (q (w 0x67422a868b049a 0x11615482fd0a6e 0x74e2c482130aed 0x1b8a0a8c46f02a1) (w 0xe3c13f43678926 0x6c42b6416382c6 0x1904301812b00a6 0xab40cb89cb0cea))) (q (q (w 0x111404641b181da 0xe3e23c8471082a 0xe3c17085110ee5 0x3c424a87ca85c3) (w 0xe7e24f83bc871f 0x1c211dc17f0475 0xb1c4f240718822 0x111615684de8873)) (q (w 0xe6621e83990fe1 0x1a3221ec50b0519 0x28ec578814101a6 0x1a2a069c06b034e) (w 0x1c7222ac24f033e 0x115435a80d314ee 0xbf41cc87ef0552 0x1fe457987fd0a6e))))) (q (q (q (q (w 0x43f987fb0a1e 0x105c1d786f688ab 0x91c527854d07be 0xc440f3808303a2) (w 0x34c12b811b138e 0xdcc348813d040e 0x1654054408381aa 0x70c0b2885f02a6)) (q (w 0x50409e832d0106 0x18d41b983c30d22 0xe4c22a848501aa 0xa443d283990002) (w 0x4745288af30a1e 0x1f72041c43d0ff6 0x6da041c0830a26 0x16e445440a98a16))) (q (q (w 0x34e0b080d1084a 0x34c16485b907cd 0x20e041878d0152 0x1fec08e8a51159d) (w 0x20e3ab8083087a 0x1d5a054c28b04e1 0xf2424440d38a1e 0x24dc217878c836f)) (q (w 0xa7614e86e68387 0x21c214cc29903c5 0x88a188c537032e 0xcb653282f310a6) (w 0xcb43b380f515b1 0x65c000875d0026 0x3d624a806d0e9e 0x18341c083831451)))) (q (q (q (w 0x2b642f486a3086e 0x14c2196c2fb01e2 0x222c54282090a12 0x17cc196876714ca) (w 0x93c12587550c3a 0xb3415f82c30596 0x3d43a6883514ea 0x4c3af870f092a)) (q (w 0x1d3c0cb80010eba 0x1f5a07ac55300da 0x8261938a650902 0xcb61a083f51379) (w 0xba21c0c4a30ee5 0x197c5ae42e98802 0xe6625a8b5c8707 0x28422043af8bba))) (q (q (w 0x113420a83af0732 0xe6622682fe8143 0xebe0368a770e9d 0xffc1e4c8731695) (w 0x62c24c83990ec6 0x1b43a780010eba 0xfd63aa80a10e1e 0x16d4102c20503c5)) (q (w 0x1d641fa87670706 0xe0e226841508f6 0x12041a9847506e9 0xd4c1d7876686a7) (w 0x1c3c1c182e10eb2 0xcc43b340a18142 0x543ac844d0663 0x10c40ba43538142))))))))) (q (q (q (q (q (q (q (q (w 0x137c3a684570e1e 0x43ae8013031e 0x37c1a987650e9e 0x1bb422684150882) (w 0x543ac847d0c36 0x1d320bac0a100da 0x1b2c080895f046e 0x1054000844102ea)) (q (w 0x1d641708765089a 0x1d641c080a1002a 0x1d5200ac0a1002a 0x1d6c33c85090ec2) (w 0x1d3454c85790d3a 0x543ab806d0e9e 0x286000875d0a6e 0x15e4179832d0eb5))) (q (q (w 0x4c3518641066a 0x5d60b0806d0e9e 0x9bc4de87790051 0x5d42ce82f30682) (w 0x1b2c23e86ed031e 0x1b43a7816107d6 0x43ae85370b1a 0x260a050c0a10af6)) (q (w 0x2843b181758b9a 0x28423e861a8143 0x116c198858d00da 0x8de23d81688143) (w 0x3c421c40a18142 0xc0c39a42e185f6 0x1d5c30d83a712d6 0x1bb40be8013002a)))) (q (q (q (w 0x11ec036874f08fa 0x8a050c0a10e1e 0xcb6050875915e6 0x1d343208a2501e9) (w 0x1d544e581b10cea 0xcb4231845f0d96 0x1ef45ae85430ec6 0x1d3c3a8875f0b6a)) (q (w 0x8c00a875700da 0x76207ac0a10eb2 0x1d8a0d8c50d0a0e 0x43ae81b10622) (w 0x1d3c01180150eae 0x544a781d980da 0x3d43b380a10eb2 0xc460d8876281eb))) (q (q (w 0x1d6401180f515a9 0x35421940a18142 0x23645a482c70d56 0x1a8c24286410dda) (w 0x13a425e85390d96 0x1d74009859905fa 0x1d5c036874f0002 0x154c050848b002a)) (q (w 0xd5c3ac874d08be 0x4c57987668027 0x764376401388be 0x2a9c1ae84850ece) (w 0x4c28480a10916 0x18cc38b40138e2e 0x1b4387847301ce 0x43ae80a10916))))) (q (q (q (q (w 0x543ab80130eaa 0xef43b3820901eb 0x28424580010eba 0x543ab80130eaa) (w 0x1d642da818883b3 0x7643658ab70c6a 0x543ab80010eba 0x168a0c4c0130eaa)) (q (w 0x1b43a7876703ea 0x4c3aa80a10916 0x43ae80150eae 0x16d431a41d98312) (w 0x18ca0ecc1d903eb 0x3d423f8759033a 0x1d340ec86cb01da 0x154c00987550312))) (q (q (w 0x1b43a780010eba 0x28424580150eae 0x4e00a87570622 0x1b60098023047d) (w 0xce207ac0131565 0x1d8c07a875b0a12 0x1b42de85cd0ece 0x122c00980230eb2)) (q (w 0x1d7400a87570142 0xbf446c40138002 0x1e0038448802b 0xb5a011c2550025) (w 0x54c085406d8806 0x3d628580128143 0x1c420c4c0ed11ed 0x3b427841d9893e)))) (q (q (q (w 0x8fe52c86388413 0x165a12ac9930025 0xc1c18d4311940e 0xa82183c18501ca) (w 0xa82196c1610766 0x7b400943318e6e 0xcd6287801283db 0x4a19cc6c90dc9)) (q (w 0x1ac00943538756 0x1544fd86ee86bb 0x19c409681270a3a 0x121c0bb41278c02) (w 0x81c105815d011a 0x21d41f48a6500d2 0x4a034c5b50002 0x15f4225415d8a26))) (q (q (w 0x16d406984a082ef 0xdd621383c28417 0x2cac3d282bf09c1 0xbcc1ba82070632) (w 0x1e3423d87ef0416 0x5dc2c082230a16 0x1b642da815d0fba 0x4c06987f90106)) (q (w 0x64426a8902840f 0x144c3f786fb0fba 0x20c36c8357090a 0x1fe410387fd0a6e) (w 0x4c00087f301a6 0x2a21bac2f30417 0x58415081e503f2 0x13641b487a48153)))))) (q (q (q (q (q (w 0x2a43c68537057e 0x1bec10387fd06ea 0x1fe400087f3090a 0x20c36c801301a6) (w 0xe06235859c83f3 0x97c15d85850621 0x82c17e87a5069a 0x2a43c681f90a16)) (q (w 0x81c3fe80d306ea 0xa421440a98026 0xc0c3c6871d0682 0x19220fcc2f305fa) (w 0xbbc1a086810212 0x190c4e583848417 0x8bc1ea81e10c2a 0x19c415280df02d6))) (q (q (w 0x76c01c860d0cf2 0x2a4c351869d0d42 0x1c745158a3d0e22 0xb6c02c820b1602) (w 0x1e340b082710052 0x67400087f30ff2 0x1ff40fc80830db2 0x14dc0e482968053)) (q (w 0x7e400087f30ff2 0x1fbc01482ad0ffa 0x34c00982070b8e 0x17243d280830db2) (w 0x2e0c35a40398152 0x190433c821d141e 0x13c1f286808393 0x1ad40ed83770056)))) (q (q (q (w 0x8742768a0f0492 0x1a7432086790ab6 0x1fe40ce85370d46 0x1b640fc85370b3a) (w 0x1fe400087f30106 0x1a740f381c88057 0x6c42881170d46 0xf0c085828902a6)) (q (w 0xe406f81c30056 0x1fcc0fc80290522 0x1fe404186d90002 0x4c10387fd01a6) (w 0x171c3f785c90f4a 0x226c1c540298152 0x1ec04a402b85fa 0x46435a803d013a))) (q (q (w 0xbcc15a8241138a 0xa8451581c1015a 0x79414d84290aee 0x72c28f802b0f1a) (w 0x1ff400087f303a2 0x20c36c87a5033a 0xe637d82bf0fde 0x14dc14083690f19)) (q (w 0x20c36c80010fe6 0xe60a98038809f 0xcc4580803d0c91 0x73c0f2820b0536) (w 0x401587f280f7 0x90c37d80830db2 0x17243d28029057e 0x1fe410387fd0152))))) (q (q (q (q (w 0x7c198402b81a6 0xac3c681e500f6 0x1bec01c804f039e 0x164c12c828b0486) (w 0x171c3d28029057e 0x1fe404180a90b92 0x81c3fe801301a6 0x14dc1b086388053)) (q (w 0xa60bb80288057 0x2ba01cc1e90025 0xd6c158808f02a2 0x113c1368285060a) (w 0x104048404f81aa 0x354082813d0083 0x283401c407b889e 0x105403d804f0ce6))) (q (q (w 0x13e04180d5089e 0xb8a047c1530025 0x16400940ad84ca 0x34e02f8012815f) (w 0x466060801b00c1 0x13ea065c9270195 0x17c340407b80f6 0x546101801280bf)) (q (w 0xd320bbc5710511 0x70e187820d1366 0x231409d82d10511 0xe40de804f085a) (w 0x53a0e4c03908ce 0xd2c34082bb0036 0x16405081a9061a 0x4c0e4810b02ee)))) (q (q (q (w 0x129410982888037 0x6c01c81bd0ba6 0x1194009401b8216 0xf3402f40a1837a) (w 0x174c506845d06e6 0x46a02fc0130142 0xc34027842d06e6 0x50409d820106a2)) (q (w 0x17c0de80db118a 0x117400d80a10026 0xe4400940398072 0x132c1978012809f) (w 0x35401c81610036 0x3ec005401b8af6 0x20ba01cc4590002 0xe8418b405f8d12))) (q (q (w 0x28622c80010202 0x105433985270741 0x15a455d834281b7 0x1e6a08dc415020e) (w 0x1fac1ff811b026a 0x27dc2e7882f0a6e 0x12fc52a881f1066 0x1054050872b02fe)) (q (w 0x36c13581b30e12 0x5740008459062a 0x36e0ae87ea8143 0x173c417811b8d92) (w 0x9ac000881f0106 0x2842318acb1066 0x1b2402f414f87b2 0x2b2c419814f0fd6))))))) (q (q (q (q (q (q (w 0x440f826b08c6 0x6c4c880a10106 0xa2c0f283308037 0x584164833f003e) (w 0x79413f401f82a6 0x25202fc1610542 0x8f438c807500c6 0x1a1c150810301f2)) (q (w 0xf9c13f831f00be 0x1aa40668289050e 0x5841488283076e 0xb5404a405f8b32) (w 0x7cc04381e5046a 0x1a6c045836f00ea 0xa8408781090752 0x2d54193816110f6))) (q (q (w 0x67c02f83550d4a 0xccc0bc81970316 0x2561c3801280bf 0x58419f877904dd) (w 0x17c32c86da8143 0x58402c8370829f 0x1bac0f8871880b3 0x9a44b688d682a7)) (q (w 0x1ac34086d5076a 0x6a606882c880d7 0xa3c15080f900d6 0x17c0b08059063e) (w 0x1660a783e10506 0x17e35881870e31 0x17c07c80c107cd 0xf8414183330352)))) (q (q (q (w 0x166009814f00b2 0x3e4081847d0021 0x22540a0805f8262 0x1bac193834080d7) (w 0x30602c818f0306 0x7ac04580c50e31 0x21ec152828f0766 0x58406080130682)) (q (w 0xcb2060c0590306 0x4c0dc82eb03ca 0x254008413182c2 0x4c4375810f0212) (w 0x1640c1818f0182 0x16419381ec80b3 0x5843ed82ea812b 0x5f436340c180b2))) (q (q (w 0x1d2c3624131831e 0x117403541318262 0x304098817902fa 0x11740b8406b812a) (w 0xedc38c81930d52 0x3e4035813102f2 0xa4406081310ed2 0x25402c859902c2)) (q (w 0x1c7c0c186da80d7 0x62c375409586aa 0x5f437e414f832e 0x474141814f0fce) (w 0x30403585990522 0x2d542b086da82e3 0x1ac06081710353 0x1aa202cc05906a6))))) (q (q (q (q (w 0x1bac38c819300c6 0x4403186a680d7 0x3e4035817d030e 0x5e409d88c50282) (w 0x2c8a008c45d01aa 0x4600880d508ba 0x4ea031cb010681 0x5e400880cd08ba)) (q (w 0x17e008815500be 0x33402f84670281 0x1c62008c1790022 0x1daa02fc6d50316) (w 0xb243ac406b866e 0x3e402f80d10316 0x17e00880ff0206 0x1c7c0cb81530e1d))) (q (q (w 0x40c07c806b00be 0xf9a02fc01101fe 0x95435b40c1819a 0x17c06086fd0326) (w 0x4a060c0110666 0x35406041038e86 0x2252060c0110e3e 0x17c0608389032e)) (q (w 0xd7409b40c180b2 0x62c03586fd019a 0x17c060816502fa 0x40a008c1790022) (w 0xfc04b405f82c2 0x1a940ce86b6807f 0x6640cf86da80d7 0x9c441689da812f)))) (q (q (q (w 0x31413f80770daa 0xa6c580831d01ae 0x5841a08389054a 0x276c16982708183) (w 0x9fc0ea807707ee 0xa6c58080d70752 0x6741a08389054a 0x1640bc81610182)) (q (w 0x25c035809502aa 0x25cc15040c18022 0x1d4580827f0042 0x86143828900c2) (w 0x5540b083a90d36 0x2c7406b8020819b 0x43c08480cd033a 0x25404b806b0182))) (q (q (w 0x86008817902c2 0x7412e840b005d 0x1c200ec08700ea 0x8d400e86810a1a) (w 0x21c084810f03ca 0x760b083230542 0x7600e816105d5 0xbe0b081b90511)) (q (w 0x4c2bc850b0e41 0x60c017824302d2 0x440bc8021003a 0x41cf86de805f) (w 0x1e041d482c880d7 0x1b9403586d9022a 0x1ba400983650a1e 0x5e400e802f0d8e)))))) (q (q (q (q (q (w 0x840aa801100b2 0x1a6c1648012803b 0x1b1c08781090752 0x55400886a5030e) (w 0x108c35c402f803a 0x1ac406b82b704ea 0x6641f1810f0212 0x840b0801d005e)) (q (w 0xbe0f58012803b 0xa9406b80c50d62 0x1640b081990712 0xbc1d4406b803a) (w 0x5840358389054a 0x740aa801100b2 0x35c017868080d7 0x88401f4071818a))) (q (q (w 0x143c28381f705e2 0x9fc13880710822 0x41c482a50536 0x1640bc833302c2) (w 0x76035801d0042 0x43c0b0802f0549 0x86008801d0262 0xe2201fc0af04e1)) (q (w 0x87c050406b87e2 0x40b083f106ae 0x1ac084869b070e 0x6a409880590666) (w 0x86008801d0042 0x4c2bc850b0dfd 0x840c7835702d2 0x46008801d0352)))) (q (q (q (w 0x2a00ec39d1065 0x45c2898781089a 0x40098743003e 0x2e395855302c2) (w 0x1c7c586815d0e35 0x88c1ab87230e5a 0x44005871d0002 0xcd4394400b8e56)) (q (w 0x1fd441b400b8016 0x6c428786808023 0x1a0200fc6670d02 0x7c34686670732) (w 0x8625a838c803f 0x2a0a02cc00115d1 0x58458d406b8002 0x1d60c3841280e3))) (q (q (w 0xb82043c1a302c5 0x97c00940958552 0x2861308012812f 0x4a060c2670025) (w 0x7ec00940c584ae 0x1be0378012819b 0x4a033c0670025 0x174009406580ca)) (q (w 0x40e0fe801280bb 0x4a084c1e50025 0x7fc009411583ce 0x7e45c801e8027) (w 0x7a08bca1d04a5 0x15cc1538951005e 0x10142a581f28263 0x25da045c0d70116))))) (q (q (q (q (w 0x6c3d540d78932 0x7a09bc0010dbe 0x19c069810315de 0xde01b807e8207) (w 0xee04f803b0135 0x1b5a03fc0670281 0x250429f409b9296 0x7a04fc4150122)) (q (w 0x29a07ec0fd01ee 0x2ae400f40d981b2 0x10320a9c5750832 0x15ec06a4155811e) (w 0x101a0b1c103027a 0x3d43ff81658af2 0x60e033879682e3 0x29320c3c43b0e3d))) (q (q (w 0x25f4393848b03b6 0x64e29b867710ba 0x28ec0d38b810281 0x67e1be81d88333) (w 0x346068808f0215 0x35420681530465 0x122c5a38a0e82a7 0x6c6048823906ee)) (q (w 0x1020d9c41510f1 0x3e40814041807a 0x3e606980670daa 0x1ada0b1c163080d) (w 0x1c7c320819912ca 0x58c405819f0f76 0x1bf415382c705e6 0x3540678179005e)))) (q (q (q (w 0x1e9c09e813f1702 0x3e400088010036 0x202a07cc335100e 0x3fc38f819f02e2) (w 0x200419a880701f2 0x3e600d87a70002 0x5944058b2f0ec1 0x3e43c7801b0f4e)) (q (w 0x3e600088010fbe 0x3e440382ff1405 0x3e623180f50ffe 0x3e20b1c1090419) (w 0x46400f40f982ba 0x46606980670026 0x23c0578b1d00c5 0x59607a87fe80c7))) (q (q (w 0xa6c14541718af2 0x6660318b1d04e2 0x18c0cc80dd0501 0x18e1de849f0e3e) (w 0x5743ef8335100e 0x5c440482231016 0xab43c780011002 0x5c607c86db055e)) (q (w 0x200411180631015 0x1f7c19a88070002 0x15f40b2406382ba 0x174548406380c6) (w 0x7a03bc0a100ee 0x26004800d001e 0x3606980670021 0xfa007c103027d)))))))) (q (q (q (q (q (q (w 0x3e43f7401184b2 0x1e4042808c807f 0x54201dc03b013a 0x1b9a03cc29f056a) (w 0x1b6a042c72b030a 0x3dc006403f807e 0x534043408d8282 0x165403d40878962)) (q (w 0x1a0203dc44f01aa 0x2202ec05d00ca 0x1440a8406588ea 0x34e1f7856c8143) (w 0x105422780d51329 0x1bcc0bf871481ef 0x4243474103829e 0x83c13b8162829b))) (q (q (w 0x8420a7c2a3054e 0x2b4a0b1c6410bda 0x59624b83f30a82 0x65c00a81270c7d) (w 0xaa401580148333 0xaa411f80148057 0x169c4fb419f858e 0x53c18041bd8f02)) (q (w 0x2a543ff414f85e6 0x103c00441c98afa 0x31454641cb8816 0x74629b8380839f) (w 0x720eac2450b61 0x4aa0ecc4bf01ea 0x9aa0f0c4d113f6 0x261a0f2c4c3152a)))) (q (q (q (w 0x2cd422341e78932 0x7ae24c8a8a83d3 0x536153814d0699 0x2624184770011) (w 0x1542f18a210581 0x58c096812901c2 0x19041ff819d02de 0x3864e586750c06)) (q (w 0x8a415980a509ed 0x55c19d816f025a 0xb1c05c88d90096 0x147446d4163833a) (w 0x19d402588d90992 0x180430186250c7e 0x7b6163819d0bf6 0x236419d82f7022d))) (q (q (w 0x2174313863b0096 0x55c30286090c0e 0xcc02a8003014a 0x29dc0f68b0f025a) (w 0x2e41d282c7033a 0xce4a081e28007 0xd3a015c2c70055 0x12641e4404b861a)) (q (w 0x2fc00640a58316 0xa9a05fc13f0276 0x25c02540cd819a 0x58a025c825034a) (w 0x1dea08bc5ed0c16 0x25f40ec412d8002 0x37c42e82390916 0x2b3c481816f0cd2))))) (q (q (q (q (w 0x174131415787fe 0x10741ed8047149e 0x421f80d900b2 0x11e060841501ea) (w 0x1c2402384b5042d 0x11e2bd8acf053a 0x644023857b0109 0x44c0c94047959e)) (q (w 0x1762bd88330f36 0x30641981e70e55 0x15e440b81eb0e41 0x19a4155805d0182) (w 0xffc023890302ae 0x2b3c09980f5159e 0x1af450e825080bb 0x176c29b8621154a))) (q (q (w 0x217434289fd003a 0x19a4337805300ae 0xffc02384cf0c52 0x10ac1b180bb016a) (w 0x3d4096805d0162 0x4cc1998acf082a 0x2b3c467844d159e 0x58c4fc401d889a)) (q (w 0xabc30187c70c82 0x19d42f6860b07fe 0x440c881d1396 0x11e00087ab025a) (w 0xffc0b780df0065 0x1143854033882a 0x12140da86f30de2 0x1eb417e81d0808b)))) (q (q (q (w 0x17628b812f1056 0x9cc0c981e70e81 0xcc33482ab055e 0x2d616283ff1206) (w 0x21b4157819d0065 0xce2c689f7016a 0x250405281130dd5 0x12145b586f30e16)) (q (w 0xcc05c8045082a 0x113402383ff00ba 0xa019c42d003a 0x121438382c70332) (w 0xabc41187d1085a 0xcc41887b10aaa 0x130c3664003803a 0x2352001c01d0006))) (q (q (w 0x812001c00301ea 0x113400ec5b5082a 0x38431540338006 0xddc4224045836a) (w 0x12fc00140479226 0x13400281bc80bb 0x1b4c11c81b3008a 0x40b780df0122)) (q (w 0x1160ce82af07fe 0x10ac4df8363008d 0x19342db80450162 0x105441489cb0cda) (w 0x3d402e80010156 0x4cc0198003089a 0xcc46740038066 0xac59f40038006)))))) (q (q (q (q (q (w 0x1e8c3f480010fc6 0xbcc04f402b8242 0x1c6a019c0010362 0x1f8c019811314ee) (w 0xce09087a30002 0x1fa4019802b0f15 0x1f82015c003089a 0xce3f5857901ea)) (q (w 0xae00187ed0056 0x1134015801d0ee1 0xd1c50740038006 0x14dc20a837f06ee) (w 0xae07a81c8803b 0x116000857d1019 0xc3c380030055 0xae07a80448007))) (q (q (w 0x11609f8179130d 0x1c5433d869f1411 0x8e41bb8101141e 0x11e29b801b09ca) (w 0x40438a81030269 0x1e14023848b008a 0x11e29b801b08b2 0x116411c848b0089)) (q (w 0x29400e8712808b 0x1140808107008e 0xb7405183ff08b2 0x3407a84850056) (w 0x1602006c0030072 0x6c22c800d0baa 0x3607a8b850006 0x7607a857d0775)))) (q (q (q (w 0xc006845915e6 0x116455485c0801b 0x3d44648003001a 0x3616380148007) (w 0xe19a815d0005 0x293c4df80070da5 0x422680ab082a 0x5653b8722800f)) (q (w 0x194434183c515f5 0xae1fd867d0cee 0xe60ce82af038d 0x1160ce849315b5) (w 0x2094025802305c9 0x12e04b820c808f 0xd3c1a880230d1d 0x65c2f5800c809b))) (q (q (w 0x124c0cf400d8552 0x9f400c815880bb 0x186405e857d0c1e 0xbe417a824d0bc6) (w 0x236419d8afd01e6 0x17b430588471342 0x133433a86690c82 0xaa4163819707fe)) (q (w 0xdf40cb88808033 0x207c36488328123 0x43fd882f0186 0x28e001857b013f) (w 0x1b6116805700d9 0x201c3ef88010fde 0x400180a3007e 0x3b43c940b5838a))))) (q (q (q (w 0x1e4a05dc001026e 0x2f60008137028e 0x1c0438586c90df1 0x1b440040c18e0e) (w 0x1b601f88070fbe 0x30e37281470f31 0x1b242cd896f0dad 0x15c05c892c81b3)) (q (w 0x36437487ed15d6 0x19a430180bd0186 0x32c06084cf0cea 0x2d4014800100da) (w 0x5e40e283330006 0x1adc36486b280db 0x1ad435f86bb0d86 0x30e066814c816b))) (q (q (w 0x1ba43f680570611 0x180c06180df0b36 0x5e426786750cd2 0xa406085c90626) (w 0x28c06580010006 0xa9c33b877c8187 0xb5c1cd80df0c96 0x15c201853706fa)) (w 0x1f7c40588010fde 0xc4c061803f100e 0x2d40e281bf00da 0x36c0030002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1761333),(3,631418336740262745748255473812),(4,1687709),(5,6752219967892903854110),(6,314466089897960454147268845597),(7,972878135564640406),(8,139100503253044),(9,1351817),(10,8486213912473352544321),(11,6937396204247692443323926531211280),(12,153825244086834826199189079143531726413853),(13,1581209),(14,2064437),(15,9798992004),(16,972895730904850567),(17,12953460911),(18,14563328072),(19,436899197472735254),(20,16980295766),(21,108505261770026216487231561),(22,138546787024920),(23,12282290311),(25,16913072200),(26,1961826287425753689298559800113078265787056847611368775702),(27,9961593105865477586959),(28,240188780588150949056281255958),(29,4868318109604165922084120947654791),(31,123159664394264),(32,118761685328007),(33,17047003262),(34,38387195238940657974779929),(35,140750441668765),(36,1148524020133584948),(37,106115355779246),(38,1153060605781328032),(39,106115557154868),(44,122060220776648),(45,103366039732276),(46,38386973832963681350492189),(47,118209782014004),(48,97867541938228),(49,1139533863308755031),(50,16980230348),(51,10268778629),(52,77078356133903383357808693),(53,9445881521099331322062),(54,42207857199138684570584873087681036341),(55,13490135177),(56,869295344940531764),(57,3800421130838347137049),(58,96718751551107552250159121),(59,6383294112865595826311),(60,7047507517102942773384),(61,1157564206884790324),(63,972865490711117957),(65,14362550358),(66,9297870665461944557601),(67,77077101390495557019115572),(69,77076658691156886242238516),(70,65287897933450026016735285),(71,11074052148),(72,31133418946813199529811997),(73,16980304061),(74,26296534901074885502820381),(75,12953460909),(77,7379409281793667956759),(79,76776087785525324150702177),(80,96768164659209),(81,9372081028506508337205),(82,38387564200849227957936159),(83,122060220309636),(84,1153060607189762100),(85,9408875425917187055816),(86,9408979013654874849332),(87,11611185204),(90,628946083992661255283329335312),(93,819711213113442327),(94,693301431888133058963217580061),(95,7969714102104837242933),(96,628946083992553136999522557980),(98,11879702673),(99,131951932645510),(100,10000425012),(101,1080973871396167761),(104,103364361756724),(105,239478005799084820490659234402415346549747235487424518),(106,10268876852),(107,4685909879623900192793),(108,8377130397335587211883491579666519),(109,16912449608),(110,10000310324),(119,1010270297401675909507230244912),(122,229),(123,118211258556468),(124,123155570753623),(126,87421443301508),(132,12282355879),(133,103365100077108),(138,11745419399),(139,39555456560633190313576919740432731640753738194969),(140,10268778548),(141,76167012667224843346518103),(143,38387453493340096380002329),(144,16980304065),(145,138553767755872),(146,9482770500148490928317),(147,583945645280939089262663033418265217146900),(148,84627500849890621204365319),(152,1126004372729413764),(155,6845628440),(156,106113879220276),(161,7637744768020833730696),(162,227054990180374),(163,84628017354219986402648089),(164,631416521322206814367086944308),(165,67102393593621030745907342),(167,122108259965018294549225535),(168,96768164659336),(169,7969894260383583076404),(170,100615582687284),(174,201),(176,12282388532),(178,38387195238936259928244256),(179,5608377720134768689176),(180,16913277052),(183,29319402856925724011577364),(184,1008859098928128057),(186,1974497),(187,138001326964788),(189,84626873647068122326442006),(192,125359358976096),(193,118757524684933),(195,4543650978657952555979728935624729),(196,232759024105024512002772639764),(202,67401193503709283850887193),(207,38386973864488878742085661),(212,1008892088639037473),(215,9445746381768991645748),(216,65289927034751441219412030),(218,1491011),(219,1135030266031120540),(220,10537312308),(225,77380661420819881385214124),(229,123709689569425),(230,98417364869172),(231,6457081089159628685448),(233,1148542163887808564),(234,77380661375804228358357135),(235,4685968444013389520921),(240,65968618546274667738542343942266044420),(241,16980508878),(242,15101255804),(244,487303127007551872439282497747231332294700),(246,382498484063743518892345306351606247432217),(247,1148555358832697534),(250,17114833049),(260,38387195193896964582727705),(262,12483674284),(265,12550823988),(266,1860043277261791305),(267,16107815069),(269,1860056472676524094),(273,140204712583220),(275,314470926228504788307146055712),(277,103914923008052),(281,972892981656068244),(283,1843324),(285,1585336894332592157),(301,31133418946813199999639584),(309,16912449632),(312,103366375276596),(313,864791187838902297),(316,436899197473046560),(317,83569729249304),(320,100616321007668),(322,118210654576692),(324,103366039601204),(325,139100905914420),(326,125358687887446),(329,124825649622825273462874167),(330,11437445232199427612719),(332,1148557009308098743),(344,106115556941876),(348,4169401049959085899784),(350,140212453967637467543171905156974983249945),(352,8194885795656482901275589967519776),(358,279803768539683864220835176479),(364,9445872482560169468049),(366,17046683701),(367,1026939475719249972),(371,9445872482560706338961),(372,12986944728737325260817),(373,97868213100596),(374,1153027618150424628),(375,104465886666804),(386,887312490618208308),(387,38386973688841894594027540),(389,106115691372716),(391,140200686117036),(397,18740379584583234373206036),(399,140200551833772),(400,140200551743647),(405,38386604753960420403027993),(410,241),(412,594257162724064806676216750104),(414,11007057972),(418,126459139039334),(419,1616862092596879415),(420,125356540403766),(427,2072801),(428,77379665039916024704958480),(430,10268844169),(431,84628017399257081986621460),(435,15237582624166085664855),(437,77378632022200064992854032),(438,7932780077155946315804),(444,3579060206902842753046),(445,279805582297411222430007156761),(452,1144014920733589556),(455,31133418915280304348643359),(458,4058747618660606066710),(459,1589840495034294366),(460,16980517079),(463,4685981958110806876191),(465,29319661219442341544402964),(470,15053020595190753755202),(472,103364630306868),(476,103366039642164),(478,4685981958111276752969),(479,572010484359241759),(483,12101573059248230965265),(485,8855513638850856026253),(487,7969939305728054558772),(491,31132533331943280693420039),(494,8412728730129971986462),(498,12617670708),(499,864791743836618804),(514,137999716352052),(515,140202229071968),(516,12986944728737727979552),(525,75564984988835240177492022),(527,29319661138377549862395929),(529,16913277029),(536,314470925933212749247616901145),(545,138553767165976),(546,38385793119740274898313238),(552,463918594066161671),(592,1153061709319897278),(605,1008928926440464542),(607,17114521793),(613,106115557081140),(617,623991300413729154540505931863),(620,139101174472756),(628,38387195238940657437827097),(629,9408969986661927780404),(638,1080973868241920017),(652,1896049531741986838),(653,103367843486942513972305945),(654,1585320400316342304),(655,15436906723),(657,84628386334138555909193748),(662,8855410020321540055152),(665,131956697178224),(670,15237402452140289875993),(674,279805582297411222430007156758),(677,1148555357825917087),(680,1080995317645164718),(685,96718751334929271772938265),(686,4169459609949992132625),(690,38386973832963681350451225),(691,8818548026580757168150),(693,917576),(712,1585389670891126816),(717,1860056471602651158),(737,14942159953224739758086),(753,1823994134176776196),(754,1842008532686258180),(762,3350799),(763,11437260579666835742739),(766,3449113),(769,3547417),(774,3547423),(776,67297846542059583611342566561849425926),(779,14942340130748496445506),(783,1589827299619561545),(790,12987079838375883300889),(792,3547447),(793,279805582297442755326731616278),(794,2097305),(800,3547457),(806,3449161),(808,3514697),(812,2089185),(813,227059285344343),(816,3514711),(824,3514721),(834,3481969),(844,138551887700040),(854,255041944922882352690147565590),(868,4685981958111478079561),(881,1860056472676524126),(887,980554901272097694701622673440),(897,17614096554156082378927487921510588425),(898,12101519029247312207942),(920,1396151622303997977),(924,4685909891719199383577),(925,86441664383096057816621070),(930,16174809152),(932,1265559328744988697),(944,13208440776058034905161),(950,138552827101237),(951,12618036865012607426579),(956,1135012671898640540),(963,16912220213),(990,140204713033950),(997,3800452665382795526166),(1019,14094442976435948740702),(1031,16912261216),(1032,77078356052819889910890526),(1034,138551350829120),(1037,2150098845719558013830939430526982),(1052,2892057),(1056,10367579129513874300953),(1057,12618009843414641926169),(1059,3383639),(1060,16980123797),(1061,3383607),(1064,1720444884228038718),(1070,3383679),(1072,138553902006374),(1073,141304223498304),(1074,141295566454848),(1076,14563213336),(1077,141304357945408),(1078,141295700901952),(1079,11474383773936447397913),(1087,227055460081734),(1090,572010484828733462),(1103,564548415169990141318080946249),(1106,1080948033208582196),(1111,8486204919017993150497),(1119,1932166842198655008),(1120,194070111248406),(1121,34155733495849772466307094),(1123,125357748363336),(1124,125357747929141),(1126,198092471764557110219083251720),(1129,633901772863275852881807720476),(1137,29319919473868721944264712),(1140,15200626076827186176032),(1148,84627500849876327553220625),(1152,29319919406308679548862496),(1153,1585329197751541792),(1154,188572754493472),(1161,12101573072442572193860),(1165,141304357945456),(1175,864776896871931929),(1179,819741999438700567),(1180,594280739471172763566899650624),(1184,972895731106570390),(1188,198092471764665200458632183816),(1192,137454121574547),(1194,1585329197751713865),(1195,176478126473248),(1202,96718234826099057001496593),(1203,139654889193525),(1218,5756068777312087449624),(1220,15101255873),(1235,123709958054038),(1237,8855401035659521876039),(1247,68916815471342982381764756),(1253,12987016787980630630425),(1254,9482639882560392560776),(1255,38386604799000266108305439),(1260,57430728741723228324159561),(1265,12987016787982039588881),(1266,19647332235249631732432918),(1268,8194885795656482901272291365355549),(1273,3568273057008844520987282489614879135558271005),(1275,2097367),(1280,1143996227424518168),(1282,1585336894333083680),(1287,1612358493171146822),(1298,9445881522747390484639),(1299,9298163434072474353694),(1301,1144031963700273247),(1302,138553499181212),(1303,76170591758970140002320532),(1313,1860020734723022870),(1316,12101519016052702519301),(1319,8412688190593211465860),(1320,14563328024),(1326,122408425186410819356295234),(1330,140204712902846),(1331,13577366650332836921392),(1334,131955958874136),(1339,69825498456095),(1342,38387453493357689371549721),(1347,314470925933212750347128668192),(1349,4685981958111478136864),(1354,16980386007),(1356,1720444884026400823),(1359,17181630617),(1362,4169459609949052469280),(1366,17114603673),(1370,14899929223),(1373,972895731106242695),(1381,17114529985),(1383,16980312257),(1394,2150175607069896720337864199553028),(1401,17114833112),(1402,1148555359906439358),(1408,105015642783903),(1409,1540287703248461831),(1413,38387564200849228897525792),(1415,84627205701971148200394772),(1426,188579062997086),(1429,9408979020254293754028),(1430,11437553330685716389913),(1433,125357211492416),(1434,1612350795918270511),(1436,1148555358832697503),(1441,572017632728301606),(1448,7969817686545936883848),(1450,702645111263600673),(1460,15237582615368918556697),(1462,3579060207452061687830),(1469,1585320401457127453),(1475,17115778072221370549703599503903555609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722802 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4c39180b9060d 0x1ca2061c001026e 0x1c6a066c7990656 0x1b2429b878b023e) (w 0x1b2436b40cd819a 0x30c06680e18dca 0x1cb449b85448187 0x1ba441088310fda)) (q (w 0x30e00080c10186 0x1bf43c7832b0e3d 0xa4061803f1016 0x61c3c740c38006) (w 0xfc403880b1002 0xccc0d680c30146 0x1b40bc80010006 0x1e2c02287928187))) (q (q (w 0x1b3a066c493033e 0x33649c80cd00ba 0x1ed43ce80ed0d59 0x33437488210fda) (w 0x8243c740cd8182 0x1f7c40587a71002 0xc01480cd007e 0x28c3c340cd8002)) (q (w 0x18b2061c0c3019a 0x1c8c1ff80e71182 0x210a079c001103a 0x1b241be8729120a) (w 0x3d4464410181e6 0x38436f41038202 0x40e000810301c3 0x41e39680e70c65)))) (q (q (q (w 0x1ba441088310fda 0x40d68a2b0206 0x44e001802902f2 0x7b44808611029d) (w 0xb1c00087c71032 0x38c06f8045055e 0x38e249803901d6 0x1fa4075c4931515)) (q (w 0x38400080e30fc6 0x45a070c0011272 0x45e33a86410c06 0x1ed415783ff099e) (w 0x1f6441588310fda 0x44c08fc0e10dd2 0x1b40bc80010182 0x18c00180290186))) (q (q (w 0x1b606180030052 0x1b603687870146 0xce436f40a3959e 0x332061c00101c6) (w 0x406080a3023e 0x28e001802902f2 0x28c56780630199 0x1b603680030052)) (q (w 0x42bd84d3105d 0x28e4b380030eda 0x4c2036c06d0f0e 0x25943fb82f30306) (w 0x2d407f864110ba 0x69c3c986750cd2 0xffc00a800d099a 0xb1c24981790d92))))) (q (q (q (q (w 0x4060801b1272 0xc04180f908c6 0x187c17440e380da 0x207439481a7016a) (w 0x24e453b849301c6 0x1b404180f90036 0x2d2071c0010006 0x1c6c29b81a70aba)) (q (w 0x29dc07187e30fd2 0x3e400d84931272 0xc03680830002 0xc4c026406d85ba) (w 0x1eac2e480f3016b 0x180c0a387930186 0xffc13d84cd0cea 0xa424980010d92))) (q (q (w 0xaac0c440c38006 0x1e6405a810081c7 0x1143d885c901c6 0x207437289ab0172) (w 0xa424980010186 0xce445740458006 0x30403680450322 0x11600080030052)) (q (w 0x3643c585f9028d 0x40a061c6d70322 0x19a44f186b305b2 0x64424985c90dc6) (w 0x1f8c3f480c30dae 0x64406180e10002 0x1143f187e90dae 0x400180290182)))) (q (q (q (w 0xc6c179804c808b 0x3343ce85c901da 0x1ba40c880b900da 0xa400080450182) (w 0x28ac08340c38006 0x2d62e480b4819b 0xabc06cc1171395 0x30c06680b50f6a)) (q (w 0x20c43f6819107fe 0x1ba441087d91056 0x1b400080c1008a 0x51a022c0030052) (w 0x18c3c740b58e92 0xfc1be80b500c7 0xa400088010fbe 0xb9c02640c38006))) (q (q (w 0x1e9c43186b7009b 0x1c7c061818f031a 0x200437e83bd093e 0xfc40387df1016) (w 0x40018029008a 0x1e1c051804580da 0x3fc0074045808a 0x540068793001f)) (q (w 0x124c00086c907fe 0x238a006c0030106 0x2d4429680510196 0x26ac394805d0f32) (w 0x24e453b800d103a 0x6c000849308c6 0x30416e80030106 0x3600180830002)))))) (q (q (q (q (q (w 0x20a00ac9390f69 0x1e2a02ec00300ba 0x29dc38d805d001e 0x65c00687ed08c6) (w 0x20c060801b002a 0x20c07c80010006 0x36001806d008a 0xbcc33a859103dd)) (q (w 0x2f405c831b0c06 0xccc2c1827b0176 0x2ce405a86c6801f 0x96c2c1848b092a) (w 0x3e1ff800f06fa 0x3c3c9841b04b5 0x3e1ff85830002 0x25417980690e45))) (q (q (w 0x1eac05c80ed0636 0x56007800104f6 0x93c423864d002d 0x2a9436886690cda) (w 0x1ef429a80b5099e 0x1b4200bc37d07fe 0x18cc07686e10032 0x6d400a80170916)) (q (w 0x9cc06c4015801e 0x543ca86cf0f0a 0x3e0da83ff001e 0xbcc24581ef0f61) (w 0x3b418d80e30d5a 0x1b944d587990172 0xa4000800f103a 0x1282007c0030b06)))) (q (q (q (w 0xe8c3918015864e 0x9ec3d580b9055e 0x16d400180290002 0x12545128810802f) (w 0x1e7c15e82910916 0xdf414885b50da2 0x14404e86a88033 0x2a9415c8249049e)) (q (w 0x14d41f681c107be 0x12543de8a2500d6 0xffc2c185b50916 0x5c1be801904b6) (w 0xc01483ff0532 0x78a00bc00d001e 0x5439440198972 0xa643d886ad01ce))) (q (q (w 0x3c00b881d0dca 0xa400685b50002 0x134363400f8006 0x65c0bf89850da2) (w 0x16d400781790322 0x19a4481400f801a 0x234a00bc37d028a 0x3b407386eb0032)) (q (w 0x1c1c2da8599002e 0xa400087010d8a 0x13435340198006 0x24bc0c2819b0dd6) (w 0x3c362801902f2 0x2992007c00d0b6a 0x3b418d82f3032a 0x1c6a00cc1910172))))) (q (q (q (q (w 0x1162458495144a 0x11401c80150135 0x643c582990f46 0x16d400786d70df2) (w 0x3e0018029001a 0x3e00781f50019 0x5e435b804d0e3d 0x17e40a388f902f6)) (q (w 0x3b435681450f4e 0x20041be85b50556 0x1f7c37e80630002 0xc014800f007e) (w 0x1eca006c01d001a 0x1ea2007c6e70036 0x3200ac6dd0036 0xd22006c23702ba))) (q (q (w 0x15ec006401981ea 0x7604186d8801b 0x14dc42e829310a1 0x1ec400d86e48073) (w 0x13601487fa808b 0x1760008485103d 0x134364848504d5 0x1a424287ea80d3)) (q (w 0x1a4242883280d3 0x2141bd406980ba 0x9ac00787eb0e56 0x21ac00d8485008e) (w 0x3c24287b2801f 0x134006805d00d2 0x20ba007c15d0006 0x340078047890a)))) (q (q (q (w 0x1a60ae87e2801f 0x91a035c4850019 0x3140e7803b0796 0x68c190814b041a) (w 0xee0d180770102 0x9240b9815b0285 0x12e404481a305e6 0x179439582c101de)) (q (w 0x1dbc42189130bc6 0x211c32686850d82 0x14c02a80570c82 0x19a4336866f00a2) (w 0xae413c83d30cea 0x1b2441982171396 0x9ac3f5819d06fa 0x17403587d5104e))) (q (q (w 0xabc001804d001a 0x96a029c15d001e 0x23405f405587fe 0x1543f5406d8342) (w 0x1cac0c5849502ba 0x1b9c067846300da 0x174029803f00d6 0x3c001804d001a)) (q (w 0xe11b800d008e 0x360cd80571291 0xa007c10f003d 0x1b5a001c3350af6) (w 0x644093404782ba 0xa82029c291036a 0x8c025405d8212 0x297420486168097))))))) (q (q (q (q (q (q (w 0x1ae0cb851d140a 0x2a7a032c48100c9 0x282036c00300f6 0xe643f44077822a) (w 0x206437873080f7 0x5ba041cb6911d1 0x2260ce808581da 0xdf43cc89050a35)) (q (w 0x2362498191077a 0x2343c980831039 0x166424980c10322 0x23649c87a68107) (w 0x256078818b0a89 0xcf204dc0030271 0x3b400b40a18006 0xbb439540a3925e))) (q (q (w 0x16a05ac0030d82 0xc030405b8006 0x2e6001828880c3 0x6e205dc0030215) (w 0xc06440bd8006 0x30e00180dc817f 0x732064c00302c1 0xc10940cb8006)) (q (w 0x33e001822a819b 0x229206cc00309b1 0xc13840dd8006 0x38e001828081c3) (w 0xa12073c0030995 0xc14540ef8006 0x3fe00184ea81e7 0xbaa080c00305bd)))) (q (q (q (w 0xc17741038006 0x42e0018358820f 0xdb2087c00306d5 0xc18241138006) (w 0x45e0018388822b 0xec208fc00302cd 0xc50041278006 0x4be00181ae825b)) (q (w 0xee2098c0030445 0xc1e741338006 0x4e600183e4826b 0xf9a024c0030091) (w 0xc038413f8006 0x50e001840480e3 0xbb2016c0030059 0xc06a41478006))) (q (q (w 0x52e00182b081ab 0x74a0a4c0030291 0xc056414d8006 0x2e001800a815b) (w 0x5da054c0030151 0xc047414f8006 0x2be00180ae811f 0x4620a9c00302a5)) (q (w 0xc06841198006 0x46001801081a3 0x17a045c0030115 0xc027405f8006) (w 0x5560018154809f 0x3da043c003010d 0x52c05c40038006 0x18e42fc80d281ef))))) (q (q (q (q (w 0x2dc0f086ee82af 0x14e33880530a3a 0x56605f80c3003d 0x56e061808f00c1) (w 0x7c05f810d027d 0x17e064805f02b6 0x45400f815f00fd 0x244a0810501f6)) (q (w 0x113c07780d5082a 0x92c0ef80d28013 0x2a1c5a186390bf2 0xab417e85370436) (w 0x34c41c806a80ff 0x2fe156819d13d2 0x212c2fe85f700a5 0x14e31c863d0c7e))) (q (q (w 0x2fc33680e90a31 0x156c4f4824b00d6 0xab40ce82fd00a6 0x25c057815080a7) (w 0x25e04780ba80d7 0x30c04b40bf803e 0x31c05f4097803e 0x31e05e80f6817f)) (q (w 0x13204bc139012d 0x562074c7f10af2 0x3a2077c2a5005e 0x166419a85d513ee) (w 0x1cec38d40f781ea 0x44424b83d50c1a 0x2a6404b81e90d46 0xafc16582c3141e)))) (q (q (q (w 0x6c406f8445068e 0x1f8c37c82fd0a6e 0x1b5c3c587e500f6 0x5745aa844d0002) (w 0x1ee014848500da 0x29404b80210d8d 0x1b941ff859500ca 0x27dc19a80010dbe)) (q (w 0x1ca2052c06d089a 0x2504089872500a6 0x35c04b81350042 0x105419a859500ca) (w 0x2940ae844d13ee 0x2ad42ca80968043 0x2c2c3c9405393ee 0x2d5403d80210f32))) (q (q (w 0x1b424283350002 0xa4029848b036a 0x1ec44978b0a8043 0x843d586d10f46) (w 0x1b40ae80530916 0xcd4000805f090a 0x1e3a010c0f70052 0x200c3df805f00fe)) (q (w 0x5743ef80011002 0x1bf436d8335100e 0x1e9c03684850352 0x8607b80290042) (w 0x20ba014ca2d00b1 0x16607a83350a66 0x105422680bd149d 0x49c05f800501ea)))))) (q (q (q (q (q (w 0x8419a815d0296 0x122c1cb8954800b 0x401988610052 0x3d4002805902ba) (w 0x8409080f50246 0x25a002c0f501d2 0x86084802f01e6 0x85409e806f0fd1)) (q (w 0x1324442866901be 0x3743838a6d032e 0xcd440e87b10dca 0x4249802d090a) (w 0x13a440f4029800a 0x1ce43a240338f66 0x13a43d84059800a 0x140148059103a))) (q (q (w 0x5740a940298002 0x1b943cc8a6d02aa 0xdc0b54059866a 0x198c1d6860d0bea) (w 0x9c27e83f90462 0x1ca43e58395086a 0x2c0406f8b8702ca 0x26ac15082a505e6)) (q (w 0x57401080110fd2 0x20bc3cc819d0192 0x1f44411881d0f62 0x1640008493066a) (w 0xa6002842d0052 0xcd437285d50c69 0xde014858d0b32 0x1401b87391665)))) (q (q (q (w 0xa8201bc0f50052 0x37c0848435164a 0x32408b837d0206 0x166440687910fc2) (w 0x124c2bc80f5017a 0x1f8202cc15d0002 0x3d440686ff0122 0x124c0ae80590af2)) (q (w 0x3d40028b330002 0x293a014c0370052 0x2bc05d40378aea 0xccc19a804480b3) (w 0x20bc2428082808b 0x15ac1c98001066a 0xa400280450522 0x1b607a8532808b))) (q (q (w 0x1c2022c045066a 0xc2a037c0210022 0x13c4ec80e1015e 0xcd43cc881d0192) (w 0x1142b580010926 0x29f2014c0050052 0x124c0ce8565044e 0x11617e8029000a)) (q (w 0x1c607a815d0fc1 0x1c2034c00100d1 0x3d4000880d0d92 0x5745bd86f880e3) (w 0x1b241b38669090a 0x1ee01480050926 0x133409e865b0cd1 0x65c03483ff0232))))) (q (q (q (q (w 0x1b7c380846301aa 0x4002849300f6 0x232034c029090a 0xb4034807b82ba) (w 0x40148553000a 0x14dc0eb86f280d3 0x11401987ab090a 0x4014800500d2)) (q (w 0x1160aa81528067 0x11c434815d0f16 0x1e4c2318044808f 0x11c1c986c90dbe) (w 0x27c2c040458002 0x1ec00240478baa 0xefc00540698002 0x1f8c15083ff1602))) (q (q (w 0x57406480210022 0x1a407580010f26 0x10b40238485125e 0xcc02285530b32) (w 0x562005c0050052 0x18d436b4011820e 0x15e4038402182ba 0xa4002800b0067)) (q (w 0x172436480208017 0x86199802d026e 0x574087823b0181 0x278c08d85c9090a) (w 0x1664364859b0cd2 0x3b400085530926 0x230c3f140458042 0x207c24288af02ba)))) (q (q (q (w 0x6c24980ed008a 0x1e2a010c0210002 0x11606d815d00de 0x1b2440f806f0f25) (w 0x140008021008a 0x52005c00b0052 0xcc00540218af2 0xd7a005c029000a)) (q (w 0x11442fc81dd1036 0xdf4521807313ca 0xcd4403402981da 0x5743ef40338016) (w 0x1efc01f82fd0052 0x4400842d1006 0x3e40d481710dfa 0x2c0028809090a))) (q (q (w 0x2c002880900c6 0x29243b785e4808b 0xc43288661075a 0x127424d867d0056) (w 0xef43b0837d012e 0x3642c0845f0fbe 0x14dc02287a710ca 0x202400088010066)) (q (w 0x14216803f0ffe 0x3d400588030f7e 0x3240778116800b 0x1ffc2bc80048057) (w 0x11ec002c0f50016 0x50403380fc8017 0x5d400240318276 0x12019c0f51026)))))))) (q (q (q (q (q (q (w 0x15e4019403f846e 0x2a542114033807e 0x11e06a89cc808b 0x6ac22e80d50061) (w 0x2a7c08c80468063 0x11e002801d08a6 0x7402380450db9 0x34a022c0f5000a)) (q (w 0xccc02f40478252 0x19e0f2800480c7 0x1bfc40682cf0861 0x11f42bc80f50066) (w 0x1140338001000a 0xb3c06f844480d3 0xf7437f89a7031e 0x1423e80450f22))) (q (q (w 0x1a4033857901ea 0x15e4026806380c6 0x18e07a80630fe2 0x62033c0670099) (w 0xa34156833300be 0x3d4022806300ce 0x3d44c487a8808b 0x19c00280450af2)) (q (w 0x11607a8067051a 0x6ec0e5835d0139 0x5ac12486b900fa 0x5f407889cf00ea) (w 0x1bfc39082cf093e 0x11423e84710062 0x2144351860d0c82 0x2034002835702d2)))) (q (q (q (w 0x3d401982fd0002 0xc459686dc8063 0x203442886a30c62 0xcc3c8800105fa) (w 0x9ac2bc80f5008a 0x2e00284c30016 0x8607a8021007d 0x3d40058b33007d)) (q (w 0x42c2fc88f88063 0xdf43908039025e 0x143f086ff073e 0x3d402280ed0066) (w 0x5742e8847d0af2 0x84002803f0062 0x401f83450016 0x2e01f801901ea))) (q (q (w 0x1f8200cc04f012d 0x114019880d113e 0x5742bc80f50002 0x4040074021807e) (w 0x116c0ad815d0056 0x2c06480050b32 0xda002c0f50042 0x2e07a813301a2)) (q (w 0x34a007c3ff12ad 0x860ce8b351082 0x18c43018295008d 0x27a42e180210cfe) (w 0x107a010c19d07ae 0xff4044403185f6 0x6744f489f30b86 0x2405584888067))))) (q (q (q (q (w 0x2542001ca510006 0x172004c01f01fe 0x2201bc0c9064a 0x1e4070400982b2) (w 0xa8401e831f015e 0x40c004802f054a 0x2601b80c902b6 0xbe1ff80f116d9)) (q (w 0x190431886030069 0x14f201ac0ed0cea 0x1324334803505f2 0xf403c4037833a) (w 0x324050805b003e 0xf6231813c8073 0x2ec2c084d70249 0x10c09684630282))) (q (q (w 0xcd400286e90666 0xfe00286e90232 0x7201ec0d50079 0x57455680010006) (w 0x1542001c46315e6 0x3fc3bc85b3145a 0x1c8424581a102da 0x1f8440980950c66)) (q (w 0x35406f83330f22 0x3e42bc80f502f2 0x4556846315e6 0x5040168003068a) (w 0x118c0ae800b15e6 0xfc19a800101aa 0xe08c803d01ea 0x3d419a80591655)))) (q (q (q (w 0x160c2a580648017 0x3cc213800a803b 0x1b1c00ec01d0017 0x2bcc36d8a51005e) (w 0x1b5c19a86e506ae 0x22c4df402d82ba 0x1c1198a4f145e 0x1b3c0168442800f)) (q (w 0xe07a803f0006 0x1ff411280351395 0x20ac05d809301e6 0x12140d4870b055a) (w 0x20cc1ab880b023a 0x22fc31f402d800a 0x6d43fe802100a6 0xffc08e81a91056))) (q (q (w 0x441084850e16 0x1e7415683571016 0x212010c0050006 0x2c4010802f855a) (w 0xcd441883ff005a 0x202c0d4815d0fda 0x6d44198357090a 0x143ce8003023a)) (q (w 0x1440b80430af2 0xca4005402181ea 0xdc38d848b14ca 0x1f7c37c80250062) (w 0xab41ab848515e6 0x1e2c3f287e90fd6 0x57419a8003036a 0x1c14381400b8042)))))) (q (q (q (q (q (w 0x17e43258b0f0256 0x3b40a28379004e 0x6a438380a91356 0xd5c24289f7100e) (w 0x208c417891b055a 0x44098799103a 0x9607a811d036a 0x11340558415000d)) (q (w 0x289a003c0f50002 0x1c06180a70102 0x143cd84c3023a 0x864062820c804f) (w 0x18405d8151019a 0xec0a4801e805b 0xcc38480870346 0x130c016808f001e))) (q (q (w 0x1cac1bc8451104e 0x154246848b059a 0x6744a48051036a 0x34360807303b6) (w 0x4156881f06fa 0x1e6c013804d01da 0xcd40ae802507fe 0x2c4017400d8006)) (q (w 0x1e6c013804d001a 0x57401283ff033a 0xc2006c003066a 0x5c3c98723055a) (w 0x740ce8001126e 0x2bcc2da844d0152 0xcd40ae8025001a 0x3600580030042)))) (q (q (q (w 0xa40a282f902ad 0x5c4076837d08a2 0x200440181a90dfa 0x116c24287ef0f1e) (w 0x34203826b089a 0x40ae800b004a 0xcd4001811d036a 0x574463400b8042)) (q (w 0x1c82006c0f50016 0x148c12480e514ce 0x32c301868502a2 0x13342bb86750cde) (w 0x10424584b70b4a 0x56406180a71576 0x27dc22680070162 0x163408e851f082a))) (q (q (w 0x40ce84c30726 0xcd4005806d07fe 0x3d400680030042 0x1c146800a800f) (w 0x15e4005400781ea 0x3d400b880c801f 0x340ce8001001e 0x1b4003800301da)) (q (w 0x2c1a4800b066a 0x19640c0400381ea 0x3d400580210006 0x3d419a88128007) (w 0x38c01c8010800f 0x324021802b02b6 0xccc00480050006 0x3d400180010a3e))))) (q (q (q (q (w 0x2605781c28007 0x31c0a5809b0ae2 0x3602480188017 0x121405480a30da1) (w 0x21b43d989f70c6a 0xcd43d880010f56 0x15e400280030f46 0x1e9c0ae87850f52)) (q (w 0x2052007c0f50006 0x1ed43d4800f0262 0x196407a80050006 0x3e00280030f6a) (w 0x20cc06c88490175 0x15e40028043001e 0x4607a8005102e 0x3c56584270159))) (q (q (w 0x334005401981ea 0x2e00785bf018e 0x2ec0a780cd0011 0x2600785bf0172) (w 0x3c0f7856715e9 0x642bc882e803b 0x1e0088335000e 0x20340768191002d)) (q (w 0x1f843ff87f10dfe 0x400180150f22 0x2c00784bf02ba 0x1a6200ac0f50022) (w 0x54008801902ba 0xc2bc811e802f 0xe002800f0036 0xe3c18781db00d5)))) (q (q (q (w 0x15c02580b5069a 0x1084466814d00a2 0x16fc28f80090162 0x440f837d1596) (w 0x3c25f87fb01da 0x2c00c87090322 0x1dc466400581ea 0x8c0588159019e)) (q (w 0x2b92004c00f01ce 0x2dc423887f1606 0xf1c466864b0166 0x3b41be83ff00ae) (w 0x12ec0ea401b8322 0x6c36081470132 0x12240db83c107a2 0x161c00481430026))) (q (q (w 0x39c18c8023003a 0xdf40768191000a 0x1fec40f88270e12 0x16fc19a80010f36) (w 0x6400784bf036a 0x5c00183ff0016 0x542bc8011002a 0x4400c8015101e)) (w 0x340074001800e 0x42000c0110002 0x10cb2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2722802 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u116 Z1034 116),Z2029,Z3437⟩,⟨Z331,Z1320,(R u110 (R u106 Z2372 106) 110),Z3823⟩,⟨Z545,Z1562,(R u124 (R u116 Z2678 116) 124),Z3954⟩,⟨Z782,Z1782,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4048⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u106 Z2147 106),Z3546⟩,⟨(R u1 Z408 1),(R (R Z1389 u92 92) u123 123),Z2409,Z3885⟩,⟨Z573,Z1595,(R u101 (R u85 Z2746 85) 101),Z3973⟩,⟨Z804,(R u116 Z1854 116),(R (R Z3236 u59 59) u64 64),Z4066⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R Z2219 u123 123),Z3619⟩,⟨Z488,Z1501,Z2433,Z3916⟩,⟨(R Z617 u92 92),Z1641,Z2823,Z4003⟩,⟨Z826,Z1905,Z3298,Z4086⟩⟩,⟨⟨Z176,Z1220,(R u106 Z2264 106),Z3722⟩,⟨Z515,Z1538,(R u116 Z2579 116),Z3934⟩,⟨(R u110 Z715 110),(R u101 (R u65 Z1704 65) 101),(R u116 Z2886 116),(R Z4029 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z1988 101),Z3323,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z2045,Z3454⟩,⟨Z335,(R (R Z1337 u92 92) u122 122),(R u110 Z2379 110),Z3831⟩,⟨Z550,Z1574,(R u124 (R u116 Z2687 116) 124),Z3959⟩,⟨Z786,Z1800,(R u121 Z3144 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R u110 (R u106 Z2161 106) 110),Z3570⟩,⟨(R u65 Z441 65),Z1395,Z2416,Z3897⟩,⟨(R Z589 u44 44),Z1599,Z2767,Z3977⟩,⟨Z809,(R u37 Z1873 37),Z3253,Z4071⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u106 Z2250 106),Z3649⟩,⟨(R u106 Z495 106),Z1513,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3920⟩,⟨Z645,Z1648,Z2850,Z4015⟩,⟨(R u21 (R u1 Z842 1) 21),(R u110 (R u101 Z1933 101) 110),(R u124 Z3303 124),Z4090⟩⟩,⟨⟨Z182,Z1227,Z2276,Z3758⟩,⟨Z520,Z1543,Z2613,Z3939⟩,⟨Z747,Z1728,(R u116 Z2902 116),Z4034⟩,⟨Z969,(R u101 Z1998 101),Z3333,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4143,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),Z2057,Z3500⟩,⟨Z359,Z1341,Z2387,Z3866⟩,⟨Z556,Z1584,(R u116 Z2692 116),Z3964⟩,⟨Z790,Z1814,(R u110 Z3187 110),Z4057⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,(R u21 Z1142 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3579⟩,⟨Z459,(R u21 Z1449 21),Z2424,Z3905⟩,⟨Z596,Z1604,Z2802,Z3983⟩,⟨Z814,(R u101 Z1890 101),(R Z3262 u123 123),Z4075⟩⟩,⟨⟨Z141,(R Z1203 u20 20),Z2254,Z3658⟩,⟨Z499,Z1520,(R u110 Z2462 110),Z3925⟩,⟨(R Z668 u69 69),(R Z1657 u92 92),Z2855,(R Z4020 u20 20)⟩,⟨Z924,(R u110 (R u101 Z1940 101) 110),(R u124 Z3309 124),Z4095⟩⟩,⟨⟨Z191,(R u121 Z1265 121),(R u110 (R u106 Z2356 106) 110),Z3762⟩,⟨Z531,Z1550,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3945⟩,⟨Z760,(R u106 Z1753 106),(R u121 Z2941 121),Z4038⟩,⟨Z980,Z2011,Z3352,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3521⟩,⟨Z402,(R (R Z1365 u25 25) u59 59),Z2392,Z3880⟩,⟨Z560,Z1588,(R u37 (R u21 Z2716 21) 37),Z3968⟩,⟨Z794,(R (R Z1842 u44 44) u52 52),Z3211,Z4061⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),Z2197,Z3614⟩,⟨Z471,(R u85 Z1488 85),Z2428,Z3910⟩,⟨Z613,(R Z1631 u64 64),Z2812,Z3993⟩,⟨Z820,(R u101 Z1896 101),Z3294,Z4080⟩⟩,⟨⟨(R Z162 u20 20),Z1216,(R u124 Z2259 124),Z3680⟩,⟨(R u106 Z503 106),Z1530,Z2486,Z3930⟩,⟨(R Z697 u46 46),(R u37 (R u1 Z1672 1) 37),(R (R Z2880 u52 52) u64 64),(R Z4025 u20 20)⟩,⟨(R Z932 u81 81),Z1983,Z3318,Z4101⟩⟩,⟨⟨Z288,(R u121 Z1277 121),(R u110 (R u106 Z2366 106) 110),Z3787⟩,⟨Z541,Z1558,(R u116 Z2627 116),Z3949⟩,⟨Z777,Z1770,(R u58 (R u57 Z2951 57) 58),Z4043⟩,⟨(R u116 Z1019 116),Z2022,Z3432,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),Z2030,Z3439⟩,⟨Z332,Z1322,(R u110 (R u106 Z2373 106) 110),Z3826⟩,⟨Z546,Z1563,(R u124 (R u116 Z2681 116) 124),Z3955⟩,⟨Z783,Z1785,(R u121 Z3132 121),Z4049⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u110 (R u106 Z2148 106) 110),Z3547⟩,⟨(R u1 Z411 1),(R (R Z1390 u92 92) u123 123),Z2413,Z3886⟩,⟨Z586,Z1596,Z2753,Z3974⟩,⟨Z805,(R u116 Z1856 116),(R (R Z3237 u59 59) u61 61),Z4067⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1170 85),(R Z2220 u123 123),Z3620⟩,⟨(R u106 Z489 106),Z1503,Z2435,Z3917⟩,⟨Z619,Z1642,Z2840,Z4006⟩,⟨Z827,(R u37 Z1909 37),Z3299,Z4087⟩⟩,⟨⟨Z178,Z1222,(R u124 (R u106 Z2265 106) 124),Z3724⟩,⟨Z516,Z1539,(R u116 Z2580 116),Z3935⟩,⟨Z718,Z1712,Z2889,(R Z4030 u20 20)⟩,⟨(R Z959 u20 20),(R u101 Z1995 101),Z3325,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),Z2046,Z3458⟩,⟨Z344,(R (R Z1338 u92 92) u122 122),Z2382,Z3832⟩,⟨Z551,Z1580,(R u124 (R u116 Z2688 116) 124),Z3960⟩,⟨Z787,Z1808,Z3155,Z4053⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R (R u106 Z2167 106) u122 122),Z3572⟩,⟨(R u65 Z446 65),Z1397,Z2418,(R Z3900 u20 20)⟩,⟨(R Z590 u44 44),Z1600,Z2768,Z3979⟩,⟨Z810,(R u37 Z1875 37),(R Z3258 u123 123),Z4072⟩⟩,⟨⟨(R u65 Z129 65),Z1191,(R u106 Z2251 106),Z3652⟩,⟨Z496,Z1514,(R (R Z2459 u46 46) u64 64),(R Z3922 u20 20)⟩,⟨Z647,(R Z1653 u92 92),Z2852,(R Z4017 u20 20)⟩,⟨(R Z906 u20 20),(R u101 Z1935 101),Z3305,Z4092⟩⟩,⟨⟨Z184,Z1229,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3759⟩,⟨Z521,Z1544,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3940⟩,⟨Z749,(R Z1737 u42 42),Z2909,Z4035⟩,⟨Z970,(R u101 Z1999 101),Z3337,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4144,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),Z2058,Z3501⟩,⟨Z365,Z1358,Z2388,Z3868⟩,⟨Z557,Z1585,(R u124 (R u116 Z2693 116) 124),Z3965⟩,⟨Z791,Z1818,Z3188,Z4058⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4167,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3602⟩,⟨Z460,(R u21 Z1461 21),Z2425,Z3906⟩,⟨Z600,Z1606,Z2804,Z3985⟩,⟨Z815,(R u101 Z1891 101),(R Z3263 u123 123),Z4077⟩⟩,⟨⟨Z150,(R Z1205 u20 20),(R u124 Z2255 124),Z3665⟩,⟨(R u106 Z500 106),Z1525,(R u110 Z2464 110),Z3926⟩,⟨(R Z669 u69 69),(R Z1658 u92 92),Z2859,(R Z4021 u20 20)⟩,⟨Z926,Z1958,Z3310,Z4096⟩⟩,⟨⟨Z247,(R u121 Z1268 121),(R u110 Z2359 110),Z3763⟩,⟨Z532,Z1553,(R (R Z2619 u52 52) u59 59),Z3946⟩,⟨Z774,(R u106 Z1758 106),(R u121 Z2943 121),Z4040⟩,⟨Z982,Z2016,Z3388,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4149,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3522⟩,⟨Z403,(R Z1366 u59 59),Z2394,Z3881⟩,⟨Z564,Z1589,(R u101 (R u85 Z2736 85) 101),Z3969⟩,⟨Z795,(R (R Z1843 u44 44) u52 52),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4063⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),Z2203,Z3615⟩,⟨Z473,(R u85 Z1493 85),Z2430,Z3911⟩,⟨(R Z614 u92 92),(R Z1632 u64 64),Z2813,Z3997⟩,⟨Z821,(R u101 Z1898 101),(R u124 Z3295 124),Z4083⟩⟩,⟨⟨Z172,Z1217,(R u124 (R u106 Z2261 106) 124),Z3716⟩,⟨(R u106 Z504 106),Z1532,(R Z2537 u81 81),Z3931⟩,⟨(R u110 Z706 110),(R u101 (R u65 Z1692 65) 101),(R (R Z2881 u52 52) u64 64),(R Z4026 u20 20)⟩,⟨Z936,(R u101 Z1985 101),Z3319,Z4102⟩⟩,⟨⟨(R Z298 u69 69),Z1288,(R u110 (R u106 Z2367 106) 110),Z3789⟩,⟨Z542,Z1559,(R u116 Z2630 116),Z3951⟩,⟨Z778,Z1771,(R u58 (R u57 Z2953 57) 58),Z4044⟩,⟨(R u116 Z1022 116),Z2023,Z3433,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2031,Z3451⟩,⟨Z333,Z1331,(R u110 (R u106 Z2374 106) 110),Z3829⟩,⟨Z547,Z1566,(R u124 (R u116 Z2682 116) 124),Z3956⟩,⟨Z784,Z1787,(R u121 Z3138 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4155,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,(R u110 (R u106 Z2150 106) 110),Z3564⟩,⟨(R u1 Z417 1),(R (R Z1391 u92 92) u123 123),Z2414,Z3895⟩,⟨(R Z587 u44 44),Z1597,Z2764,Z3975⟩,⟨Z806,(R u116 Z1860 116),Z3240,Z4069⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R Z2221 u123 123),Z3632⟩,⟨Z491,Z1511,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3918⟩,⟨Z621,Z1646,Z2841,Z4009⟩,⟨Z829,(R u37 Z1911 37),(R u124 Z3301 124),Z4088⟩⟩,⟨⟨Z179,Z1223,Z2267,Z3733⟩,⟨Z518,Z1540,(R u116 Z2583 116),Z3936⟩,⟨Z724,Z1724,(R u116 Z2896 116),(R Z4032 u20 20)⟩,⟨Z967,(R u101 Z1996 101),Z3327,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2047,Z3467⟩,⟨Z346,(R Z1339 u122 122),Z2383,Z3854⟩,⟨Z554,Z1582,(R u124 (R u116 Z2690 116) 124),Z3961⟩,⟨Z788,Z1809,Z3158,Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),Z2170,Z3575⟩,⟨(R u65 Z447 65),Z1400,Z2420,Z3903⟩,⟨(R Z591 u44 44),Z1602,Z2794,Z3980⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),(R Z3259 u123 123),Z4073⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u124 (R u106 Z2252 106) 124),Z3654⟩,⟨Z497,Z1515,(R (R Z2460 u44 44) u64 64),Z3923⟩,⟨Z648,(R Z1654 u92 92),Z2853,(R Z4018 u20 20)⟩,⟨Z920,(R u110 (R u101 Z1936 101) 110),(R u124 Z3307 124),Z4093⟩⟩,⟨⟨Z185,Z1230,(R u110 (R u101 Z2304 101) 110),Z3760⟩,⟨Z522,Z1545,(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3943 u20 20)⟩,⟨Z756,(R u106 Z1749 106),(R u121 Z2939 121),Z4036⟩,⟨Z971,(R u101 Z2000 101),Z3339,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1086 21),(R u121 (R u106 Z2093 106) 121),Z3505⟩,⟨Z400,(R (R Z1363 u25 25) u59 59),Z2389,Z3874⟩,⟨Z558,Z1586,(R u116 Z2696 116),Z3966⟩,⟨Z792,Z1822,(R u110 Z3200 110),Z4059⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3609⟩,⟨Z462,(R u85 Z1475 85),Z2426,Z3908⟩,⟨Z602,(R Z1629 u64 64),Z2806,Z3987⟩,⟨Z816,(R u101 Z1894 101),(R u124 Z3291 124),Z4078⟩⟩,⟨⟨Z156,Z1213,Z2256,Z3668⟩,⟨(R u106 Z501 106),Z1527,Z2471,Z3927⟩,⟨Z671,Z1659,Z2869,(R Z4022 u20 20)⟩,⟨Z927,(R u37 Z1971 37),Z3314,Z4099⟩⟩,⟨⟨Z284,(R u121 Z1271 121),(R u110 (R u106 Z2361 106) 110),Z3764⟩,⟨Z538,Z1554,(R u116 Z2624 116),Z3947⟩,⟨Z775,Z1761,(R u121 Z2944 121),Z4041⟩,⟨(R Z983 u81 81),Z2017,Z3390,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4150,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3524⟩,⟨Z404,(R (R Z1367 u25 25) u59 59),Z2399,Z3883⟩,⟨Z565,Z1591,(R u101 (R u85 Z2742 85) 101),Z3971⟩,⟨Z796,(R (R Z1844 u44 44) u52 52),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),Z2205,Z3616⟩,⟨Z476,Z1496,Z2431,Z3913⟩,⟨(R Z615 u92 92),Z1634,Z2814,Z3999⟩,⟨Z822,(R u101 Z1901 101),(R u124 Z3296 124),Z4084⟩⟩,⟨⟨Z173,Z1218,(R u106 Z2262 106),Z3719⟩,⟨(R u106 Z505 106),Z1533,Z2541,Z3932⟩,⟨(R u110 Z707 110),(R u101 (R u65 Z1698 65) 101),(R (R Z2884 u52 52) u64 64),(R Z4027 u20 20)⟩,⟨Z954,(R u101 Z1986 101),Z3321,Z4104⟩⟩,⟨⟨Z300,(R Z1309 u25 25),(R u110 (R u106 Z2368 106) 110),Z3791⟩,⟨Z543,Z1560,(R Z2646 u123 123),Z3952⟩,⟨Z780,Z1773,(R u58 (R u57 Z2955 57) 58),Z4045⟩,⟨(R u116 Z1025 116),Z2025,Z3434,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4137,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2044,Z3452⟩,⟨Z334,(R (R Z1336 u92 92) u122 122),(R u110 Z2375 110),Z3830⟩,⟨Z548,Z1572,(R u124 (R u116 Z2684 116) 124),Z3957⟩,⟨Z785,Z1796,(R u121 Z3143 121),Z4051⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R u110 (R u106 Z2156 106) 110),Z3566⟩,⟨(R u65 Z434 65),(R (R Z1392 u92 92) u123 123),Z2415,Z3896⟩,⟨(R Z588 u44 44),Z1598,Z2765,Z3976⟩,⟨Z808,Z1866,Z3247,Z4070⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R Z2222 u123 123),Z3645⟩,⟨(R u106 Z492 106),Z1512,(R (R Z2457 u44 44) u46 46),Z3919⟩,⟨Z622,Z1647,Z2849,Z4013⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1915 37),(R u124 Z3302 124),Z4089⟩⟩,⟨⟨Z181,Z1225,(R u124 Z2268 124),Z3756⟩,⟨Z519,Z1541,Z2594,Z3938⟩,⟨Z736,Z1725,(R u116 Z2897 116),(R Z4033 u20 20)⟩,⟨Z968,(R u101 Z1997 101),Z3328,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2052,Z3491⟩,⟨(R Z352 u69 69),(R (R Z1340 u92 92) u122 122),Z2385,Z3861⟩,⟨Z555,Z1583,(R u124 (R u116 Z2691 116) 124),(R Z3963 u20 20)⟩,⟨Z789,Z1811,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4056⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3578⟩,⟨Z455,Z1406,Z2421,Z3904⟩,⟨Z592,Z1603,Z2797,(R Z3981 u20 20)⟩,⟨Z813,(R u101 Z1889 101),(R Z3260 u123 123),Z4074⟩⟩,⟨⟨Z139,Z1202,(R u106 Z2253 106),Z3656⟩,⟨(R u106 Z498 106),Z1516,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3924⟩,⟨Z656,(R Z1655 u92 92),Z2854,(R Z4019 u20 20)⟩,⟨Z923,(R u110 (R u101 Z1939 101) 110),(R u124 Z3308 124),Z4094⟩⟩,⟨⟨Z187,Z1231,(R u110 (R u101 Z2311 101) 110),Z3761⟩,⟨Z528,Z1547,(R (R Z2617 u49 49) u52 52),Z3944⟩,⟨Z757,(R u106 Z1752 106),(R u121 Z2940 121),Z4037⟩,⟨Z979,Z2009,Z3341,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4147,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3517⟩,⟨Z401,(R (R Z1364 u25 25) u59 59),Z2390,Z3875⟩,⟨Z559,Z1587,(R u37 (R u21 Z2710 21) 37),Z3967⟩,⟨Z793,(R (R Z1839 u44 44) u52 52),(R Z3206 u122 122),Z4060⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1157 85),(R (R Z2196 u41 41) u59 59),Z3613⟩,⟨Z470,(R u85 Z1487 85),Z2427,Z3909⟩,⟨(R Z612 u92 92),(R Z1630 u64 64),Z2811,Z3990⟩,⟨Z817,(R u101 Z1895 101),Z3292,Z4079⟩⟩,⟨⟨Z159,Z1214,(R u124 Z2257 124),Z3670⟩,⟨Z502,Z1529,(R u110 Z2477 110),Z3928⟩,⟨(R Z694 u46 46),(R u37 (R u1 Z1666 1) 37),Z2875,(R Z4024 u20 20)⟩,⟨Z929,(R u37 Z1974 37),Z3317,Z4100⟩⟩,⟨⟨Z287,(R u121 Z1274 121),(R u110 (R u106 Z2362 106) 110),Z3784⟩,⟨Z539,Z1557,(R u116 Z2626 116),Z3948⟩,⟨Z776,Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4042⟩,⟨(R Z985 u81 81),Z2019,Z3427,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u110 (R u106 Z2144 106) 110),Z3545⟩,⟨Z405,Z1384,Z2401,Z3884⟩,⟨Z568,Z1592,(R u101 (R u85 Z2745 85) 101),Z3972⟩,⟨Z797,(R u116 Z1847 116),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R Z2217 u123 123),Z3618⟩,⟨Z486,Z1500,Z2432,Z3914⟩,⟨(R Z616 u92 92),Z1636,Z2815,Z4001⟩,⟨Z825,(R u101 (R Z1904 u69 69) 101),(R u124 Z3297 124),Z4085⟩⟩,⟨⟨Z175,Z1219,(R u124 (R u106 Z2263 106) 124),Z3721⟩,⟨Z512,Z1537,(R u116 Z2571 116),Z3933⟩,⟨(R u110 Z713 110),(R u101 (R u65 Z1703 65) 101),(R (R Z2885 u52 52) u64 64),(R Z4028 u20 20)⟩,⟨Z956,(R u101 Z1987 101),Z3322,Z4105⟩⟩,⟨⟨(R Z323 u5 5),Z1319,(R u110 Z2370 110),Z3792⟩,⟨Z544,Z1561,(R u124 (R u116 Z2675 116) 124),Z3953⟩,⟨Z781,Z1774,(R u124 (R u116 Z3095 116) 124),Z4046⟩,⟨(R u116 Z1031 116),Z2028,Z3436,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
