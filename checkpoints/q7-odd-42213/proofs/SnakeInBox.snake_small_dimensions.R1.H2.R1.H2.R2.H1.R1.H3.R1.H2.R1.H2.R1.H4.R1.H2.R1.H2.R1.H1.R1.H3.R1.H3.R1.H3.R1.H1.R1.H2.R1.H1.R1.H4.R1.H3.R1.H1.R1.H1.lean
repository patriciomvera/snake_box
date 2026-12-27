import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 117660629778496) (lf 56628540203047) (lf 56628540203047)) (lf 106115691323553) (lf 1013431976714698912)) (node (node (lf 42333143932933) (lf 3342687) (lf 42333143932933) (lf 42333143932933)) (lf 4228243495) (lf 1794253) (lf 2056427)) (node (node (lf 47830836387863) (lf 10939924496) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 16174948497) (lf 132507057660081)) (node (node (lf 86441664369572614550765582) (lf 12214255651) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103916399665309) (lf 123709890977949) (lf 1720444884026638398))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15436636262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1614019) (lf 107598382910851810972958756)) (node (node (lf 927828394321764486) (lf 3457383) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450033) (lf 7315628109) (lf 132507057627309)) (node (node (lf 118209782145159) (lf 548888) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220161190) (lf 14765670596) (lf 2023651)) (node (node (lf 53328528793617) (lf 1335403) (lf 53328528793617) (lf 53328528793617)) (lf 9298010295745849426076) (lf 69825498701915) (lf 141304224686273))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 1417379) (lf 138552827412566) (lf 1417379) (lf 1417379)) (lf 56630687948871) (lf 13208364209916567371814)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 5302181903) (lf 69826438094895)) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 1108003719927611542) (lf 25233784888)) (node (node (lf 123708011454621) (lf 15436415078) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672799) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 7315365933) (lf 15772467302) (lf 7315365933) (lf 7315365933)) (lf 15638077639) (lf 128108608659625)) (node (node (lf 29138736029701) (lf 3416479) (lf 29138736029701) (lf 29138736029701)) (lf 92484965266054652776169490) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 85837127663781805736280084) (lf 105563719991326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 10773132750418740527108) (lf 138550545711156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105015642808479) (lf 9371954918370892693662) (lf 3490079)))) (node (node (node (node (lf 286727) (lf 3227955) (lf 286727) (lf 286727)) (node (lf 100617059377319) (lf 12885778496) (lf 100617059377319) (lf 100617059377319)) (lf 141300197728433) (lf 1153045214430625952)) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1925327) (lf 62129722662957)) (node (node (lf 47832446984211) (lf 117657408552976) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 6107619411) (lf 9445818464107210014896)) (node (node (lf 105014032031895) (lf 1597475) (lf 105014032031895) (lf 105014032031895)) (lf 106115557138589) (lf 15101305037) (lf 9445881521099734106302))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 16107044931) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 130307766132933)) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446957) (lf 15906513101) (lf 139104127393965)) (node (node (lf 963870386419851398) (lf 15301640216) (lf 963870386419851398) (lf 963870386419851398)) (lf 9076653868811560468630) (lf 14765555860) (lf 2056403)) (node (node (lf 35736342732817) (lf 16912449571) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 69825498701855) (lf 1157564759124345024))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 1532079) (lf 15033262176) (lf 1532079) (lf 1532079)) (lf 14430101703) (lf 8781695141208057757862)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 16040730831) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 123155772080156) (lf 837756402579759250) (lf 837756402579759250)) (lf 8254906427) (lf 712729) (lf 8389615675)) (node (node (lf 1335331) (lf 17047027838) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 140202833862863) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906250925) (lf 16107044971) (lf 15906250925) (lf 15906250925)) (lf 15637979273) (lf 16175145189)) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 12396644407632502292496) (lf 62129856913457)) (node (node (lf 103914654638229) (lf 123155906297886) (lf 103914654638229) (lf 103914654638229)) (lf 35738221977629) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 125905692598437) (lf 13087719478) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 53332690051153) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 139650862661696) (lf 127005875314855) (lf 127005875314855)) (lf 1153027620231151776) (lf 15504023779)) (node (node (lf 17043571204103) (lf 3391845) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 1679437) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 10469212184) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835947558) (lf 1761491) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 14362632278) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 123709890863261) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 17046683715) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13758931077) (lf 1062977070778040484)) (node (node (lf 82209907429036952849072136) (lf 3211631) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11216124835161333678124) (lf 15906611405) (lf 1957999)) (node (node (lf 3825475609) (lf 16107044888) (lf 3825475609) (lf 3825475609)) (lf 35737953558553) (lf 5839052823) (lf 1728691)) (node (node (lf 53330676293649) (lf 12080971828) (lf 53330676293649) (lf 53330676293649)) (lf 35738356146207) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 1053944579064430754) (lf 139653010145376) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14430036103) (lf 1908841)) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 13893165199) (lf 140203773452495)) (node (node (lf 981886983952621714) (lf 131951865233436) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 6241869907) (lf 16980599003)) (node (node (lf 811043) (lf 13087703092) (lf 811043) (lf 811043)) (lf 106115691372703) (lf 122610245099679) (lf 3522833))) (node (node (node (lf 11342520455) (lf 3178845) (lf 11342520455) (lf 11342520455)) (node (lf 12684992653) (lf 17046683755) (lf 12684992653) (lf 12684992653)) (lf 127556637982856) (lf 1925227)) (node (node (lf 12147990677) (lf 3441023) (lf 12147990677) (lf 12147990677)) (lf 33538930286629) (lf 14027448465) (lf 13577312605488242360368)) (node (node (lf 8117288054694580748428) (lf 15771877406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33538661785629) (lf 68725718605853) (lf 1139548160517701820)) (node (node (lf 99517413499013) (lf 126456051843126) (lf 99517413499013) (lf 99517413499013)) (lf 96716463925156082222497824) (lf 6510321697) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 15033983072) (lf 127005875298439) (lf 127005875298439)) (lf 565315) (lf 59930430971941)) (node (node (lf 113810124972175) (lf 3539301) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 5436448781) (lf 132507057823949)) (node (node (lf 118209782145171) (lf 1376280) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 14430134419) (lf 811059)) (node (node (lf 53328528793629) (lf 15302156388) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 16980353181) (lf 141304358904033))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915941000) (lf 126458199326806) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15369609413) (lf 1892455)) (node (node (lf 7674638256168252850316) (lf 3408241) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 6376005711) (lf 69826572574799)) (node (node (lf 50029859676187) (lf 10469269532) (lf 50029859676187) (lf 50029859676187)) (lf 4362543157) (lf 135804653068439) (lf 17114783927)) (node (node (lf 123705863954577) (lf 1597608) (lf 123705863954577) (lf 123705863954577)) (lf 69823216705591) (lf 105784551419033653416149022) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 131956697071716) (lf 3288702989) (lf 3288702989)) (lf 127008023044231) (lf 7584161893)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 8781650092566125265038) (lf 9372026984762366017742)) (node (node (lf 51131384569883) (lf 10940039198) (lf 51131384569883) (lf 51131384569883)) (lf 9224227824150620029082) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 1859747) (lf 126455917625396) (lf 1859747) (lf 1859747)) (lf 140200686117023) (lf 140202699579551) (lf 3490073))) (node (node (node (lf 756683911430455428) (lf 3342685) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 745551) (lf 1007723)) (node (node (lf 17044108140563) (lf 9663873040) (lf 17044108140563) (lf 17044108140563)) (lf 11363464596172608782356) (lf 14027432081) (lf 141303419363537)) (node (node (lf 52229017165847) (lf 1376291) (lf 52229017165847) (lf 52229017165847)) (lf 95509714830349899919622172) (lf 68725718491165) (lf 69826438225983)) (node (node (lf 8412490009117514285188) (lf 138550679928886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208974138999439392) (lf 141302345490593) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 56628540137479) (lf 123158187999296) (lf 56628540137479) (lf 56628540137479)) (lf 141300197744817) (lf 1153045214564941984)) (node (node (lf 9887797121271134789636) (lf 3375457) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154436111) (lf 1925325) (lf 1941613)) (node (node (lf 30238247673863) (lf 100065222246416) (lf 30238247673863) (lf 30238247673863)) (lf 103366241173668) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 88521357615255) (lf 12215148598) (lf 88521357615255) (lf 88521357615255)) (lf 139100906021045) (lf 16980353243) (lf 141304358887647))) (node (node (node (lf 873787397950718084) (lf 3211577) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 1925187) (lf 97318121824421) (lf 97318121824421)) (lf 1630403) (lf 13134550210374361710628)) (node (node (lf 927837191354318991) (lf 3506535) (lf 927837191354318991) (lf 927837191354318991)) (lf 35737416622097) (lf 100344827939109294114897932) (lf 139104127590605)) (node (node (lf 819742003734659206) (lf 1597464) (lf 819742003734659206) (lf 819742003734659206)) (lf 1107989974220161174) (lf 14765670548) (lf 2023635)) (node (node (lf 53330676293663) (lf 1925283) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 1532077) (lf 139652339056726) (lf 1532077) (lf 1532077)) (lf 47834057990151) (lf 13208337187768711561254)) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 7449862223) (lf 110620845065368920025317422)) (node (node (lf 102815008776339) (lf 10469531676) (lf 102815008776339) (lf 102815008776339)) (lf 4228358203) (lf 1108007568553853078) (lf 2056315)) (node (node (lf 123708011454609) (lf 1925288) (lf 123708011454609) (lf 123708011454609)) (lf 69823216607263) (lf 123710025162959) (lf 3416479))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 131956831289446) (lf 11879686309) (lf 11879686309)) (lf 14027382921) (lf 16175145191)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 62127843418129) (lf 1974385)) (node (node (lf 85837127663781805736230924) (lf 10603749406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 10773348923200854310916) (lf 139650057355316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551833775) (lf 9371950412022486253726) (lf 3522847)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 96218610196615) (lf 15772155968) (lf 96218610196615) (lf 96218610196615)) (lf 141300197728417) (lf 1859683)) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (lf 7449468943) (lf 1794243) (lf 68727060930637)) (node (node (lf 30238650327047) (lf 123154966773776) (lf 30238650327047) (lf 30238650327047)) (lf 103366241058964) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 122606218076311) (lf 1335363) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472885) (lf 16980386013) (lf 9445881521099733975230))) (node (node (node (lf 4630618117) (lf 3211583) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 16107724912) (lf 97318121808009) (lf 97318121808009)) (lf 1459208065340948484) (lf 130307766132901)) (node (node (lf 82208726765350394861289480) (lf 3260777) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62125695672337) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 1677910037) (lf 15435874328) (lf 1677910037) (lf 1677910037)) (lf 35737953558581) (lf 1761367) (lf 2056371)) (node (node (lf 53330676293661) (lf 16912769148) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211759) (lf 69825364451415) (lf 1157564758318907584))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 1925295) (lf 15772418144) (lf 1925295) (lf 1925295)) (lf 15503843527) (lf 9076843046387410583718)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 14027448463) (lf 140203907735759)) (node (node (lf 981871590655615122) (lf 125354795368476) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 794649) (lf 8523833435)) (node (node (lf 303139) (lf 100067638165556) (lf 303139) (lf 303139)) (lf 106115691405471) (lf 123710025097375) (lf 3244301))) (node (node (node (lf 13745036271621) (lf 3539287) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684992677) (lf 16108052592) (lf 12684992677) (lf 12684992677)) (lf 127557309087940) (lf 132506789388457)) (node (node (lf 12147925139) (lf 3359103) (lf 12147925139) (lf 12147925139)) (lf 12282388627) (lf 12396716465226540220432) (lf 62129722695729)) (node (node (lf 121506840682645) (lf 125354929586206) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311925) (lf 1810525) (lf 1153060609606910172)) (node (node (lf 99517145063557) (lf 117659958689846) (lf 99517145063557) (lf 99517145063557)) (lf 9371806279240076607646) (lf 53332690051105) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 14362001475) (lf 127004935774343) (lf 127004935774343)) (lf 1153027620231053472) (lf 8634112179769926238370)) (node (node (lf 9961593105864873598982) (lf 3424613) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 84023517546408279781031942) (lf 10603446296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579666835947542) (lf 1794259) (lf 1007715)) (node (node (lf 18144022470681) (lf 15033172003) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 139103322218653) (lf 141304359002353))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 17047249022) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1876165) (lf 1044961022799544484)) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11216124826914795126800) (lf 15906480269) (lf 69826572574823)) (node (node (lf 84626873552489231146975240) (lf 16912449560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4362543159) (lf 52232641372183) (lf 1126035161941164210)) (node (node (lf 88521357631633) (lf 12215189558) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956079) (lf 52232641437727) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (lf 15503777927) (lf 62129454243941)) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497320592) (lf 16040845519) (lf 140203773452463)) (node (node (lf 1286173) (lf 138548935098396) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 6376087635) (lf 16980598971)) (node (node (lf 1351843) (lf 117659824472116) (lf 1351843) (lf 1351843)) (lf 140200686117047) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 9731907717) (lf 3244381) (lf 9731907717) (lf 9731907717)) (node (lf 15906349229) (lf 17047576702) (lf 15906349229) (lf 15906349229)) (lf 127557309087880) (lf 893035)) (node (node (lf 12147925125) (lf 3473791) (lf 12147925125) (lf 12147925125)) (lf 31339638464533) (lf 132506252353743) (lf 13577312604388730732592)) (node (node (lf 8117414157133615939732) (lf 131951999451166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 125906229502117) (lf 12214689846) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 12986944728738600452128) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 15301640259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 581699) (lf 59930162274341)) (node (node (lf 96217938911367) (lf 3359079) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 6241755205) (lf 132507057823917)) (node (node (lf 100615985488007) (lf 12080021528) (lf 100615985488007) (lf 100615985488007)) (lf 105015642841239) (lf 14698569875) (lf 679987)) (node (node (lf 18144022437905) (lf 15435874339) (lf 18144022437905) (lf 18144022437905)) (lf 7084401006900703232156) (lf 139103053652125) (lf 141304358904001))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 385069) (lf 14362173526) (lf 385069) (lf 385069)) (lf 13758931077) (lf 61029942616103)) (node (node (lf 7674638256168252850312) (lf 3441009) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607919) (lf 7449747535) (lf 69826572574767)) (node (node (lf 87421711769747) (lf 10940022812) (lf 87421711769747) (lf 87421711769747)) (lf 3825639449) (lf 1108007568553951430) (lf 16577781975)) (node (node (lf 123708011454623) (lf 14362673238) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 105785658228184424664121374) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3440973) (lf 13355786375) (lf 13355786375)) (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 1621357445551800420)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 51129505521685) (lf 11275583518) (lf 51129505521685) (lf 51129505521685)) (lf 1548349) (lf 16846135515) (lf 2072701)) (node (node (lf 1351717) (lf 12080472116) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 8265145767599913156766) (lf 3522841))) (node (node (node (lf 15944059559941) (lf 3211615) (lf 15944059559941) (lf 15944059559941)) (lf 3288719399) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 30238247673875) (lf 85771570872336) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 52231030431771) (lf 1376419) (lf 52231030431771) (lf 52231030431771)) (lf 106115557187765) (lf 12839366271999406604316) (lf 1720444884832075870)) (node (node (lf 8412526037914533249156) (lf 139650191573046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421873) (lf 123709890896033) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 125357211287616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 141300197744801) (lf 9445746397716005126304)) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 1695939) (lf 68727060930661)) (node (node (lf 47832447000599) (lf 105562780467216) (lf 47832447000599) (lf 47832447000599)) (lf 103366241173652) (lf 8855446076609906966672) (lf 141303419117745)) (node (node (lf 88521357582479) (lf 12885426211) (lf 88521357582479) (lf 88521357582479)) (lf 139100906021021) (lf 14832853149) (lf 140203773386943))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1597547) (lf 92919941079177) (lf 92919941079177)) (lf 1728707) (lf 13134568224772871192612)) (node (node (lf 927837191354310790) (lf 3539303) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 14027432133) (lf 139104127590573)) (node (node (lf 963857191810515078) (lf 14362001432) (lf 963857191810515078) (lf 963857191810515078)) (lf 1107986125593821334) (lf 14094467220) (lf 2023603)) (node (node (lf 18143888220177) (lf 16107044899) (lf 18143888220177) (lf 18143888220177)) (lf 35738356244535) (lf 69825498701903) (lf 141303419248833))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 1925293) (lf 125359358771296) (lf 1925293) (lf 1925293)) (lf 56630687883271) (lf 9076870068535266394310)) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 14027448519) (lf 140203907735783)) (node (node (lf 120407194820755) (lf 13087506460) (lf 120407194820755) (lf 120407194820755)) (lf 4094124083) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 864779649745649808) (lf 16107503728) (lf 864779649745649808) (lf 864779649745649808)) (lf 96111964126363120197550110) (lf 140202833862871) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 132506789404841)) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550840499) (lf 62128917192721) (lf 62129856946281)) (node (node (lf 88521223397525) (lf 13087522846) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860061) (lf 14698569883) (lf 1711436585126035516)) (node (node (lf 99517413531813) (lf 105565330604086) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 1843297) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (lf 869299194305052832) (lf 6913040483)) (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (lf 91277957943850287122137102) (lf 1925339) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 15771762704) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 8191075032088930599054) (lf 1597603) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 15101304989) (lf 9445881521099197104318))) (node (node (node (lf 2483200005) (lf 3277119) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289445) (lf 16912449603) (lf 128104984289445) (lf 128104984289445)) (lf 1679557) (lf 128108474179749)) (node (node (lf 82209907429028706310520840) (lf 3309933) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446929) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 2214797335) (lf 876568) (lf 2214797335) (lf 2214797335)) (lf 31339772813337) (lf 6376054855) (lf 1859795)) (node (node (lf 35736342700049) (lf 17046683683) (lf 35736342700049) (lf 35736342700049)) (lf 35738356211743) (lf 52232909938719) (lf 1157563658807279808))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 1532067) (lf 131956428636256) (lf 1532067) (lf 1532067)) (lf 13893165191) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 14966972615) (lf 140203907735727)) (node (node (lf 981886983952629915) (lf 126454307012636) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819341499) (lf 1794139) (lf 8523833403)) (node (node (lf 319523) (lf 105565196386356) (lf 319523) (lf 319523)) (lf 140200686117051) (lf 140202833862815) (lf 3293455))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 16912449643) (lf 11611185293) (lf 11611185293)) (lf 114362498449544) (lf 15638241449)) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 15101206735) (lf 13577312605488510992464)) (node (node (lf 103914386137229) (lf 126454441230366) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311917) (lf 68725987057755) (lf 1153060609606910140)) (node (node (lf 125906229469349) (lf 123157516910646) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 6510338081) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (lf 1153027620096835744) (lf 1876069)) (node (node (lf 87420906365063) (lf 3457381) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 100615985488019) (lf 286744) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 1728659) (lf 1007699)) (node (node (lf 18144022470673) (lf 15033720928) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 16980353229) (lf 141304359002337))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 123159664394326) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1613957) (lf 1062975421309026468)) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 1695823) (lf 62129856897103)) (node (node (lf 1269787) (lf 17046683672) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 12617996332616565440534) (lf 17114783975)) (node (node (lf 106113677910173) (lf 12886278208) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 69825364418591) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 3288703013) (lf 15301697636) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 7047274597)) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 14966972559) (lf 131407143362735)) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (lf 12819325083) (lf 6376087579) (lf 17114816731)) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 140202699579599) (lf 3277079))) (node (node (node (lf 11342520453) (lf 3277149) (lf 11342520453) (lf 11342520453)) (node (lf 15906218125) (lf 138554572243056) (lf 15906218125) (lf 15906218125)) (lf 127557309071496) (lf 909419)) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661720085) (lf 15101206733) (lf 132507192107241)) (node (node (lf 8117414157133615890572) (lf 138549069316126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810909) (lf 53332555702301) (lf 2089087)) (node (node (lf 125906229436549) (lf 15772074038) (lf 125906229436549) (lf 125906229436549)) (lf 11806208975238779568160) (lf 141302345490653) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 15302418532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 680003) (lf 13134568226422340206660)) (node (node (lf 113810124955783) (lf 3408231) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 7315497029) (lf 139104396091597)) (node (node (lf 118208171532423) (lf 12214255640) (lf 118208171532423) (lf 118208171532423)) (lf 105015642742935) (lf 14161584277) (lf 1666398938913718322)) (node (node (lf 35736342749209) (lf 15436374118) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 141304358772929))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380318609442) (lf 15772336214) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15369543813) (lf 61029808365607)) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 6375989319) (lf 69826438291535)) (node (node (lf 102815008792731) (lf 98966515908636) (lf 102815008792731) (lf 102815008792731)) (lf 4362543129) (lf 999917328870719638) (lf 16577781943)) (node (node (lf 106113677893777) (lf 15033761888) (lf 106113677893777) (lf 106113677893777)) (lf 34638307647519) (lf 123710025195735) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 4094009381) (lf 139653278580836) (lf 4094009381) (lf 4094009381)) (lf 15637995717) (lf 132506789404901)) (node (node (lf 29139004465171) (lf 3375485) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 51131384602653) (lf 98966650126366) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026805) (lf 14832853147) (lf 68726792364093)) (node (node (lf 55528894341157) (lf 15772057652) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 9371954918371161194654) (lf 3490077))) (node (node (node (lf 24740957921293) (lf 3244383) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 1695949) (lf 1958123)) (node (node (lf 17044108140551) (lf 86871082516496) (lf 17044108140551) (lf 17044108140551)) (lf 11363464596172608667668) (lf 16175079633) (lf 132507191877809)) (node (node (lf 86441664234464075638292494) (lf 12080021539) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115557187741) (lf 15101305051) (lf 1720444884832075838)) (node (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 141302345474209) (lf 3326251))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 126456722931776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115557105825) (lf 1153045214564843680)) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (lf 4228243471) (lf 1794255) (lf 62129722662989)) (node (node (lf 30238650327059) (lf 13087408144) (lf 30238650327059) (lf 30238650327059)) (lf 99517749035156) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 122606352326807) (lf 12886237248) (lf 122606352326807) (lf 122606352326807)) (lf 106115557138605) (lf 139103053766813) (lf 9445881521099734106334))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 1925315) (lf 97318121824393) (lf 97318121824393)) (lf 1859779) (lf 13134568226422339960868)) (node (node (lf 1187857) (lf 3178857) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 14832771277) (lf 130307497500845)) (node (node (lf 963870386419851410) (lf 15033171992) (lf 963870386419851410) (lf 963870386419851410)) (lf 1107989974220062870) (lf 120960373522580) (lf 2056419)) (node (node (lf 35736342732825) (lf 16107462768) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244511) (lf 53332689936415) (lf 1157564759124345056))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 1433763) (lf 126458870415456) (lf 1433763) (lf 1433763)) (lf 12027664488512300269574) (lf 9076870068535266394278)) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 14966989007) (lf 132507192058063)) (node (node (lf 120409073901723) (lf 117658213859356) (lf 120409073901723) (lf 120409073901723)) (lf 4228341787) (lf 794711) (lf 8389615707)) (node (node (lf 1008894837821505680) (lf 16912810108) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 96114251522628260181950494) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 139653412798566) (lf 11879686285) (lf 11879686285)) (lf 14027366537) (lf 15638257833)) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 12396716473473078771788) (lf 62129856946225)) (node (node (lf 103914654638235) (lf 117658348077086) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977645) (lf 16846119067) (lf 141304224522429)) (node (node (lf 95119098552453) (lf 12214362166) (lf 95119098552453) (lf 95119098552453)) (lf 140200551768223) (lf 6510338141) (lf 3227941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707719) (lf 138551351017536) (lf 100616656707719) (lf 100616656707719)) (lf 1153027620231151792) (lf 106993846205060452603936802)) (node (node (lf 918828892453707908) (lf 3375461) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 131951059927056) (lf 47832446984199) (lf 47832446984199)) (lf 34638441930791) (lf 12470404365078690807826) (lf 9445818464106941382832)) (node (node (lf 8191210140077751713934) (lf 14362001443) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 139103322218701) (lf 9445881518900173848766))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 792726454291169416) (lf 16913031292) (lf 792726454291169416) (lf 792726454291169416)) (lf 15369609413) (lf 1062977070778040516)) (node (node (lf 82209907429036952849072140) (lf 3342701) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11215908654132681342992) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 2214797333) (lf 1925144) (lf 2214797333) (lf 2214797333)) (lf 3825655861) (lf 6376054807) (lf 1859763)) (node (node (lf 53330676293657) (lf 17046986878) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 1925307) (lf 138553498501216) (lf 1925307) (lf 1925307)) (lf 15503909063) (lf 9076870067985174806694)) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497320616) (lf 16040714439) (lf 132507191861423)) (node (node (lf 981886983818403986) (lf 15771861020) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107379) (lf 6376104027) (lf 17114833147)) (node (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (lf 106115691372719) (lf 140202699612375) (lf 3457297))) (node (node (node (lf 9731907719) (lf 3490139) (lf 9731907719) (lf 9731907719)) (node (lf 15906218149) (lf 16913358972) (lf 15906218149) (lf 15906218149)) (lf 1044949476048404616) (lf 16175145129)) (node (node (lf 10537312389) (lf 3408255) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 16174948559) (lf 13577312605488510992432)) (node (node (lf 6936696433977169445004) (lf 10604077086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311901) (lf 53332555816989) (lf 1153060609606779068)) (node (node (lf 125905424130181) (lf 125356540198966) (lf 125905424130181) (lf 125905424130181)) (lf 35738356260913) (lf 6510321745) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 59930430972003)) (node (node (lf 113809185431687) (lf 3506533) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 7315529805) (lf 139104396091621)) (node (node (lf 118208171532435) (lf 1335320) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 14698602707) (lf 1007667)) (node (node (lf 35736342749213) (lf 15301640227) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 14832738461) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957384) (lf 125358687682646) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15369543813) (lf 1062977070777794724)) (node (node (lf 7674638247921714299016) (lf 3375473) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 5436465223) (lf 62129856897071)) (node (node (lf 32437673631771) (lf 86871887822876) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 122609976533143) (lf 17114783959)) (node (node (lf 123705863954589) (lf 1376323) (lf 123705863954589) (lf 123705863954589)) (lf 34638576148511) (lf 69825364353055) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 15772450916) (lf 4094042157) (lf 4094042157)) (lf 118211393151111) (lf 7584161895)) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 16040714383) (lf 140203773255855)) (node (node (lf 51129505521691) (lf 10603487262) (lf 51129505521691) (lf 51129505521691)) (lf 16845889723) (lf 104576584825608357357961242) (lf 17114816699)) (node (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (lf 140200686117039) (lf 122609976598687) (lf 3293463))) (node (node (node (lf 11342585993) (lf 3293533) (lf 11342585993) (lf 11342585993)) (node (lf 8707709976289488437388) (lf 139654083887216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 647245) (lf 876643)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 16174948557) (lf 141303419363561)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 68725987057693) (lf 69827243532351)) (node (node (lf 6641602578041397330052) (lf 131953610063926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238511067168) (lf 123710025212065) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 15435874371) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 811075) (lf 13134568226422340206628)) (node (node (lf 783713206245908614) (lf 3424615) (lf 783713206245908614) (lf 783713206245908614)) (lf 8781505959783715618958) (lf 5167947789) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 12885426200) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 14832672917) (lf 2056439)) (node (node (lf 35736342749201) (lf 1925155) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401632412) (lf 1826911) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 1433773) (lf 131955757547606) (lf 1433773) (lf 1433773)) (lf 1630279) (lf 13208364209916567371846)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 7449731143) (lf 69826438291503)) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (lf 11511056563710617616408) (lf 1108007568553951382) (lf 16577650871)) (node (node (lf 123705863938193) (lf 15302197348) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672815) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 15435915366) (lf 7315234853) (lf 7315234853)) (lf 13356277897) (lf 15638257893)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 62127843434513) (lf 9372026984762365821102)) (node (node (lf 51129237020685) (lf 100066161770526) (lf 51129237020685) (lf 51129237020685)) (lf 68723839311931) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 55528894275589) (lf 131953475846196) (lf 55528894275589) (lf 55528894275589)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3522845))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 1679555) (lf 1925347)) (node (node (lf 30238650343447) (lf 9663963152) (lf 30238650343447) (lf 30238650343447)) (lf 103915996995733) (lf 15101206673) (lf 141303419347153)) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472891) (lf 139103322218715) (lf 1720444884831944766)) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 1153045214564942032) (lf 3457327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29ee0cb83ad07e9 0xc7e18f8725064d 0x3b40f883930615 0xc9e171832283e3) (w 0x29f607681eb0615 0xf0453fc7450efd 0xf341eb82509503 0x2a0e38a877e879b)) (q (w 0x2242542c79d0c11 0x2a1e45c889191c2 0x2a2639b85d50a75 0x205a433c8ed10cd) (w 0x16a4540481791da 0x2a3647088de9517 0x1f940f14a8f910a 0x2a4600787af0f62))) (q (q (w 0x2a4e392872f0c8d 0x2da54ac6b30ef9 0x25e247808f012e 0x2a5e39187290f0d) (w 0x2a660b280c70291 0x1dfc54dc7170625 0x2a7e3948522953b 0xb5c1894aa18ed6)) (q (w 0x1daa552c10d1547 0x1cdc29f4aa78e9e 0x2aae47688ea9553 0x1d8c3bf8aad91ba) (w 0x150a557c7450b6a 0x112429ec53d0e46 0x10d429245438b86 0x1ca4559c0f31563)))) (q (q (q (w 0x1d7c54688b8956b 0x37c17c4ab78dda 0xf2c1ea82509573 0xf56306863e8797) (w 0x2aee47588ed1195 0x2af63a787970edd 0x213a55fc8e11065 0x13f42ff4ac191b6)) (q (w 0x2b163a7876e9587 0x220a563c38b1579 0x1c72441c8eb11da 0x1dba3e4c7c91182) (w 0x23063ca874f072a 0x203a564c3e704a1 0x1764554480f91a2 0x195c3784acb8a22))) (q (q (w 0x2b3e2288064959b 0xc8a568c8171015 0xbea569c73907ca 0x8443254ad5865e) (w 0x192a56bc44f0e76 0x2b5c48c4ad9889e 0x2b6e48e892b124a 0x2032443c889110d)) (q (w 0x221c2f94add957e 0x2b8639f832295bf 0x24ac48c866715b5 0x2b8e227854095b7) (w 0x14fa572c7450ef5 0x10b42904ae78b8e 0x2bae3a2877c95d3 0x942576c74f0ed9))))) (q (q (q (q (w 0x74c0f281ed14ae 0x2bc6228853c95df 0x2bc2579c3af0efd 0x23b44184af58b8a) (w 0x2b163ca8ac495ef 0x237257cc6551489 0x205c4184afb91da 0x2bfe392830495fb)) (q (w 0xc42580c2bd04a1 0x14a2143c2870506 0x13f43044b03885a 0x2b5616b8ad4960b) (w 0x22da583c6830ee1 0x2c2e44d8b0991da 0x1f5a586c6970ee5 0x2bf41fb47bd8f7a))) (q (q (w 0x1f163e287dc8faf 0x11ec3fd887f10a9 0x83c19247dd847a 0x3ac1738304961f) (w 0x2c4e165840e9623 0xc2a58ac4510045 0xe2c3b74b1783ca 0x8f43e087fc9633)) (q (w 0x203447088cc8ffb 0x2c7628885229637 0xc8a58fc7390645 0x1d4c1284b2185d6) (w 0x17cc4418a809647 0x2c962cc85229107 0x2c9e23884a508e5 0x2032594c26304a1)))) (q (q (q (w 0x1a743b94b2b91c2 0x11442a04b2d8b36 0x2cc60748528965f 0x24a2599c42d0b2e) (w 0xc7a59ac9310cb2 0xf741284b378412 0x2bde57b88ea9673 0x18944944b3b87ee)) (q (w 0x2c562118b14967b 0x8d22fcc5f90edd 0x233a59fc1d303aa 0x2d0e41a8b4191a2) (w 0x2d1e1fb8b458e82 0x226a5a4c5bd15e1 0x1d2c3bf4b4b91da 0x1c8c3988324969b))) (q (q (w 0x2d463a88568969f 0x2b123fdc7fb0479 0x2c244754b538b16 0x1acc3c08acd1613) (w 0x2d5e2ae860296ab 0x8da5accb090ef9 0x1b825adc6670426 0x1e943874b5d899e)) (q (w 0x146c0a0856896bf 0xaf40f2823896c3 0x1a7c160871096c7 0xc4c3e1881896cb) (w 0x2b5419782d7101a 0x25644b2802296cf 0x2da62bb816292cb 0x75c4c1873f0649)))))) (q (q (q (q (q (w 0xb2c11b4b6b83aa 0x2bf41fa4b6d8cde 0x2dc640788e296df 0x1d8a5b9c8d111c5) (w 0x2dde17e8b7596e2 0x1cca5bcc5770ec5 0x165c581455b8ab6 0x2df62b5876296f7)) (q (w 0xc425bfc81711b9 0x20c41fa4b81875e 0xebc5b783109707 0x2afe55f88de970b) (w 0x1f1c4354b8787ea 0x18ca435c8210a6a 0x2dd417b4b898866 0x244a5c5c3750aee))) (q (q (w 0x68c4894b8d831e 0x11ec56088b0971f 0x1e1a5c9c6c31723 0x234440d4b958e9e) (w 0x1dfc188881b91e2 0x1fdc46487b4972f 0x9bc3564b99801e 0x8e25cdc62f0c66)) (q (w 0x2e76356826904de 0x2e7e1c1839504a1 0x2e863e188df0ec5 0xb5c17b4ba386de) (w 0x2e9e389861e974b 0x2ea609f85870ad1 0xc425d5c6a30c5d 0x2ebe1958bad85ae)))) (q (q (q (w 0xe161c2839904a1 0x35a3dfc7c10f7d 0x9ac12847c185ce 0xc9c183830507b6) (w 0xba43994bb185c6 0x21a644488689767 0x1d7a5dac2e904a1 0xebc5d74bb78e8a)) (q (w 0x2ee61d78b96975f 0x1d8a5ddc7510e65 0xf045cb4bbd8e8a 0x10425cbc7450b52) (w 0x1a144fb4bbf8792 0x1a1451f4bc193de 0x2f165c387629787 0xbe45e3cadd07e9))) (q (q (w 0x1314350848e9793 0x2f2e211870f0e12 0x1abc38782690e0d 0x1d5c1284bcd8e0e) (w 0x2f4655f8760979f 0x1d825e9c36b07f2 0x1b9c3b04bd58d1a 0x1f6e3e387da97af)) (q (w 0x1054209838d0795 0x29405d4bd9836a 0x1edc3da800e97b7 0xa54147840e8f6b) (w 0x1c3c25486ae8f6f 0x1ff445a4bdd8e12 0x2f8624e875e97bf 0xc0a5f1c2a107ed))))) (q (q (q (q (w 0x1f1c4104be585c6 0x2f9e1988b809043 0x8f23e3c7c71029 0x1a0c3af48159732) (w 0x2fa60f98be49733 0xc423fbc7f70479 0xe8c3c84beb8e32 0x2fbe389861c97db)) (q (w 0x942428c85108f5 0xe041284bf186f6 0x2afc3b243818726 0x22f645f88bc957f) (w 0x1d542e9813f0ad1 0x2fd6135830497e7 0x1f5e1d787d717cd 0xc5a5fbc6a50c61))) (q (q (w 0x1c5c3bf4bf981fe 0x1ec43d7800e97f7 0x1ec61e08bf88f5f 0x2fe6150835b0819) (w 0x1e225e7c681179d 0x1c5c3bd4bfd8e9e 0x406080895e97ff 0x2f7a600c2730735)) (q (w 0x1dfc14486c30752 0x15ac2914bdf8ef6 0x18ca602c0d91807 0x1d0c5f64c07887a) (w 0x302609d817297db 0x1d8a605c0870171 0x237c606c2f90e2e 0x14a23e1c7c3101a)))) (q (q (q (w 0xbac399480d887a 0x4ec06b48df8a2a 0x14541758c0f81d2 0x304e1ef87909823) (w 0x303647388131819 0x1d7a60acbc705ed 0x144429f4c178d0a 0x1a341b987609833)) (q (w 0x11ec560887a9837 0xe761a8839c9583 0x2fc2609c7571825 0x9ac1cf4bf1870e) (w 0x307e56882f8983b 0x18c2610c5c70c01 0x1492611c633095a 0x69c1fc4c258a22))) (q (q (w 0x14643994c2786de 0x23b6476888e9853 0x30ae2da83b50efd 0x30b638784a90e11) (w 0x4925accb590ddd 0x2fc2617c01f0036 0x30c620984110572 0x104420a82c30799)) (q (w 0x30d6359877a9867 0x30de09b81390fb9 0x188c475c8ed11d5 0x30e646888f091db) (w 0x30ee11f824307d1 0x30f600980110249 0x1044149826505a1 0x2dcc4494c3f8826))))))) (q (q (q (q (q (q (w 0x14ea621c7611883 0x16f429d4c458b86 0x14642a04c478a2e 0x312e39f81191893) (w 0x1cfc1e985c50f15 0xe2c5378bf0989b 0xdf41c68250989f 0x314e2e6878a98a3)) (q (w 0x1d8444dcafb1135 0x2bee30686850c82 0xc0a41fc8db107d 0x315612182e503f2) (w 0x315e03080630649 0x1f7262cc4cf0dbd 0x22ea62dc6bd0d7e 0x190444f86ef11a2))) (q (q (w 0x22ee30686b30d0a 0x14d262ec5b51501 0xaec2094c5f8e36 0x10541e78c5098c3) (w 0x31445df4c638826 0x318c16282bb04a2 0x3196389863e977f 0x163c633c4f50c11)) (q (w 0x224e468889298d3 0x58244bc889112d 0x30e444f4c6b8272 0x105416283ca9873) (w 0x22fc4504c6d8822 0x31be2e386069143 0x31c627985c30c0d 0x2252639c6850ec1)))) (q (q (q (w 0x15ac2944895917e 0xc141a68c1c98eb 0xa3c2094c1d860e 0xf3c162825098ef) (w 0x31e620884150792 0x233a63dc2170641 0x2dce3b188cf96e6 0x31f6306843f0c85)) (q (w 0x31fe3d1858b0edd 0xd62640c3c904a1 0xf4c190413d827a 0x10a43114c838e72) (w 0xd401b830a990b 0x31363ce8c4c990f 0xa5418e805f0435 0x322e34b876c9913))) (q (q (w 0x2ca2646c76d14dd 0x16c3254b298522 0x32463978306991f 0x1822649c73b0c9d) (w 0x13f43874c958952 0x1efc0074c978cd2 0x58c03e8c368f7f 0x191a64cc19502c2)) (q (w 0x16f429e4c9b8e6a 0xf3c63b8320993b 0x327e10c832498ef 0xfa2650c0950175) (w 0xed45574ca3869a 0x2ce61f18b38994b 0xc82653c249073d 0xa541924ca98532))))) (q (q (q (q (w 0x94414ac2e3064e 0x1902655c71f0ea6 0x1cf463d4cad8c1a 0x32be39e832698f7) (w 0x328e19382951945 0xc1a658c45308e5 0x17145544bf597ea 0x32d635986ee9967)) (q (w 0xc9a41cc83b1071 0x18343214cb79672 0xa545d88ca29973 0x32da651c2e3060a) (w 0x1ce41934cb78e72 0x26426c4cbb87a6 0x32f65e787888133 0xc1c292843303f1))) (q (q (w 0x13f43318472997f 0x225e44b87d89983 0x49e0948019024d 0x4a60dd83cb0825) (w 0x148a44fc8d1113d 0xdfc12848d18b16 0x9241d04cc3871e 0x1cac3c44cc5847e)) (q (w 0x3326358864e998f 0x15023f1c83b0fc5 0x114c6604ccb887e 0x333e3a28c2a999b) (w 0x33464fc836f127d 0x1e3c3c586cd179d 0x33561d1878a99a7 0x335e38b87430626)))) (q (q (q (w 0x336666783b51675 0x1b146098ac919a5 0xb1420a4ac98e6a 0xf7c3c54cdb870e) (w 0x1e3a66ecbcf04a2 0x29fa3c6c78d0e3e 0x754644478f8b6a 0x8760ea821c9913)) (q (w 0x1d62176c1d705d9 0x19f437047598d02 0x1b6633e86d88dc3 0x1b7222dc42308b5) (w 0x19f436d46dd8cfa 0x184e21386128db7 0x88210dc1d50435 0x75410f422183aa))) (q (q (w 0x1b7e33e86de843f 0x1ab2355c67b0d55 0x19ec35746ad8cf6 0x7e60e981f88d5f) (w 0x7ea0fbc1d303ed 0x74c0fe41fb83a6 0x2d7633e8b5c83fb 0x3162594c1d31651)) (q (w 0x19cc34a4c598cfa 0x1a4e33986928d2b 0x81a102c1cd0409 0x73c1704207839a) (w 0x143e20e850e85c3 0x782223c41b088d 0x106421541e18396 0x1b0e33a86c28857)))))) (q (q (q (q (q (w 0x78a307c6770c1d 0x1c45ad41e38396 0x2f2e1228bca96b7 0x31525cec67b1739) (w 0x194c45d4c55849a 0x1f5e19887d69177 0x2ec262dc67518b5 0x194c57d4bb1852a)) (q (w 0x25e00e809695f7 0x3a548c1cb1521 0x1ecc00747bb8f76 0x3e3dc800e8f67) (w 0x8f23dcc7f30479 0x1fe411e47f38fea 0xa363ff828c847b 0xd2a170c80905c1))) (q (q (w 0x209c1a547f5904a 0x1fe6426847a8697 0x11ea3ffc84f08f5 0x215423d480990a6) (w 0x11ee42b847a904b 0x128a413c8590945 0x218c28744a390b6 0x143e432850e909b)) (q (w 0x155a427c86d0aad 0x2234307455790de 0x183e445860e90a7 0x1c7242ac8c30e39) (w 0x231438e4857918e 0x1fd647087f48e3b 0x213a413c8e1104d 0x238442a484f91c2)))) (q (q (q (w 0x1f3e45f87ce90ab 0x1f62146c8bf0519 0x22243f047d99112 0x155e44485568fc3) (w 0x1f423efc83b0fbd 0x20ec1a547d19076 0x1fae46c87ea8697 0x1fe23dcc8d90f71)) (q (w 0x236c3d947f991b2 0x1fce46d87f28f67 0x183a3ffc8db0ffd 0x23243f3460f91b6) (w 0x1fbe46487ee8fcf 0xb8241dc8c9108d 0x232442642e19192 0x213645988aa908f))) (q (q (w 0x8f2007c8b3001d 0x22cc404423d9166 0x1f3643f87cc9013 0x2122420c87f1081) (w 0x21fc43b484990fe 0x1eee43f87ba90b3 0x201a412c87f1049 0x289c0114807905e)) (q (w 0x12162428022905f 0x8a212c4250045 0x262401144218842 0x218e512802290b7) (w 0x8a20bc4170045 0x109c01144238846 0x11fe23f8022884f 0x8a245c48b0045))))) (q (q (q (q (w 0x287401148659372 0x21be4ff802290db 0x8a43bca2f0045 0x28ac011487f9466) (w 0x222e50a80229113 0x8a446c9e90045 0x248c01148ab9442 0x22fe50c80229167)) (q (w 0x8a461c9d10045 0x251401148c5920e 0x86010848e8047 0x123a463c98d091d) (w 0x742474017802e 0x123e4d188c6803b 0x184a417c9a3105d 0x72442d461383b2))) (q (q (w 0x218e4d0886290b7 0x109a20bc98b082d 0x744429442783b2 0x183e0e8860e90a7) (w 0x21b2432c97b10c9 0x261c437486d9332 0x21de4d5887690df 0x222243fc9af10fd)) (q (w 0x26444454889934e 0x22364c1888c9117 0x22ca455c99d1155 0x265445f48b3922e) (w 0x230e4bf88c2917f 0x8a462c9011189 0x4404b40239276 0x7400b8424812f)))) (q (q (q (w 0x145454b86cb118f 0x1d9434186349193 0x14a4292856b0e5a 0x236e5a283f891b3) (w 0x1a7446485c9118d 0x2a8428a85130cf6 0x2d1a463c58b0a46 0x10d421248c9876a)) (q (w 0x162c29185290a2a 0xda41b5895291c3 0xb6c16c88149203 0x19a42198474902b) (w 0x10dc23a490789fa 0xc4a491c66909fa 0x192a4a2c3ad021a 0x263610889898e7a))) (q (q (w 0xcbc47b88210625 0x43416b83c118ba 0x16fc2e4801c9373 0x27a6139876e93a3) (w 0x12b439489ff8d56 0x2a842918529142b 0x5643af4a198b16 0x1f8c546817f18e6)) (q (w 0xf0462e88f711de 0x56634287450b6a 0x28761e0832f1549 0x1d5c5fa839f0609) (w 0x2c6c17c47578e56 0x288619782d70e82 0x28960f682e7060d 0xfd2513cb39163d)))))))) (q (q (q (q (q (q (q (w 0xda446d4a2b9686 0x28ac3a04a2f8672 0x11ca519c3b51457 0x272a58dc4fd0cde) (w 0x1c225a1c3330672 0x276266fc6650d8a 0x27ea670c9df0d66 0x2d1a671c3b5075a)) (q (w 0x2d1453d4b47855a 0x7ac1834ce58666 0x275a674c2e319cf 0x29da675c9df0cb2) (w 0x27da676ca5d0cb2 0x298a677c9ef0cb2 0x24f2678c6550cb2 0x1092679c36b06de))) (q (q (w 0x1daa5a7cb4f041e 0x13cc2ff49ff93fe 0x12b44ff4cf58b92 0x2a9c3a78cf78a42) (w 0x307c5524cf98b16 0xeb41958aa585ae 0x33ee1088646983f 0xb0c6404cfd8d8a)) (q (w 0xb0e20a84110572 0xae4640c3cf0825 0x1df267fc2c31986 0x1d0c3278d018d62) (w 0x1041814d038e4e 0x315662a82e51a0b 0x1d7a683c83d0855 0x2244546861f0e26)))) (q (q (q (w 0x12c413786aa9a13 0x1c943b6876f0606 0x9a45914d0b8e3e 0x1e2a591c7730ede) (w 0x9bc0fc4d0d8e9e 0x1cac18183050082 0xc12687c7730ede 0x1ed262ac2e518aa)) (q (w 0x2e9c3be4d1181f6 0x345639485409a27 0x1dba09ec2e50279 0x145c5d44d178e86) (w 0x35a5d4c7510ba2 0xb9c68cc519022e 0xc4a68dc0e70276 0x347607d82df85be))) (q (q (w 0x347e39b85d91a19 0x23a690c7530edd 0x47c29f44af895e 0xf042d487809a47) (w 0x3ac07984169a4b 0x34a6226846c9a4f 0x2a22695c0f10a45 0x16545744d2d8892)) (q (w 0x34c607985229a5f 0x5c00e802110dd 0x34d638b83109a67 0x29cc00b801d10fd) (w 0x21403980bc9a6f 0x32860378ca0810b 0x183469cc6b30c7d 0x34f61dd877e9a77))))) (q (q (q (q (w 0x72c0e8861f132d 0x40e0818d109a7f 0x21fa688c44f1299 0x3fc1894d418242) (w 0x2bc608e8af09a87 0x351647b87e302fd 0x28b46a3c6850c39 0x352620c841f1436)) (q (w 0x19cc33c876114d9 0x35363a28c729a97 0x2cba6a7c0d90a45 0x1d243b14b2f823a) (w 0x1e426a9c3651aa3 0x19c0994d558e6e 0x9f413f877c9aaf 0x356e22b801c9ab3))) (q (q (w 0x9f413d8d351ab1 0x13ac3fc885c9a6b 0x1cec227853a89d7 0x10ac3df884290bb) (w 0xc126aec419005e 0x1e4c5ca4d5f85c6 0x358e1f28d0c9ac3 0x334a33bc6770c3d)) (q (w 0x1e6c1e9840f070e 0x14602886429acb 0x359e13f827b1959 0x357a6b4c89511a5) (w 0x13c0284d6b8716 0x35b6249842a80a3 0x18726b7c6c50e1d 0xe2c5f24d718c1a)))) (q (q (q (w 0x35d61e9840e9ae7 0x35de24d84a10c4d 0x35e633c86750ef5 0x35ee1d4874d0efd) (w 0x1426bec44f0c89 0x14442934d7f8c1a 0x19de33986769b03 0x360e34882570ec1)) (q (w 0x34aa6c2c3a907e9 0x2fbc3b04d878a22 0x362e02284209b13 0x36361af83a707e9) (w 0x360e3488ba71b05 0x21b26c7c69f03f1 0x364600b8021003a 0xc9a6c9c51115c5))) (q (q (w 0x3cc43b4d958e7e 0xe2c4d58c4e9b2f 0x36661d1877e989f 0xca26c5c1d31b15) (w 0x167c29e4d9b823e 0x34ce5058d329b3b 0x2aa6cec43f1b39 0xec41fb40938126)) (q (w 0x367e3a6877c8157 0x16726d0c0ff0629 0x108a6d1c5250956 0x22b43494da58042) (w 0x22d436148ad904a 0x36a626d84729b4f 0x36126d5c3cd0f11 0x85c3234d8586be)))))) (q (q (q (q (q (w 0xb146694dad8d92 0x1e6c39c83d31aca 0x5c00e888a9acb 0x103a6d7ca3d0042) (w 0xf442074db1879e 0xf1e41683c69b67 0xb9c0758bf5197d 0x4842a0482d9566)) (q (w 0x11b265fc73f08a2 0x1f726dac4f7085a 0x2bdc3c04db79af6 0x30e43c04db987ee) (w 0xc4c38b8af29b77 0x334a6dec8171556 0x32f26dfc79b079a 0x1e6c16282bb079a))) (q (q (w 0xe240788d5e997b 0x370e555877e9b83 0x124c3af8c410c39 0xee41894dc58d1e) (w 0x198c3628c2c9b8f 0x37263cd86c5197a 0x11ca6e5c51110b9 0x373e3318dcd889e)) (q (w 0xebc5c3cb871779 0x374e3a9876c9ba3 0x48a6eac6c90c99 0x375e29f853b00c2) (w 0x19126ecc01d1b15 0x334a6edc7870e4e 0xdbc5e24cd387ce 0x2f441fa4bc58aee)))) (q (q (q (w 0x16942d0882497a3 0x16942d088509bbb 0x1b1c225864c8b43 0x29cc0108d369bbf) (w 0x28c42ec89629a6f 0xb1415d82509bc3 0x1a043c38a729bc7 0x75c0e983029bcb)) (q (w 0x379633e8de49bcf 0x37a607880f30045 0x36926f5c3890615 0x22226d2c44908a2) (w 0x37b65358021003a 0x37be41888170625 0x108a6f8c4930c39 0x14445594df381d6))) (q (q (w 0x37de21884749beb 0xdb43468abf07f1 0x37e6227853c957f 0x37ee22485d70a75) (w 0x37a26fec06f08e5 0x2eec2474de981d6 0x2eee213842303ae 0x11ca6dec3af1b79)) (q (w 0x184a6ffc06f0a02 0xe423546138cfe 0x3ac2924e0188e6 0x341668283049c07) (w 0x114422e8e030845 0x1b7222ecdf50a22 0x15c2364e058536 0x1144090853c9c0f))))) (q (q (q (q (w 0x382e28c84249c13 0x2f32706c4db0be5 0x16545534e0f8d96 0xe041824e118d3a) (w 0x2540594e1381e2 0x385607f89668167 0x1db46828d8f0605 0x1b7a6c7c71f0e4a)) (q (w 0xa8c0554e178992 0x38666b383f68157 0x386e07f83ad0625 0xc4270ec053088d) (w 0xc5270fc3ab0402 0x1eec0818e218406 0x18fa711c7fb0fee 0xc8225dc4bb096e))) (q (q (w 0x173c29d4e258412 0x38a612f81e09c4f 0xc5a67ec66519f9 0x1d82715c0ff075a) (w 0x5c2114e2d86d6 0x14942c4857d018a 0x7e2717c0610a42 0x13b43034e318866)) (q (w 0x23ba71ac5cb1c67 0x4340ac4e3790aa 0x38e6266845a82b3 0x2d66342874516b1) (w 0x2ff271dc58b0ee5 0x17dc2fc4e3d8e72 0x38fe3cf876a8bf3 0x1daa720c58b0a51)))) (q (q (q (w 0x378c6404e438d2e 0x391663c837f1986 0x362264fc73d193d 0x1b1465e4e478d0a) (w 0xd6c5be4cbd8e6a 0x323e02c8c8e9c93 0x301a725c6990e21 0x33243c04e4d806e)) (q (w 0x393e2a389ba9993 0x391a547ca8f0be5 0x144465f4e4786d6 0x394e341861c9ca3) (w 0x23ba72ac215063d 0xdd453f87451742 0x127c0b14ba18aee 0x395e3cb8bfc893f))) (q (q (w 0x1bca722c7a11c89 0x1acc3c04e5989ca 0x336c1e684109cb7 0x342e6c78d0a9cbb) (w 0x18b6022862d03f1 0x38c26c7cc410ec9 0x2fd40fc4e31886a 0x195c4e24e5f860e)) (q (w 0x2a4c1904e619382 0x398e30886309527 0x1502654c29b1951 0x38c42944e658a22) (w 0x3cc07588649c63 0x1b4c6638c829ccf 0x17c10f4cc7842e 0xe442cc8abc9cd3))))))) (q (q (q (q (q (q (w 0x39b6134840e9cd7 0x1bb26a3c60d1a8d 0x2c263598c351612 0x1482737c54b1231) (w 0x4844324e718866 0x26ec6ca81191bea 0xcd44d983cf0a92 0x25ec4e18bf11232)) (q (w 0x39d619a89b29ce7 0xc7c73bc28f043d 0x39d673a89189cf3 0x26ea73dc4fd0e21) (w 0x357c73385491ca2 0x399e73989191cea 0x2462739cc390ef9 0x399e73389b10676))) (q (q (w 0x399267fc1c319fd 0xcf44da4e758242 0x187a4dac9191cce 0x150a733c60d0ca6) (w 0x162400e84ed1c0e 0x39f6228857d0a3e 0xc4273fc4fd0c0d 0x2ca2740c1cd039e)) (q (w 0x3a0e20a841106aa 0x1482742c8171195 0x69c6e84e87886a 0xc141738d8a9d13) (w 0x2f5c3be4e8b8616 0x3a36366878c97af 0x15742b28d270a45 0x31c02180f49d1f)))) (q (q (q (w 0x15942918e918a42 0x10d42944e938aba 0x50420b8e9581de 0x3a3e2ae8e8f1d26) (w 0x335c1ec80ff12c5 0x1d1451887370f16 0x3a5e2a58a169d27 0x187274cc54b1241)) (q (w 0x1e7c5614e9b9ad2 0x1d0274ec55d0ac6 0x106432c8e9b9d36 0x13fc3004e9f883e) (w 0x39c450d4ea1837e 0x3a963428e9e9d47 0x1d141d787c91705 0x17fc0c887991462))) (q (q (w 0xb5c20f841d0c02 0x10d47174b8386d6 0x288c4c5853f0a76 0x3aa622586449d4f) (w 0x1e1a755c7350da2 0x1802756c7350d8a 0x35f2757c5c309da 0x88c3234eb18e76)) (q (w 0x3ad62e4878c9d67 0x5c20b4eb78d96 0x7ac4db4eb98042 0x3af61b78bbc9d77) (w 0x53a75fc4330a49 0x188a760c3510712 0x1cec2a04ec39ad2 0x3b1e46687409d8b))))) (q (q (q (q (w 0x7da764c74510aa 0x10cc46c4ecb84de 0x3b361c8877291b3 0x1dba571c73b15c5) (w 0x3a0c1854ecf8722 0x53415a81289d07 0xd441c4838717e2 0x3a0e511898b1d06)) (q (w 0xc2c17381eb082d 0xe2c1854ed1860a 0x3aee75d84169da7 0xe2c75d80d30609) (w 0x7b44db4ed39da6 0x1e947528a289dab 0x7041a8814c9daf 0x3b5c74183050376))) (q (q (w 0x26dc50d83351d2e 0x37d450940d381a6 0x34c75d414d8a92 0x279c74789211daa) (w 0xc2a069ced3145a 0x16240104e839d82 0x284c75dc5430a46 0x3342a58549142e)) (q (w 0x3a0e5118e8301aa 0x152475f85111425 0x3a3c0698e829d83 0x53420b40d39242) (w 0x34e49080d3018e 0x1dbc741c58b1d2d 0x3b563d18e969da7 0x62c0914ed39da6)))) (q (q (q (w 0x287c6e58ae3019a 0x28b276cc5110caa 0x28841ad83751da6 0xb5c42a874301be) (w 0xcd43a088cd083a 0x16643b84ed3883e 0x3a4c2e28e969db7 0x1d145148a310f36)) (q (w 0x284c76d8a2d1a92 0x1d0c46b88210a92 0x1064448861d0d06 0x1d0446688551436) (w 0x3a4e20e841f066a 0x1b343cd87371b55 0x35243a28a291462 0xe441c68c51145a))) (q (q (w 0x1d0c76989431d26 0x1d04466889110aa 0x262c2a48a131db2 0xcd420f841d1446) (w 0x273c4f382d71242 0x1db26a4ca1b01a6 0x36ae352874f071e 0x3a4e0a780c71d81)) (q (w 0x3a4a769c76f06a2 0x3a0c7694e938ea6 0x105a741ced51d26 0x3a4e76080c701de) (w 0x34b47534e839d06 0x285c06380f50b8a 0x28c42a58ebf0e6e 0xbe440587c90e8a)))))) (q (q (q (q (q (w 0x3a4c4a180df06ea 0x284c2888e83145a 0x273c16b8d490a92 0x3a3c20f841d01a6) (w 0x34e4f38921066a 0x5842b58e911d7d 0xbe428888130f8a 0x4d417782d701be)) (q (w 0x69c2a48a13066a 0x204e4a1836f1242 0x204c4e78d271d81 0x24844fe8e931242) (w 0x1bec37b82309027 0xc5466b879103fe 0x1cdc55480f70312 0x258c0ed8a311bc2))) (q (q (w 0xbdc3a18745136e 0x20843e388551c36 0x3b643a088d7119a 0x273c16b836b0a22) (w 0x1524509841f083a 0x204c50d8ea51452 0x248419a80d313fa 0x53449040d393ce)) (q (w 0x3aea0a6ca2d01a6 0x3542a48a131446 0x53420b8e97019a 0x34c69389211d1e) (w 0x232c3a040d3945a 0x18fc0c4cb4b029b 0x1cec50f86570d66 0x284c2e3853f1027)))) (q (q (q (w 0xcd420f841b0a92 0x37862a48a129a93 0x2e22741cec30e81 0x10cc31b4e8f8c22) (w 0x152c4688a169d23 0x34c49080c701aa 0x14442c58e8681ab 0x24842a48a131d27)) (q (w 0x2b9e07b8ae69d4f 0x35420b8ea701a5 0x2262069c9211d2e 0x189417d80d58f8e) (w 0x3aee22485409d4f 0x3fc761c32d0625 0x12ac2924ed385ae 0x368c2914ed58a46))) (q (q (w 0x37be6f783f49b47 0x2bca76cc6b10c7d 0x1d0c66a4edd8e8a 0x30e661c863e99ab) (w 0x107c20d86b3152a 0x106c08285349dbf 0xf047694ee1883a 0x284c2e389631dc7)) (q (w 0x215c43488211dc2 0x107c20e82d70e3a 0x14fa38ec59f0e8a 0x1aaa770c53b00c2) (w 0x115c29e4ee5895a 0x52c00e8ee7823a 0x3ba600c85930b1e 0x3bae1d681a307ed))))) (q (q (q (q (w 0xeb40bf87e1103d 0x3bb619880ff1c36 0x1bb2777c05f0a81 0x11ca543c61d150e) (w 0x6dc3014e179c2e 0x1e1c702878a9de3 0x3bce219862e9c0b 0xbe277ac0d905f1)) (q (w 0x14446974ef786d2 0x1d4c2b3814e9df3 0x3bf627784749df7 0x3bfe2b2855d0a45) (w 0x180a780c5491241 0x12a46ad4f038376 0x171c08e86050a8a 0x1ca43a9856702a2))) (q (q (w 0x1dcc3b780190e3e 0x288c2c981c10722 0x171c0a545678f46 0x1e8c7814d5b8ac6) (w 0x5241a8876e9e07 0x356c77d87a31e06 0x15747744f038032 0x159c6ad8f031dd3)) (q (w 0x3ba22b3c0191446 0x286a774c0191ab6 0x7451486a31d3e 0x1dc422b879f0d06) (w 0x4741a8853d0ede 0x356c77d814b029e 0x115e5118ee90032 0x1c5c45288211c35)))) (q (q (q (w 0x195c3598edf0c7e 0x1cec5188a29143e 0xeb47708ac51d3a 0x106c1a8814712c6) (w 0x3ba400c8d5b083e 0x27f422b85651446 0x51e49083350ace 0x28c474e8d491451)) (q (w 0xcd422b85651966 0x51c0a4811d1242 0x204c77041478032 0x1e7c5188a290a22) (w 0x285c20f841b0f2a 0x3b8222bc3351426 0x1dba409c71f0e52 0x115c2c9860302ce))) (q (q (w 0x284c0a389211026 0x34c74c8a171e02 0x23d4579414793ce 0x5fc77687e10e2e) (w 0x28c407f819d075a 0x167c2e385c512c6 0x24842b389fd028e 0x285c4f380d3026a)) (q (w 0x51e7808a131d32 0x1d022b3cc950ee5 0x36475f47e18666 0x32560d383f495e7) (w 0xdbc30081651285 0x19545148a3309fa 0x258c50d819d1d4a 0x287c77f8af11ce2))))))))) (q (q (q (q (q (q (q (q (w 0x3b8439b873b1462 0x157449085491426 0x28b419985650ac6 0xdac5b78ed29a93) (w 0x6742c68d87139e 0x2dbe4b1814b075a 0x2dbc74ec5c715e1 0x152450983330032)) (q (w 0x51c6a48a2d1242 0x279c0698e99142e 0x352616b82f896df 0x27425abc56316ad) (w 0x1e74542860309ea 0x2d5c76b8ea2950b 0x52c2888b578aba 0x248419a8019024e))) (q (q (w 0x3a6450b8b6f13fa 0x279c0698147145a 0x62c5788de09d47 0x62e06989211d46) (w 0x3a9476b8ac31451 0x356c2ae8e711436 0x6ec093814b0a22 0x248419a80190316)) (q (w 0x51c5168b6f13fa 0x279c0698e99142e 0x3a8e5a48de08317 0x15245098d5b15e1) (w 0x640c58ea30296 0x34c74c8a171242 0x356e74e8de08317 0x1c742c88d87139d)))) (q (q (q (w 0x150c29e8a31003a 0x1524509845115ea 0x16464908a231d46 0x28c438e84f50c01) (w 0x3abc54289cf003a 0x704511858d1b0e 0x15945ab471d945a 0x248419a81270e3a)) (q (w 0x27f40c585910382 0x285c0a38a2d16de 0x356c06989e71d32 0x34c74c8a171242) (w 0x51e0ce83f481a7 0x1444738418b875a 0x16462a48a130acb 0x7238ec4330a51))) (q (q (w 0x26da542c5431692 0x114454280571636 0x148c2908d27085a 0x24842a48a130a22) (w 0x14542914a859446 0x2d2619a892095eb 0x134c5abc01d1d71 0x288c388870f0962)) (q (w 0x1a5c6e94b6f8ab2 0x2dbe5b786069ab7 0x2e8a5abca2316ad 0x28c446689fd0e8a) (w 0x31c469687410f4a 0x3c045094ba38a22 0x2d5c4a18ba31ba7 0x15f42c68589145a))))) (q (q (q (q (w 0x2dba5d1c56b0b16 0x374a5b7c7a50596 0x1b1c5e685f51b96 0x2e8c74cc655143e) (w 0x2d5c5b789fd0666 0x19bc2c5857d0b12 0x2dbe50d8a2309fa 0x1b2c1b78dd11461)) (q (w 0x28b45e68b571286 0x162c2be858d0b12 0x3b425d1c56b1446 0x2c6c23580710a3e) (w 0x27f436784cf17e2 0x16245d18bcd16ae 0x262c337858b0afa 0x17f42fd81911446))) (q (q (w 0x2a144db8b6f1692 0x3b0449045fd93ce 0x10cc235805b1a4e 0x17f433484fd120e) (w 0x26de33689b68bfb 0x1482542c5151d7d 0x349c6f085111cfa 0x26dc5cd4b6f9446)) (q (w 0x3afc72085890e5a 0x24842198b6f0a52 0x18024dbc5fd1446 0x14446e94ba38b96) (w 0x28b45a48ea49bc3 0x286c5148de111a2 0x37862de8b509693 0x372c5188d3b143d)))) (q (q (q (w 0x378400e85c31a5a 0x284c51688cb1696 0x14742a48ea50e82 0xcd45b7842d0a3e) (w 0x106c5a48d271242 0x19644f380d31446 0x17f451489b71436 0x17f61d783f28a3b)) (q (w 0x23624dbcb2b05f1 0x1f1c54682f703b6 0x1d0406c88d7119a 0x250c1ba82d71442) (w 0xcbc7528a1b0b1a 0x11aa46cc58b145a 0x195c50f84330896 0x3a9450d88d90ca2))) (q (q (w 0x2d5c2c58a2d065e 0x374a46cc5890afa 0x3a6450d4b498892 0x288c5a4846b0866) (w 0x16242be8b570b16 0x10747644b498ca2 0x215440c4b6f883e 0x1e1c07b83130e86)) (q (w 0x1e3439b8cb30746 0x107c20e85110b86 0x28c43cc86cb1ba6 0x23645148b4916de) (w 0x15f42c48a2d16ae 0x236619782d70b16 0x129c2be84ed16ad 0x115c51648d991b2)))))) (q (q (q (q (q (w 0x286c20b865516de 0x148c7438591018a 0x372c6968a1f1462 0x152450985110a86) (w 0xb5c2f285ff1242 0x273c46c84ed065e 0x4344358a1c882f 0x170c4b18a311426)) (q (w 0x105c2cf85cb0b92 0x105e4e7841d0836 0x10743a28e371501 0x3be45164457883e) (w 0x258c5188b5708ae 0x284c2e385c50b7a 0x273c16b859f1e02 0x115e4f3851d082e))) (q (q (w 0x2d42435c7290ed5 0x284a4b1cb570a26 0x248424585491026 0xbe41ba894301d2) (w 0x3a1c3e480d91016 0x144c2b487430a46 0x250e20f841d1316 0x2e0c2ff8ed713f9)) (q (w 0xcbc7528a2909f6 0x286c2c8892093fb 0x115c4a18b5713fa 0xb5c19788d9082e) (w 0x34c4f3851d139e 0x3c0477c8a128b23 0x115c2c88a2d12c6 0x273c46c80d3082e)))) (q (q (q (w 0x1932069c9e70a3a 0x2f5220bc73b089e 0xebc189445786da 0x16461b582f68a3b) (w 0x1c3a46cc0f70625 0x1324384494389de 0x166429049638e22 0x34e0698e9693cf)) (q (w 0x13bc334843308d5 0x1b3c38449fd8892 0x2d2622584729437 0x24825a8c4c708d9) (w 0x84c11a40d381a6 0x2e0e1d1832896af 0x18ba5eac5170a7d 0x3b2c3174d278e5a))) (q (q (w 0x11d26e9c72d0c66 0x84411a4de189fa 0x39f62c48b029c6f 0x148274bc1ff0c85) (w 0x1e545534e998b16 0xc92752c58b1d47 0x35a43a04eb98422 0x3b2624085de9d83)) (q (w 0x2bb2765c59f0c01 0xb8c1834e6d9cda 0x3b5e2e287869da3 0x106e20f841b1a71) (w 0x50628d814101ad 0x8d269cc1ed1da1 0x1cc2364edf80e2 0x11f42798e0e9dd3))))) (q (q (q (q (w 0xf7c09e4e0f8f32 0x14fc22c8e0a827b 0x1b7a705c73b0a7a 0xb941814eed8526) (w 0xad45804efb83da 0x3c0639e83209603 0x11d4267805b08b5 0x1cd43224f0388d6)) (q (w 0x12842a7847a9e0b 0x364e39d8d929e0f 0x19325d9c73d1765 0x1f72784c6c50e6a) (w 0x812785c3b9077e 0x3c3631f8643050a 0x262787c6111319 0x6bc5c7409989e2))) (q (q (w 0x7401088b2971f 0x1f02788c92f002e 0x53a3e0c51501d6 0x1e54629414f86aa) (w 0x72789c7290e46 0x38f278ac4ed09ea 0xd341284e3d9672 0x3c5e3b7876b04e6)) (q (w 0x37b653580171bd9 0xce01e8033045d 0xf60208035045d 0x389a40ac81505f1) (w 0x2de2713c7370a2e 0x3c3a5bcc74506ea 0xe443b64f0f8cc2 0x16245744f198e4e)))) (q (q (q (w 0x1d9278ec72d1e37 0x2cac1b982f704be 0x1cac63b4f1f951a 0x3c86173885a98ef) (w 0x16460e581cf0b21 0x2f1e4be836b178e 0x3c8e18280c510b5 0x255a792c265045d)) (q (w 0xf3c7124f27823e 0x3cae33789789e53 0x266c796c6b30c81 0x734334865f134a) (w 0x216a797c65103a2 0x11746fa8c4b1cea 0x7242a4898f0e7e 0x3cc673445d922a))) (q (q (w 0x2c3e0908b0e99cf 0x263c798c5491229 0xdbc0cb8a2a9e67 0x3c8e6828f229e6b) (w 0x216a79bc54b1229 0x83c0758f3999ce 0x8d279dc2e3064a 0x263a79ec1eb006a)) (q (w 0x216c0908f3f8a92 0x245422e831d1e7a 0x17c79c4f3d818a 0x3cec0628f3d0642) (w 0x1cfc79f4f3b85c6 0x49279dc9151e76 0x8c279ec20f019a 0x464148885b03d6))))))) (q (q (q (q (q (q (w 0x117410482950642 0x1176171873f161e 0x1cfc58781191e71 0x3ce6798898f05c6) (w 0x942673c2e319cd 0x146406b835517ea 0x3ce41938ce710b6 0x263c39f8b0f08ba)) (q (w 0xb8c4cf81c91e62 0x65c1fa43559e76 0x3ce6075885a88bb 0x265a1aac35512f1) (w 0x17146864f3b8c46 0x3a044d683a30e6e 0xccc0e781cd1702 0x53640b814c9e83))) (q (q (w 0x216a7a1c731060d 0x3d1600b801d0042 0x2e027a3c59f1b95 0x7340e78335029a) (w 0x18440f68b889e93 0x195c32c899b132e 0x26b44bc8f490ca2 0x1e8c3ca89a5130a)) (q (w 0x24541aa89810f3e 0xc54082898e9e93 0xcd40e781cd1e82 0x216c0388ccc9e83) (w 0x3ac4bc899b134a 0x265c46886550cb2 0x162c2b285111bea 0x3a6279fc9151e7e)))) (q (q (q (w 0x15942888997190a 0x162c79f8549131e 0x72c7a088191122 0x260448a8f4903a2) (w 0x36844ab4f4186aa 0x22642ff85cb1042 0x216c3108f15003a 0x34bc0758429132e)) (q (w 0x2ad44688e991ce2 0x2c6434187290ea2 0x73c0e6858b1c76 0x3d240e881cb133e) (w 0xd544c08915066a 0x3cfc7a089850716 0x3cfe2888ebe8c43 0x3a044ab83a31a3d))) (q (q (w 0x347e0e781cd1b42 0x3d06362873517f9 0x2e027a4cf371325 0x3d2e0e781cd0666) (w 0x26b40828d1f131d 0x73c0e68be7062a 0x18863108f489a3f 0x35f27a6c35b0ee1)) (q (w 0x7941184d7d8c22 0x3d4632a89969e9f 0x1df26ddcdbb0c81 0x7347964f539036) (w 0x2b2c4c74f2d83a2 0x152c4c94acb9e62 0x3dc56589569eab 0x3d2c18a8e2b135a))))) (q (q (q (q (w 0x73c0e688d71042 0x24541aa89810666 0x26b43a28bb89597 0x73c0e6859f0b8a) (w 0x260419986211352 0x2ee6798898f06aa 0x241c75f80711e71 0x19544bc89a5132e)) (q (w 0x2ee46e5899b0cae 0x152c4c985111bea 0xccc48a8acb0e82 0x3cc44c783551302) (w 0x2ee633389789597 0x2fc41818c871e41 0x8c411c8213041a 0x2b2c4c2899f0392))) (q (q (w 0x37561068dd49c57 0xd544c08f531d01 0x3a0631089a90e8a 0x10344ab81bb1ea9) (w 0x26b474083a30782 0x2b2c4c286b10d8a 0xd544c08915066a 0x1cb47918ae29d03)) (q (w 0x2fc474086450e5e 0x7241658b5b1baa 0x2614227873b133e 0x34fa740c6671596) (w 0x1a14790c7411ad2 0x26a44cb86591e47 0xaf43564f398c42 0x18c43198e2b085e)))) (q (q (q (w 0x269479c861103da 0x261431086671d02 0x260448a83351596 0x38ae799897906aa) (w 0x34fa416c5151059 0x3bea740c9970d0a 0x3ac5124efb86f6 0x8e4038807510b6)) (q (w 0x3bec58081ed0cda 0x267c0e48acb130a 0x20fc2154a2592f2 0x1a3c25f8447108a) (w 0x34fc31186410c86 0x233446588911696 0x2400281cd0e82 0x18844d481d10396))) (q (q (w 0xd544c083350a92 0x266c51289970caa 0xf3463040059c56 0x2672e8cdb17e2) (w 0x3d12002c0051229 0xd564cf85970b0a 0x3a02310c4330a4d 0x3cea512c9970cb2)) (q (w 0x165c5cd4acb8852 0x265c21986210c22 0x269432b86591336 0x1642630c651133e) (w 0x1646002897d0672 0x192a4a1c6cb1285 0x245269fc21308a6 0x79c11c4e2b8676)))))) (q (q (q (q (q (w 0x14715897c9cbb 0x3cce254862e9d03 0x3ce625982750d55 0x1dba79dc7290a4d) (w 0x50c06b4f578b32 0x1a0c31289968287 0x131c30446258852 0x3d6e1da83f49eb3)) (q (w 0x3d125e3c005178d 0x184456b4f45933e 0x3cb27aec99b15af 0x1b820c4c6570312) (w 0x3cb638487110992 0x23fc4ab850318dd 0xfd40c881a9032e 0x263c002897d06d2))) (q (q (w 0x1cac19148ff9e62 0x1b3c2528f449ebf 0x7dc15b87090e22 0xe14318862f008a) (w 0x2c3439387510732 0x267c0e486971c86 0x2b5c4c04399800a 0x202c40b89791a3e)) (q (w 0xd6c1c882f7130a 0x3cc44c781cb039e 0x2454002897d0676 0x115436a864495af) (w 0x1a9435182511e8a 0x6244cd8ad70ee6 0x1d3c3a98751135a 0x267c0e4871f0e4e)))) (q (q (q (w 0x25f419d8f31131e 0x16641cc89a5000a 0x195c76346d5922a 0x2b5c17b899b1656) (w 0x269436a876f06b6 0xcec0e581cf0732 0x24542cc800512fa 0x25e42278dd48733)) (q (w 0x195439f89a51336 0x347c3a089810cb2 0x202c5958817119a 0xe441c282f7130a) (w 0x267c0e481cf06b6 0xcec798898f0396 0x265c002897d122a 0x10a475346d58732))) (q (q (w 0x1444468852101b2 0x1dcc341854b1326 0x16641cc89970daa 0x263c0e881cb039e) (w 0x25f448a833b1e62 0x3142a04399800a 0x23446978da501ea 0x267c0e4858b1d0e)) (q (w 0x141cc8f31131e 0x7263a887290e3e 0x148473886250ed5 0x263c0e885110b16) (w 0xbec40888951e62 0x7240e581cf0676 0x24e406f854b1326 0x2454002897d0732))))) (q (q (q (q (w 0x14842b28aca8393 0x152c4c985110b16 0xcec17d8811112a 0x263c0e881cb039e) (w 0xe66002897d1e62 0x3c82312cbb90391 0x360455386830c52 0x36449c89ad0b32)) (q (w 0xcec1cc80df0312 0x3cc44c7800512fa 0x266c4d281c90ca2 0x163c2b343998c4a) (w 0xe661cc89148acf 0xbec06c851111a1 0x3cc44c781cb039e 0x1896002897d0676))) (q (q (w 0x26a41cc8f2b0391 0xe661c88b2c8393 0x15ac5e38cd50ec5 0x171473f85ff0322) (w 0xce4798898f0e6e 0x23a4002897d06d6 0x13f40e485910f8e 0x159236acf371326)) (q (w 0x1b544d68bbd0ad6 0x263c3a08655132e 0x25f41b583391e62 0x23a459588cd000a) (w 0x267e0e485910f8e 0x23fc1da8f271b25 0x154442388730af6 0x1d843e489810942)))) (q (q (q (w 0x73c3a28f4b177a 0x3cc44c781d10016 0x144be836b0672 0x2cac419880b102e) (w 0x7242c887c711d2 0x267c4cd8f371326 0x2c36a89ac8017 0x16242be8f448017)) (q (w 0x16f427d8f4483a3 0x263c63886030c12 0x263c63881d11e62 0x154679b89931e62) (w 0x194435886830e0d 0x1d143a0877b0ec2 0x263c2cf85c5135a 0x202c55584fd1e62))) (q (q (w 0x1f1c4748b2b119a 0x70449c837505ee 0x261479b89930aa2 0x25f40e581c90016) (w 0x260236ac1cf000a 0x11246d0853b0e7e 0x205c36a85ff03a2 0xbdc27e85111016)) (q (w 0x245449c895706ea 0x264c2a881c10376 0x72c0e781cd1e6e 0x144be8f31131e) (w 0x38ac00589850392 0x1d02005c00512fa 0x2bcc51245518cae 0x23343e3889105f6)))))))) (q (q (q (q (q (q (q (w 0x25f40e581cf11ae 0x2c4d281c9000a 0x726798898f0a22 0x1d0236ac5c50a75) (w 0x2c4d289970cb2 0x26b45a58f2e8017 0x1124696880b08d6 0x3640e882fb09da)) (q (w 0x2c75f84330aca 0x25f40e581cf0392 0x144479b8993000a 0x25f47158f31131e) (w 0x6247ae400b800a 0x22544d489a5144a 0x264c40887a30f4a 0x72c0e7854b05f6))) (q (q (w 0xcec0058f31131e 0x726002897d122a 0x26a44d28f23132d 0x1e8c3d28ebf18c2) (w 0xcec005854b1326 0x263c288800512fa 0x37c439c9391e62 0x25f448a81c901b2)) (q (w 0x1e8c7a441c9800a 0x19bc3d348ff8016 0x23fc3ba800b0bca 0x1a147408f20933f) (w 0x1e944d28651132e 0x38ac0c449978016 0x25f44cb86611336 0x269447f89a9000a)))) (q (q (q (w 0x2c4cf89930f4a 0x36443941c98392 0x2cac17b82fb06ea 0x25f40e581cf1032) (w 0x2b9c4ab4873800a 0x26a44398da1062a 0x2c0e781cd0f46 0x1444002897d065e)) (q (w 0x1cec7aa8f31131e 0xcbc4d281891336 0x3cc44c7800512fa 0x260400587a5122a) (w 0x148a0c4cf490392 0x14fc2a084cd06aa 0x205c5f389810e7e 0x14444c281cf039a))) (q (q (w 0x264a0e4cf31131e 0x16444d4854b0c4a 0x2c944d443559016 0x255c1da819d178e) (w 0x7245f38981023e 0x24e42888355102e 0x73406c891501be 0xce4798898f039e)) (q (w 0x144be8189130a 0x2f1c74c89a88393 0x216c1da819d086a 0xce408f811912ae) (w 0x144465f800512fa 0x3d421aacf31131e 0x364c2fa899b0aca 0x264c28883550a7e))))) (q (q (q (q (w 0x2cac46687410a96 0x2e044c0873f0016 0x72c17d880b102e 0x25f419c81cd039e) (w 0x2454798898f000a 0x160c489850392 0x6267988511131d 0x159440888951449)) (q (w 0x26944c281d10b22 0x1e643ce8d2d1352 0x263c2a589930f2a 0x144d6800b1e62) (w 0x164bc89150312 0x183a005c41f10a5 0x1e5c6d54189883e 0x72e3c98f408393))) (q (q (w 0x33d20e6c7a10731 0x195465c41cf8f32 0xd5632a8cac83a3 0x39d21ccc73519f9) (w 0x1cfc58745918e7e 0x18963398f068c1f 0x1d5a429c6531a75 0x7c41647578e9e)) (q (w 0x216e1988e1a905b 0x62a055c19f0155 0x1224707418b8662 0x231e3cc88c690e7) (w 0x2f1247fc79519f1 0x1cd46e449158356 0x255e24a8dc49273 0x331a004c79b0011)))) (q (q (q (w 0x195c3f049798e7a 0x26063d18cfe92fb 0x360a4c2c71f1a05 0xaa455f498f84aa) (w 0x177424385e09327 0x1924390864c8bbb 0x192624189388bc3 0x3122326c3e312f1)) (q (w 0x2dac5a74939818a 0x25e6625873f0a82 0x37624cbc1e51ae5 0x3ce40ba499b8042) (w 0x26960ef82fa933f 0x1c424d4c7951729 0x1dca163c69f058e 0x13fc30449ad895a))) (q (q (w 0xbec06a8622944b 0x2afe39c8d6281ab 0x9fc13e8beb0c81 0x2b5e52b8d909597) (w 0x1dca573c7390e65 0x1822579c69f072a 0x1e9427e858d0382 0x1ffc43d85ba961f)) (q (w 0x21ee0798df28b77 0x1b4c2f04b2d8a46 0x2f165d38c729773 0x23125e3cd8f1ccd) (w 0x243400e80170042 0x2fae7ac860297cf 0x314a624c5930ee1 0x8446414c5387b2)))))) (q (q (q (q (q (w 0x31c62a9850e98c3 0xc4c188804f0221 0x17c031853c8223 0x15c02d853c9973) (w 0x335655d8740998f 0x33e61978cf59502 0x4c2e381171c15 0x1a243ee4cfd803e)) (q (w 0x14311861f093a 0x1cec2278c4699ff 0x347e21a8ee89a07 0x34ee3a585ab0ef5) (w 0x142d585b10fb9 0x2afe3ca8abe8b57 0x2f7a6b1c72d0a4d 0x1461b4bdf800a))) (q (q (w 0x32660028c98986f 0x1eba62dc00518b5 0x1400747af800a 0x1ece00287b2801f) (w 0x1ed23dfc0050f7d 0x143dd47b5800a 0x1fee00287fa8f77 0x1fda3fec0050ff9)) (q (w 0x143dc47f7800a 0x1fce00287f28f73 0x36da11ec0050479 0x143ee4d81800a) (w 0x35760028d5c8fbb 0x388a081c0050205 0x147854d83800a 0x1600288149b1f)))) (q (q (q (w 0x11c20a3c3b5028d 0xce45e44815886a 0xed42d48bfb0346 0x1eec3f882069b23) (w 0x30408582850c76 0x205c2d48dbd175e 0x27bc32a89f08183 0x24ac22a8c4a8fe3)) (q (w 0x160c32a88b31e22 0x14942918929086a 0x14446978cbf1d7e 0x304499891d124a) (w 0x1e0449087410a8e 0xb406c85a914fe 0xfd441a8b411062 0x68c1da8d9105e6))) (q (q (w 0xce417b40c18a96 0x16a45fd80c1101e 0xce41fa40c1876a 0x68c0608835101f) (w 0x15642ef40c1876a 0x36ae2a084cd1b23 0x36de51b8e8f1471 0x28da6bec65f1af9)) (q (w 0x1eec3fd4dc58866 0x84433086469b93 0x1dc47c4dd58c22 0x23dc41c880e9bb3) (w 0x3060d183b50182 0x203e13782630e15 0x183435986531b75 0x1fa63dd87e89b77))))) (q (q (q (q (w 0x8163fb87ef0409 0x8400b801d117d 0x3d4c5d64df39496 0x383e10086bf077e) (w 0x146439f81190a7d 0x12ae25589ac9c37 0x22ca4d6c68f0fb9 0x199c5ad823700ea)) (q (w 0x8dc01b82309c47 0x39d6395876a9c57 0x1cbc39286670c8d 0x1fe4438857a9cff) (w 0xbe40168a909d03 0x12e43764a9185ee 0x232c55586b90ef6 0x189a747c8d3117a))) (q (q (w 0x9241cd42f585ea 0x9fc3614ea7847e 0x289c1048bb49dd3 0x2bf453d4bb5863e) (w 0x379257ec3ad0626 0x1cf475c4de58e6e 0x3c1e01a846c9d73 0xc4a785c4350a52)) (q (w 0x3c8616b832d020a 0x3c8e53582cb1385 0x13f43834f278cb2 0x3752795c67b0cfa) (w 0x197c7794f2f8e7a 0x364a798c67f0cf6 0x235c410831301ee 0x3cde19782d70e82)))) (q (q (q (w 0xf4c1e885df1b95 0x27d279cc48d0912 0x151c6d78f391e6e 0x120c2448df30746) (w 0x1a043b64f37891a 0xdd44a74f398cf6 0x15ac2c68a8d0ec6 0x1d143c7860311de)) (q (w 0xf4453989710bc6 0xe8c246848907a6 0x3c844974f41947a 0xcbc3a088d71042) (w 0xe8c2958f4113ea 0x33c65983ea9e43 0x93c12582ed19fa 0xbb418d8d9285db))) (q (q (w 0x36bc39d85110e66 0x122424186811e42 0x3cdc177867f091a 0xfec79c8a6f0802) (w 0x3cc452b42ed8806 0xbb61768f270637 0x3aca67dc73d19f5 0x33f633f867d045a)) (q (w 0x3ace32380630c89 0x14946c58cfd0c5a 0xc14392873105ce 0x19fc33e82450616) (w 0x19fc33e8eb28c5b 0x3c862a48a3c9d67 0x8a40318c890a82 0x1cc475984530c9e))))))) (q (q (q (q (q (q (w 0x322633f867d0e4a 0x3c8267eccfd1385 0x32241818cfd0e76 0x120c244848d1e22) (w 0x18b407580f3105e 0xbb617689dd07f6 0xc1439980cb105d 0x18b633f86811a0a)) (q (w 0xc4a644c7251a09 0x3c8a67ec2d7029a 0x1d1454a4eb38cae 0x270c11683029e4f) (w 0x3b4c6a189dd05aa 0x27d419a83fb0746 0x3c441ec897107a6 0x5342418489091a))) (q (q (w 0x3c441e989f5066a 0x19442418489091a 0xe8c7938f229e63 0x3cc453982ed14c2) (w 0x1cfc17187329e47 0x36bc4ee89f50a22 0x1d042a4833b066a 0x1a0479188f11682)) (q (w 0x12242468f110cfe 0x1a0464686510906 0x3c8e1fd84030cf6 0x3cc61fd84031e71) (w 0x3bce33f867b1de5 0x37925acc6b316b1 0x2b5c5ac8a730b8a 0x36bc7958a6b1de6)))) (q (q (q (w 0x3acc2a585491496 0xa847918f3114de 0xbb453084030746 0x120c244848d1e22) (w 0x37962d78c5a85db 0x1d02791c77d14fe 0x24ba5b9c74516e6 0x3cc66f98f2b8a96)) (q (w 0x1f7279bc58b154d 0x39a41914f418d1a 0x1cdc7904e698642 0x12243ce8f309e8b) (w 0x3ce2798c483091a 0x92c5378c4f0f2e 0x1e247a28f109e93 0x123424484831e62))) (q (q (w 0xbb6340867d05da 0x3cc652b866d1de5 0x1f1c5558bff05f1 0x37c3a088d71196) (w 0xe444ee894f0676 0x1a043b6835b189e 0x2ffe537867b0496 0x1e8c7a2c54b1be5)) (q (w 0x12342448bff1e97 0x3acc53786b30906 0x29cc4e182cb14d6 0x12247a54bff85da) (w 0x1ed27a5c483091a 0x190431f885100a6 0x1fc03d855509be 0x584566871905b6))))) (q (q (q (q (w 0x2d2c45e82f902c6 0x232c46987c70fbe 0x37c0d2874111ae 0x15ac4ee894f0676) (w 0x1dac1ad8c4f0722 0x19c412586810eda 0x3d2c5378a230cf6 0xb245f382a117fe)) (q (w 0x1acc241848d0912 0xb2c5358eb314de 0x24bc1768a731386 0x15563428f3089bf) (w 0x2b3646988bd196a 0x1a04288873f0e65 0x36bc5f3c2e30cfe 0xcd42a489dd13ea))) (q (q (w 0x123424484830676 0x2b343a0892f17ff 0x29ac1768a731d66 0x137c15089c30596) (w 0x137e7798a5685db 0x13fc08c8d1f105d 0x198c02f82d10436 0x1cec758864f0cce)) (q (w 0x36bc5258d93089e 0x19f412285490a96 0x123424484830496 0xbb4530821b8cfe) (w 0x29bc76d894e85db 0x120c1768f10959b 0x3ce2176c48d0912 0x120e537824b189e)))) (q (q (q (w 0x395a246c50b10a9 0x86c497450b8e6a 0x10c06384228437 0x3ace0ce88c89a3f) (w 0x17142e38a7312e2 0x3b6e1768a0b0542 0x3ce633d86810ed5 0x92c52b8aef0c61)) (q (w 0x2bbe33f867b049e 0x33ee33f867d19f5 0x20845558bfb0621 0x253a188c8d71196) (w 0xdac1b48a6f1892 0x144474c4c4993ba 0x1eac7938c8c9e97 0x6c448682cd14d6))) (q (q (w 0x282c33d86811496 0x1dd410d8a6105da 0x12ec70f87dc991b 0x1c4c3a5849704c2) (w 0x32d43788d9f0e2e 0x19c432b86b3152a 0x86c53082a11446 0xccc5558b4b102e)) (q (w 0x387e1768a0b075e 0xb3448681ad125d 0x17f41fb8e1f14d6 0x282c1508333075e) (w 0x22f446b883905da 0xdac5664e1f91a6 0x19ec340835b06d2 0x29cc2ec8790959b)))))) (q (q (q (q (q (w 0x1a042e287909ea3 0xccc2fe4f538cfa 0x3d6617183209eab 0xeb41d78f5112e1) (w 0x3d4633e86810746 0x3d7612e82610c3d 0x17f47b0c73714e5 0xbb450582a11ea2)) (q (w 0x3d8e2a4892e8bfb 0x24bc0d680771219 0x20bc17383029ecb 0x236c038807506b6) (w 0x8ac7b2892f067a 0x3d961768a0b0542 0x11c4292845110f5 0xebc7b04f678a22))) (q (q (w 0x2f944fa8f519ea2 0xa8446d83f706b6 0x235c41c82ed1416 0x16346c34f618e82) (w 0x3d840d3894f1b0f 0x3d9c214862303b6 0x292c3a088cd1122 0x15242a5833d147a)) (q (w 0x18341768a0b1346 0x86c53086551eca 0x2bbe49789a395de 0x28f240ac815105d) (w 0x195426f4f619ec6 0x25c476d8d2289bf 0x152c0ce873f1496 0xfcc2fe892f13ea)))) (q (q (q (w 0x1d0446d88d71072 0xa842888acd09be 0x277419c821b14c2 0x3d841768a0b15de) (w 0x1a0439b8ed68bfb 0xcf44974aef8cfa 0x3b5e08f831e9a47 0x2d6256ecadd07e5)) (q (w 0x1efc4254b598ca6 0x17f44e14edb888e 0x7843f387f68bfb 0x1bbc01882891ecb) (w 0x22f41fb861f0c3a 0xdb41af88391122 0x235c46688d306d6 0x19c4691874111b6))) (q (q (w 0x18341768a0b0542 0x29bc342821b14c2 0x217c41f8d6c9ecf 0xc424984bb09d2) (w 0x22f430f861d0de6 0x232c46988911696 0x298430682a1119a 0x24ba249c6850436)) (q (w 0x3d9c24987410262 0x29c328866d14ae 0x17343c840a794de 0xb4c05382ce8263) (w 0x914381879514d6 0x292c2fe82ed0496 0xeb44b844939e56 0x1e3439c85cd13ea))))) (q (q (q (q (w 0x19f434083a30f12 0x29ac05382d2907f 0x92c122866f1e6e 0x270c52582ed0cf6) (w 0x29e79584930bfa 0xebc4b88ed713e9 0x232a169c3a3076a 0x1d040538a731c3e)) (q (w 0x282c19985fd0ca2 0x1c94181449385da 0x124e24989c29adb 0x1a041718c491919) (w 0x29cc1768a0b0cf6 0xfa2624c35b014e 0x31241928321023e 0x270c16983f707e6))) (q (q (w 0x235c46588391556 0x282c150824f0496 0x1cfc0538a7305da 0x19443a0849313ea) (w 0xbb45058d230bfa 0x32b452b40a79ec2 0x1d044658ef31696 0x86c53080a703fe)) (q (w 0x1acc114892f067a 0x91453582cf0cae 0x29c10d8a610496 0x236a122c2ed1416) (w 0x24344ee81ad159a 0x8a416689a309be 0x86c53080a70542 0xbb4505833d048a)))) (q (q (q (w 0x87c65f821c848b 0x152451e8511048a 0x24bc053821b0496 0x164113821e848b) (w 0x8740318590844f 0x18c777421d843e 0xb3e6258814849f 0x2d2c4658d230e81)) (q (w 0x884167843f03a2 0x137c7798a57049e 0x1cdc288821d0452 0x7fc53082ed1416) (w 0x92c10d80a7044e 0x29e7b0824514e6 0x1d8210dc6b70fb9 0x168c51e421d8e8a))) (q (q (w 0x8a62b68c5a844f 0x31cc37783ef1529 0x228454688b711e6 0x1acc342889d1696) (w 0x1a1c3ee42458e8a 0x38a430e424f8d12 0x152c52542cf8c46 0xbb616c82f685a7)) (q (w 0x124e2d286bd0ef5 0xb4a26fc58d1841 0x19f4337870b09fa 0x303a169c0a70cf6) (w 0x168e28a82eb022a 0x24bc53582d31385 0x16961d48d9e85a7 0x3d4a098c3e50261)))))))))) (q (q (q (q (w 0x153c3af45fd8e6e 0xd8c3b048158e8e 0x199c67d49a38e92 0x33ec5304a6b94c2) (w 0x20fa566c6510cae 0x162c79c483f8f2a 0x270c56682d2981f 0x47c2e38c18959b)) (q (w 0x29cc624c3b512e2 0x3d444fa873f1ea6 0x1e8c6074c8d8746 0x29bc6468cfb9416) (w 0x19645a283f2991b 0x15943b88a5706b6 0x19ec340833d0b16 0x323467d82d3125e))) (q (q (w 0x29bc5258f63147a 0x29cc39f8c48991b 0x20fe7a8883f13ea 0x25c2624c79515dd) (w 0xfd40a381911842 0x19643a088d71072 0x13fc3b88a5706b6 0x243441f858b0aca)) (q (w 0x19ec340833d055a 0x312453982d3125e 0x348e12b87dc907f 0x3d8c51e883f19f5) (w 0x20fe5378a4b191a 0x1ce433e86810261 0x32363a28c348263 0x232c5558c3514d5)))) (w 0x29cc3a28bff0e82 0x270c49783a31ea6 0x1cfc169883f1496 0x29ae5668f63147a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,419245489656327940694835022079388746301444),(4,77077913385024565716205728),(5,224307217989731),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,792726454290980997),(30,792726454291046533),(40,13208337187768711176199),(66,7674638256169058181253),(73,370272078236985594391291418254612587675654),(75,38884340957047103400135936313234882695),(76,8781650092015765151889),(83,1925297),(85,11806208971939372064785),(89,53198639737299335484866695),(96,4685909879624235917343),(105,1491011),(106,2109620692288900960889202582781972),(128,6715326459403781218327),(129,14647012062339038109700),(136,51513223559479732412972876681357492242),(147,117659959279767),(148,633896030576466281221019943071),(152,1148547112696733855),(158,77078245219249011094184093),(160,8080475631340185878675),(161,63475505413779753958277267),(163,96718751334932021088870425),(166,20871708728),(167,981889732597473426),(172,2576175538829464527169595507990557),(196,216060880781411),(197,11806208974138932191257),(228,1148557008569901229),(229,1148557009375518910),(230,1139543210634780829),(231,1148550411231920335),(232,1612345298226036774),(240,1315079681447600132),(241,1315106069726666756),(248,99517413433477),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(258,32038674285319895036256262),(259,1324114368627269638),(269,18777597050402363529304283675741339692),(270,1711437685778645052),(271,1035923583082487942),(272,1035927981531652230),(275,1058463568699859039),(276,21104030009139818081447655068085469228),(286,1806001728584532012),(290,888879336213870784220666568769),(295,2292182188181463838263381710028846),(323,11437233557518980341775),(326,128452426897000134244352014),(330,1107986125795221654),(353,633896029395852146353091379345),(355,77380587593332631719485585),(359,881501563393400308432514744324),(361,1925232),(367,11437260579666835718163),(368,14646976032994075500562),(374,11363464597822077575204),(378,881445952805698018997334089749),(392,113945944395045975534002214),(397,15772475492),(399,104465886920854),(403,1107989974220185750),(421,130870721258093759498174490),(426,1612349146651205670),(448,8633927506343123763357),(450,9335106447525364908189),(460,9408924972110828724393),(462,9298023808193998979227),(483,120897230824728158263427102),(485,8633945526239057166495),(486,9408893426020367302818),(490,13208364209916567396422),(523,1071984270166909094),(525,13208440776058102145091),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(533,178125984538628),(547,1468220762757849094),(555,14020088513050473668653),(557,1035945575865442438),(558,96716463925156082222358557),(573,15053020595190753755202),(575,923326993851793540),(577,1153050710176604284),(578,932334193106534532),(581,986377388634980484),(582,15385134050510213890067),(583,119860593524899),(585,14093884496543895789647),(591,703177750449056501326776868884),(593,126941195970631135958433804),(597,1153060606586691772),(599,887303695062114436),(605,13208337187768711651407),(623,8302003221449130893469),(629,277330608654923736974124138512),(645,9408979019154983493822),(647,1801489334743490578),(654,93696436785893249061896214),(670,122060220711062),(673,123709488226454),(680,206715770167352),(682,1058438829554147437),(683,129661795582611912733114394),(685,9076816019291618558130),(690,15369732311),(691,9445872500153832145056),(712,118210789040263),(720,119688342092277903713206338),(721,100615985537171),(722,1720444884026400827),(725,2576128491667288936085707345477676),(733,2555846082366163931527589801771038),(750,1144037465621446814),(752,1071984270166769830),(764,9335178524913900683425),(766,1148547112696996030),(775,968374537145360519),(777,15436906723),(784,125908847050900),(786,15053034108739421585474),(790,9076856533543772635270),(804,9408924972109419520162),(806,9445881510650816422063),(827,1603340298196131876),(841,13429734148748914294828),(842,13429788191944442740780),(853,1080994217999302828),(854,1135039063399170220),(855,1135037413527748780),(865,13503521126143398363182),(874,9408947486809692717254),(876,1144046262788341966),(877,1144046262788341934),(878,1080995317645164718),(879,1144046262788145326),(880,1144045712428351662),(910,15369732244),(939,9408969986663605567636),(940,1144052860663316666),(966,1153061708313116862),(967,14093884498192089202719),(983,1751936540138848260),(984,93696436745360301518741529),(985,1769950938648330244),(986,1787965337157812228),(987,1153027620096827559),(988,1751958533056086060),(989,1823994134176776196),(990,3318039),(991,1842008532686258180),(992,99516138307731),(993,126035128795207673676472340),(994,3514653),(995,3547445),(996,1860053722890649650),(998,3318031),(999,3481873),(1000,3547409),(1003,314456417052422382028715196441),(1004,3514649),(1005,3547417),(1006,262470492037476332793191841836),(1007,3547421),(1008,206715165876279),(1009,3547423),(1011,3252517),(1012,1319590975911280644),(1013,3186983),(1015,3252519),(1016,1035953270835454006),(1017,1769972931565568044),(1018,126035017979635242799349786),(1019,1783483730447679532),(1020,14352044320389790793794),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14499618272979467206722),(1027,3350833),(1028,14794766178158820032578),(1030,125908846542981),(1031,8892402627796626940069),(1033,138003609215111),(1034,1711436585126060123),(1035,3383607),(1037,3137847),(1040,3547447),(1042,14942340130748496445506),(1043,126034501605920164077404172),(1046,12148080787),(1047,129202415255684),(1052,3547457),(1053,3252551),(1055,15771598944),(1056,3318085),(1059,1787978535861379090),(1060,3318087),(1062,3285353),(1063,126035018123768025208995866),(1064,14610298737421724516418),(1065,13208440776058035019846),(1066,1878068121400131634),(1067,1945622115810689074),(1068,3318109),(1069,11437274089915626545177),(1070,127008492937426),(1073,80273342496875),(1074,92368775725188),(1075,3383639),(1076,3514711),(1077,1153060608667254995),(1078,1026900988382969956),(1079,864771401797632064),(1081,77078319244940828349309135),(1083,1134987379439861884),(1085,896315842521899142),(1087,1143994578694602878),(1089,2576175533993503016825790451154975),(1091,3514721),(1092,1080944183911415920),(1093,963850593599782998),(1094,819735405523927094),(1096,3416421),(1097,3449189),(1098,3481957),(1099,2924825),(1101,3121511),(1103,3449191),(1104,3481959),(1109,1035908187637710950),(1110,2271899778577775274351287710793772),(1113,80273342496792),(1117,38388006967746293204910118),(1118,3481969),(1119,1008886589873487968),(1120,9408979012007419617453),(1121,810728206269186100),(1122,657604719426961424),(1123,9408979020803848028308),(1124,38387231988296573209804831),(1127,3121529),(1128,139103322128532),(1132,11437661403332273954866),(1133,3837215534296473141280),(1135,1126035161940942995),(1136,1139534411655708806),(1141,3137893),(1142,14130674390354677497892),(1151,9408979020254294057170),(1152,1134992872366907445),(1155,132506520920200),(1162,37783433305396048984211485),(1169,1085493419378278533),(1180,1108003719121903763),(1185,9445881516150992003248),(1186,93694961046367352297766943),(1195,37783433336941040001228877),(1201,9445818463007429746864),(1202,711649014467035166),(1212,64987068539191157731655734),(1214,1693415589211021367),(1216,76473192180267822683013265),(1218,115461677079162465094197310),(1220,8560329705973257527462),(1222,8560329705973257527465),(1223,114861087508177387602190381),(1225,37783101241484723672686624),(1227,9334921796642577686697),(1229,8634058124478226407589),(1231,594282856124500891624589729940),(1233,1711436585125765173),(1234,93091014604860055328292869),(1236,9408979023553500029150),(1238,20771398479259925572409333558976823340),(1242,1376313),(1243,15384854804241291034644),(1244,4686035992508094652447),(1256,9408893443614701092999),(1267,139102315380893),(1268,9445872513899875238061),(1278,132506520838351),(1279,77380587633869427754893516),(1290,633901773527709959895014596805),(1292,9445872508401713160340),(1293,77380144848956864486310063),(1294,11437553330685045284895),(1296,468407350286786580),(1298,1153045214430232721),(1299,77077654900915705845399702),(1301,3837215535396253270048),(1303,3837215530447645442077),(1305,38387231988298772769931295),(1333,1058446524189229119),(1341,96716463916146683877253149),(1342,846776247090651269),(1343,1720444885033271358),(1344,14093884498192558907423),(1345,1720444882952806462),(1346,15369142419),(1347,279807698323500494243930701892),(1348,1148536116574019782),(1349,14093884498192760234015),(1350,3416445),(1351,14056855885013754445856),(1352,51177306242105847413077436796690907142),(1353,74357719601440899886145702),(1354,14093884496544566927422),(1355,1153061708313116883),(1356,837758051981418645),(1357,11437535302542707580950),(1358,945879886450947030959788580886),(1359,16846127252),(1360,1153060608667254932),(1361,11437260579666835972118),(1362,215420307399721715249061290004),(1363,1153061709319864540),(1364,1148539965200285846),(1365,3383679),(1366,3137917),(1367,38388006873161902319960095),(1368,14094073989),(1369,14094344325),(1370,16845807749),(1371,309521886228302930912586989648),(1372,93089501971846011145134105),(1373,3137913),(1374,1148557007965921468),(1375,9408979012007553851551),(1376,12950091770787864870978),(1377,1153054010859307228),(1378,1148557008301686972),(1379,1148557007965921461),(1380,5192928280801277920932169986097311),(1381,7261870192367526539034915118637094),(1382,15772082281),(1383,7932847631706153353351),(1384,2548021),(1385,1148518522240098454),(1386,1387138925356941332),(1387,1026940575633997924),(1388,9076843046387410722982),(1389,1017869596650553368),(1390,11400380605617169432624),(1391,15827743316089871400992),(1392,968378385771675798),(1393,127008023134358),(1394,1720444885033402462),(1395,9408965501757622247602),(1396,14765670605),(1397,1720444885033402430),(1398,1153061709319864508),(1399,1153061708111814871),(1400,122060220391559),(1401,9445872508950931742893),(1402,14765162643),(1403,3137857),(1404,1026943867390058592),(1405,309521886228302928163606331430),(1406,160950341060676716899353206806),(1407,135802303979668),(1408,8633945523490613698722),(1409,14765629588),(1410,1153054010859290784),(1411,1139548159443697773),(1412,314473646385435442613838397520),(1413,3023207),(1414,9445872508951536042172),(1415,132506252222621),(1416,12617949331),(1417,9445818439365111021737),(1418,968383332164452484),(1419,846776247359185044),(1420,9445872513898734166197),(1421,1085491218543353992),(1422,14765711508),(1423,1148522370866495638),(1424,1107989974219931795),(1425,633901773306272447823716139170),(1426,139102315061396),(1427,127557107761288),(1428,1053947328648847525),(1429,3416373),(1430,8117513257767505510534),(1431,1108003719927292039),(1432,120959433678995),(1433,13758603411),(1434,131956697014296),(1435,855784546259771542),(1436,9408893424920318804130),(1437,14130498728525914570784),(1438,107602810147442248493858840),(1439,127554691555464),(1440,3449209),(1441,100067638255673),(1442,21542797368),(1443,34155991619648670170087441),(1444,1044962121103302792),(1445,3383655),(1446,1720444882952871998),(1447,63777589254200074196631684),(1448,1004416529646256264),(1449,140204712927420),(1450,38387564200847578690469936),(1451,8560329674634894049415),(1452,38388006967746293205024816),(1453,127005405552775),(1454,1144045712428294318),(1455,72846562326919316090921136),(1456,9224371956933029240979),(1457,8560158544446727987336),(1458,77380587593332631719485609),(1459,2287643992258964013076),(1460,703187724824897537175839735820),(1461,118208439959606),(1462,1085473624411127944),(1463,4686036001854748819506),(1464,3121461),(1465,4686036001856426573880),(1466,1391681012522254396),(1467,309521885453314471244691963924),(1468,14020097521897922011165),(1469,13758603412),(1470,1711489362825265212),(1471,3121463),(1472,93696436785893249061896230),(1473,9076622340864584368191),(1474,314456417236916848212670988320),(1475,314474552304843224613311152160),(1476,127558718603428),(1477,309521885637763895933809229853),(1478,67102393444996744342650904),(1479,86867928686625),(1480,13540387581146570522690),(1481,2271904730338006202848682145497134),(1482,9445881522749001547998),(1483,314474552489270129104798400543),(1484,1711498158918287452),(1485,623994323983129723818510745796),(1486,76171182140357687318487176),(1487,9335106447525834768546),(1488,38388006895683748747452445),(1489,8302025739450421870751),(1490,11363464596172743024676),(1491,13134635782615975370788),(1492,1139531116677685405),(1493,9335097462319832735940),(1494,11437260579666835972134),(1495,11437553318590417379366),(1496,609137228241178122638452768916),(1497,9224412492627606724791),(1498,631420149206578397316054794390),(1499,1711437685778645084),(1500,9408884439712303276198),(1501,5132058759699407531524040141357188),(1502,1711437685778513980),(1503,633898146528692003996467200157),(1504,8855464076159572877366),(1505,8855400994427634491478),(1506,7708197100478707265419444872511524),(1507,309519165960709828213360525348),(1508,160950945671164982053786877972),(1509,633898146676441616215547707565),(1510,5192920853161189796119410466488524),(1511,1148555905367113890),(1512,309521886043632802900539277344),(1513,309521886043632799601534566432),(1514,1108007568822427798),(1515,7748821341412801999240958117904433),(1516,77379886400854259230040221),(1517,4219251282054889275498432847478918),(1518,5192920853161189796119410466226348),(1519,63473212966840620113051787592276123692),(1520,14020088513049064480837),(1521,11806713380046446723104),(1522,103366375415972),(1523,129207046168757),(1524,1031427681043259565),(1525,1153045214430617760),(1526,9408947493956987347007),(1527,13134635782615975370820),(1528,8633945525140149616802),(1529,9408830389920510238877),(1530,99517749108884),(1531,9335097462319832473764),(1532,869299192425062449),(1533,1720444882952634419),(1534,9445881522749001547966),(1535,15771050009),(1536,8744621485983115149468),(1537,14094073949),(1538,14093623317),(1539,1044961022799282309),(1540,66497856775239681491239059),(1541,62870636653085369849487502),(1542,129359674799147903906914324),(1543,140754468823265),(1544,824246153520529555),(1545,9408947493956987871391),(1546,160950945671164982053786910752),(1547,14020088513050473963612),(1548,135254830145686),(1549,14020088513050473570349),(1550,76169411045732989051043988),(1551,26296534923593984560586772),(1552,8302025743298779676831),(1553,1044961022799618212),(1554,14430011540),(1555,96718677547953526690521113),(1556,9224480046622352752787),(1557,14093884496542821785631),(1558,9445818464106941358256),(1559,117658684211351),(1560,633896029395861152452834492561),(1561,633902377769060657947357741201),(1562,14093884496544566927454),(1563,2150128559605231334346751075393563),(1564,14130701413602044952646),(1565,1144019871287582878),(1566,117658348609669),(1567,633897844481704544924962390160),(1568,3121509),(1569,1607853794636169276),(1570,9076811512392852299974),(1571,1108009218089869510),(1572,1148557008972816599),(1573,118210789040275),(1574,9408965501208202059959),(1575,869298644079460476),(1576,8633945525139679756445),(1577,77380661420849020926435487),(1578,1026924081684324520),(1579,1107994922022486151),(1580,1144046262788087982),(1581,314470321470415540720478142508),(1582,14093884498192089145375),(1583,12617996332615759978518),(1584,9408879915220948369577),(1585,633896029395829624506663829661),(1586,13208422760010325221446),(1587,1153045214430601376),(1588,1153060607928934560),(1589,703177750965524787600768081940),(1590,633898146528692006745246269599),(1591,9445746393866908729503),(1592,1801492083522560018),(1593,14020088513050473963580),(1594,13154549853),(1595,77380513828852892863684768),(1596,633898146528692006746655572128),(1597,1040435979809603759),(1598,13208765030283403370534),(1599,1139548159779283132),(1600,9445602261084499468448),(1601,1148524020133937318),(1602,13134969046789176180772),(1603,103366240837765),(1604,135802303979653),(1605,9445872513900143747260),(1606,14093884498193834369118),(1607,9076843046387410083975),(1608,124806717800596),(1609,8781690634858913120422),(1610,96716463925156082222342169),(1611,9445818464106740195504),(1612,3166850113202627131669033295454382120826470417),(1613,9408911461862038323366),(1614,1013430327111630998),(1615,1040432131183132807),(1616,7674638256169192398983),(1617,5152341176556097516216211867877524),(1618,38388006873161902521286687),(1619,9298023808193663434908),(1620,1108016912255041711),(1621,626473528607483721824894992534),(1622,13208364209916567396390),(1623,1040435979809628310),(1624,1044962121102721159),(1625,1148541614467727510),(1626,111225861386506744800010288),(1627,77077654900917355112841366),(1628,122060220457095),(1629,1148524020133961878),(1630,77077913385045457242562722),(1631,118211594346631),(1632,1085494518890414216),(1633,9335106449725394895010),(1634,1135011022027219100),(1635,122060220211335),(1636,7748489604918071411913246125047870),(1637,1108003719927218247),(1638,1085494518889906311),(1639,14093884498192089227295),(1640,9297978754048064987190),(1641,5192928282312693409309253218615455),(1642,25703546936),(1643,6288180879510229744508012237086742),(1644,314474552120375780576875249695),(1645,9445818439364506919072),(1646,5192928282312435154891671529078943),(1647,77380661380311127124476073),(1648,8855473082259450224692),(1649,1144014365272825887),(1650,3837215534296405893149),(1651,100617462030469),(1652,824258248953725061),(1653,1080989266974941236),(1654,1144046262049292393),(1655,1080989267109158966),(1656,131956831232101),(1657,810733703222796349),(1658,38388006927208945736409119),(1659,633901773896658357116427010258),(1660,38388006927208945669283871),(1662,3837202021298500706326),(1663,3969686470582679748221268326546125840978395172),(1664,1720506457818873918),(1665,127008694296791),(1666,103366241173637),(1667,213310356627460),(1668,126035128867289459990429732),(1669,77380587620352029118341288),(1670,9445881522749001416894),(1671,77380587534779238151790760),(1672,968383331761438748),(1673,7748761920290362835610211705143332),(1674,1130538760830238870),(1675,1153060607593250939),(1676,7932901679850289528979),(1677,968373436358566035),(1678,11437260579666835742739),(1679,7342691439533838475398),(1680,1153060607593251003),(1681,2150158270771006118243477641109550),(1682,14093884489946423025695),(1683,1062977070777917636),(1684,936862535100989575),(1685,120960373399709),(1686,140202162667727),(1687,16980263117),(1688,120960373399685),(1689,981897982156210240),(1690,115463853326510728799461423),(1691,1144034165945630846),(1692,1031424932129874068),(1693,1720444884026613847),(1694,14093884496543291498527),(1695,9076843046387410346119),(1696,76774722469722402436710526),(1697,93694038668630720082337817),(1698,115758115495227372037423126),(1699,107599010140684363347304516),(1700,11363464596172743024660),(1701,208924121587772),(1702,14020097521898996146236),(1703,14765670421),(1704,1711436584052031547),(1705,1711436584052023325),(1706,9408965508355497582782),(1707,84629862033119411643269140),(1708,1720444884831576111),(1709,9445872508951535780027),(1710,342311506240749574),(1711,103366375415956),(1712,9408979023553701462238),(1713,124809335308436),(1714,77077913330981370322133154),(1715,13208337187768912715823),(1716,3088741),(1717,1139516820879220884),(1718,135802303979684),(1719,77380661380308928101482672),(1720,13134568226422474448964),(1721,1139516820879220900),(1722,9445881489759759950000),(1723,13134550210374026240036),(1724,210015244607582),(1725,1720444882952659003),(1726,1108016365720871127),(1727,13208337187768912502791),(1728,519972560299795235629690440237428496515116),(1729,28317776302989068642133190450579977017154502541316),(1730,96718751605150747711701024),(1731,123709488013469),(1732,940942028867007175288410374204),(1733,108312969494662),(1734,96718677547955176494858271),(1735,2576128490155799620174094440783916),(1736,9371954918371362455710),(1737,15503909014),(1738,968378385771700374),(1739,9297974246605583335548),(1740,1720480069539807326),(1741,74356870862035935812698271),(1742,118207567093831),(1743,1720444884026376251),(1744,93693817303195486355972121),(1745,9298167939327006572692),(1746,70730204196258027511496836),(1747,15053047628335000698926),(1748,127556637491281),(1749,5152341173534926836467689682354326),(1750,74357830281905344559374511),(1751,981902380337037398),(1752,9445602263833748308143),(1753,9445602263833748308127),(1754,132504910086280),(1755,8560253110688288637014),(1756,314470018906806646048475709472),(1757,38387564200851427920691238),(1758,124826276771579287373799446),(1759,631423777865834847792350462114),(1760,106115154485405),(1761,1860056473280430142),(1762,117660965437526),(1763,93696436758871651297673238),(1764,262463237744553761983627837444),(1765,15503966423),(1766,1044962121573073032),(1767,1085494518219407496),(1768,314474552304843223513531080736),(1769,70126147096801536703266948),(1770,9076870067985376010409),(1771,74357129229057802106028178),(1772,92917926658064),(1773,633902378211985201893505482950),(1774,122408425186410819356295234),(1775,9076883579334148350118),(1776,1085495068646211720),(1777,8892384591956164354210),(1778,2576140873485828577022894038941727),(1779,12617949347),(1780,99515802632220),(1781,869294244891959444),(1782,1080983771162443888),(1783,160950945671164983153298505750),(1784,107598382910851810973065293),(1785,1008926177124515936),(1786,14429888645),(1787,1044949476517675141),(1788,127008492937366),(1789,1108003719927685279),(1790,1044949476047986823),(1791,1085495066833854599),(1792,127557309087877),(1793,115461875736723),(1794,633902378359595187678180262094),(1795,936857587298787463),(1796,122060220588167),(1797,8523395679379461947524),(1798,12987449133546267705376),(1799,38387896242220013063675951),(1800,1153061709319905485),(1801,8633891475896837357725),(1802,7895918079571503816727),(1803,76775645059172200757969032),(1804,59489443439970815584730273901950918688),(1805,122060220588179),(1806,1468220762757849127),(1808,93695551301644764265496583),(1809,8523188488508103868440),(1810,9076653868811560542377),(1811,140202431144134),(1813,1044931881915957381),(1814,14020088513050138124341),(1815,579423948211471653439678988439),(1816,990886487297138836),(1817,1153045214564835488),(1818,1153045213557817503),(1819,8560329682331811217544),(1820,1035950524204638342),(1821,1153060608667295932),(1822,633902378470239620021729198242),(1823,9335178533710866424028),(1824,139103322013844),(1825,9445872513900143747292),(1826,76473450475217251263070368),(1827,7708197100478707247403394881036341),(1828,1711489367120257146),(1829,77380144830940816776732848),(1830,1044961022799061125),(1831,14362673249),(1832,14429905031),(1833,13135149190774271000644),(1834,855784546259615879),(1835,9408979023553499766974),(1836,111225344855152483302244369),(1837,14093884491596093440062),(1838,8560081978854747472005),(1839,8412530547011919970436),(1840,131956831748201),(1841,1062977070912282788),(1842,135254360244374),(1843,13134590746619634556964),(1844,74357424264358147099312296),(1845,140204712665245),(1846,77380661434330680401559725),(1847,1376353),(1848,15369732306),(1849,1616862093402554430),(1850,1153060608667254963),(1851,1035925232349929606),(1852,69520245214845237038596230),(1853,9445818463007429894320),(1854,15101173908),(1855,1071983716921057446),(1856,262472305979671133941301526556),(1857,3837377684774584778788),(1858,3088695),(1859,14765670533),(1860,2576175532481275687022846613364761),(1861,887312492832915590),(1862,9445881516150320775343),(1863,113945944521174806136946767),(1864,129757943210148),(1865,139103322169477),(1866,14765236357),(1867,13208620915095327490118),(1868,139103322128580),(1869,3984965149814424109112),(1870,123709487833223),(1871,508966138299310136),(1872,1013431976714281105),(1873,1148557009039925468),(1874,140204713017569),(1875,864795044384989340),(1876,9076870068535266394319),(1877,1148545463832297679),(1878,9445881521099398504670),(1879,1013430876867518624),(1880,1071984270166999255),(1881,38387231988296573209796633),(1882,9445881514501254799550),(1883,9445881516150522241214),(1884,1040432131183288470),(1885,1108003719927685270),(1886,14020097521897586565149),(1887,15369650324),(1888,23958716472),(1889,93694038664126020943290390),(1890,1040449725517054102),(1891,27918139448),(1892,9371954918370355814558),(1893,1013430876397371487),(1894,9445872506202152771741),(1895,9445872513898734166173),(1896,100617461989524),(1897,11437260579116945760281),(1898,14094540948),(1900,13208945174268498165830),(1901,25994783133581884581265412),(1902,14093884498192558989367),(1903,1044928033423917191),(1904,1108007568553951367),(1905,11437553313092724842521),(1906,1080994217999245484),(1907,999917328669073543),(1908,13503521126143398363185),(1909,96717644530285399425548319),(1910,1144046262788145329),(1912,9445746397716004724893),(1914,11363865418738669363250),(1915,93089686439286748240650260),(1916,16980304077),(1917,1031430430090764457),(1918,1085495067438252168),(1919,14698111124),(1920,1040435979809603750),(1921,8818588628804915822788),(1922,9408911461862038323398),(1923,936857587298771077),(1924,9408924972660920205478),(1925,120960239321221),(1926,886453928013460644046087569414),(1927,1040457421293019305),(1928,119860593524760),(1929,9408979012006815711391),(1930,1053966022494265479),(1931,633901773896631326170330546338),(1932,9445872506202622533789),(1933,15101214925),(1934,15235555533),(1935,126035128795205474451865645),(1936,15772336153),(1937,519972560685230346670207241320874834755615),(1938,6973648475517619568776),(1939,14093884498193834369086),(1940,9076667379610442653865),(1942,633902075796053850299794063534),(1943,1071983720276615337),(1944,15771967588),(1945,8560320698774741164228),(1946,37782769078492557694197789),(1949,138003474841748),(1950,64684283618913795393675415),(1951,15369691284),(1952,20771479616327491572077834781940203566),(1953,116010624778388),(1954,1008926177124515865),(1955,15503908959),(1956,1148547110549233788),(1957,139103322169540),(1958,1139548160517701693),(1959,8560104498502420471974),(1960,1058464114294644791),(1961,9408947492307921985726),(1962,11806488200064943972400),(1963,1153060609606516893),(1964,1107989974220185766),(1965,96718751334932021088878623),(1966,13134550210374361653293),(1967,1130538759152394390),(1968,1925334),(1969,1925207),(1970,32038674276312695781498884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243267dccd514fd 0x1d45a38461016e 0x20bc0ce80331c56 0x282c4b880a5063a) (w 0x4c4659853b1c36 0x29cc2e28f53189a 0x14445ff8cbf19f6 0x1a0439f8acd14d6)) (q (w 0x24bc05384890496 0xb4c41f8a4b1386 0x3232019cf63147a 0x298432b846199aa) (w 0xf044b885c71b96 0x292c1d185fd14e6 0x3d8c51e82d3107e 0xcc4fa892f066a))) (q (q (w 0xc4c16a87328913 0x1a042888c1901ee 0xaa41f94a6b8cfe 0x29825ffc36d159b) (w 0x19f432886571d62 0x1cdc535467d8cfe 0x235c53988210b8a 0x122433e874119f6)) (q (w 0x28f401989f5066a 0x24bc525883f1ec6 0xce497854b05a6 0x1cfc171860f0c59) (w 0x20bc03680b28913 0x253c486816d01d2 0x6740d381ad12e2 0x270c49780a70322)))) (q (q (q (w 0x386c770882e8167 0x25f4530416d8e7e 0x20d43998b410e76 0xebc4ee83f505fe) (w 0x2cc0b689f51442 0x148c1ad8a0b01b2 0x14443b887a31d26 0x3124539858b181e)) (q (w 0x19ec3408f63147a 0xcc2cf82d30cfe 0x24bc2a58a4b14de 0x12241138a4a8167) (w 0x3d2462787a314e6 0x282c4fa89dd0906 0x92c19e83350676 0x29bc01989c3125e))) (q (q (w 0x196418d8a6082db 0xb4c0b680b30cae 0x5b63f987ec8167 0x1a2c3af84950dd9) (w 0x234c45e88cd151a 0x29ac39d8a60844f 0x27d47a8824b9e4e 0xb4c019859f17ce)) (q (w 0x31cc79842ff8166 0x25c40dd840d06b6 0xb4c05383a30782 0x233454680b30e8a) (w 0x2f9c4fa824b1386 0x208455582ff1416 0x167c3a088d71196 0x292c16980b30066))))) (q (q (q (q (w 0x1a1437640a79ec2 0xc6e5f38f6085ff 0x1d0446b882114d5 0x17f41d1831b13ea) (w 0x167c0538a730e6e 0x29e7b08a4b0066 0x1aec0b6c16d040d 0x15ac06c86208637)) (q (w 0x31cc3b182f914ae 0x1f72241c2d30166 0x1de41e183bb044e 0x1d141698a230ce2) (w 0xcc2d785b70166 0x3c9c6e58a608913 0x306408f89710912 0xb4c019859f0e7e))) (q (q (w 0x12264658aab0166 0x270c3bc85550dd9 0x136c16980b30066 0x16340e086010496) (w 0xdac1ba8a0b129e 0x12244fa82d70906 0x2aac45e85111836 0x234c41087c7151a)) (q (w 0x1d0446b88cd1196 0x2cc019859f0e8a 0x27747b08a4b05a6 0x2d043a04033814e) (w 0x27d40978a208497 0xfd40ce89710262 0xe8c505836b168a 0x29cc57785fd0f3a)))) (q (q (q (w 0x3d8405389dd0066 0xce059892f1496 0x29e1d983a90ff5 0xca059c3d10825) (w 0x3c82019c92f0a96 0xb4c49780330cfa 0xcec5f389dc8067 0x24bc019833513ea)) (q (w 0x319454a40339ec2 0xb4e18d87808263 0xc6e3d185931d99 0x1902241c0ef1019) (w 0x1acc61a84898e26 0xa041448640892b 0x44400787d48aab 0x130c25c86f0801f))) (q (q (w 0x12e60d68b468223 0x34322fec5cd157d 0x1a443b046218f2a 0xe2c3d18d0e8c5b) (w 0x19ee3a487608ce3 0xc9439e873914cd 0xde411e88288cfb 0xd9c0ee82fc86f3)) (q (w 0x18b61b6862c8cff 0x244a340c79f1609 0x11aa2fec91d0bfa 0x37b23a4c66309fa) (w 0x16fc78847d589ea 0x20a61af867a901b 0x192a417c0331955 0x366419148358432)))))) (q (q (q (q (q (w 0x94241fc71f0e86 0xc941e483cf03aa 0x1bb2486c0330646 0x29b225bc4b7097e) (w 0x34f225fc673176e 0x1aec3c0492f8e9a 0xf4c4c38b38929f 0xd8c17649718066)) (q (w 0xe9c1d887f685db 0x24cc6618abc92fb 0x2ba4e1c033122e 0x1d7a057c15f02b6) (w 0x1e84501415f8e2e 0x1e8c52849dd8f3e 0x75c0ea832093eb 0x1e5c3ca8a029417))) (q (q (w 0x288c4fa8a109447 0x28f616c87c893eb 0x292e39c83d30f15 0x295e4ea879f13bd) (w 0x26a2530c7270c5d 0xb7a535c7350da6 0x1d0c3c341098212 0xf3601983cc85bf)) (q (w 0x25a128c03304a1 0xcc1e540978066 0x29be0198bb08797 0x2f72539c03317b1) (w 0xcc1c24abf8066 0xe060198380870b 0x2fc2577c0331735 0xcc6284b458066)))) (q (q (q (w 0x2ec60198bcc9737 0x31b25e6c03318c5 0xcc5644bd98066 0x2ca60198b289593) (w 0x31e259cc0331671 0xcc0944bdd8066 0x2f9e0198cc28253 0x33725cfc033173d)) (q (w 0xcc6514bf18066 0x31260198cb6981f 0x289a618c0331861 0xcc00b4a278066) (w 0xb0e01982c2802f 0x2c8a619c0331865 0xcc00e4b238066 0x860198020803b))) (q (q (w 0x36fa4e8c03313a1 0xcc7094c4f8066 0x318e0198de298a3 0x22632c0331c5d) (w 0xcc65e40098066 0x31e60198e4498db 0x36925dfc033177d 0xcc4c04ca38066)) (q (w 0x32ae0198f169303 0x2c0265bc0331c79 0xcc78a4b018066 0x266e019899a997b) (w 0x244a019c0331769 0x230a5dac9270376 0x46c18f4cc3802e 0xeae1d587fa99bb))))) (q (q (q (q (w 0x16ea69ecc831119 0x16ee6c787dd076e 0x1aaa2fec5fd1269 0x17fc3b584fd09ea) (w 0x23063ca874f1182 0x366627a84ed1a6d 0x5c010801d1155 0x1e743cd8a4c9b4b)) (q (w 0x378e3328f089b7f 0x330a709c3870799 0xf32661c021003a 0x387e2088415057a) (w 0x19ac0f4869b0c61 0x7a434d86369c53 0x75469e469b8cd6 0x7c0eb80150036))) (q (q (w 0x38be1bf8b009a7b 0x38f600b802110c9 0x39161e68b010825 0x105420883c91601) (w 0x2f9c5808c809d9b 0x942640cecd06fe 0x60c79e43e787ce 0x94417483590642)) (q (w 0x1d92019c7390066 0x1c5c17b4ed786d6 0xd741b387fa9ddf 0x3c2677787629de7) (w 0x1b44655858f1e21 0x1cd44d48d0d0da6 0x3c563ca874f122e 0xc1a47dc1ad11f5)))) (q (q (q (w 0x188a78bc1d703a6 0x19bc73d4f218c1a 0xcf4199891c9e57 0xb3433782369e63) (w 0x189e34286269e6f 0xc9279ccb391c49 0x2c5a617c1d5185e 0x2c5e1f18b390702)) (q (w 0x387c1be838d1c89 0xb04128437d8f3a 0x7044b0438d856e 0x17f44994e1f836e) (w 0x39160f68be48bfb 0x3cf61f083db04a1 0x2ca7a4c60d1e19 0xaf401940b39c5e))) (q (q (w 0xce1e9840f056a 0x110c0be813908f5 0x1ac41ea404d809a 0x82c04d80648887) (w 0x8400e80229c5f 0x3b44594f51802e 0x213a076c91101ce 0x19bc387484f8e8e)) (q (w 0x77417b4f5389fa 0xb043844f6186ce 0x38f27b1c6650d8a 0xf241284e3d803a) (w 0x3da61718eb89ecf 0x199c75c872f1319 0x3db614082069ed7 0x3dbe45586671319))))))) (q (q (q (q (q (q (w 0x3d4a7b8c2111e01 0x3dce165866f1e06 0x3dd60e98d731355 0x3b327bbc20f19b9) (w 0x2ce3d181bb0166 0x3bec3368b010471 0xaf41e54efb83da 0x3dee58081289ef3)) (q (w 0x3d9a7bec20f16d9 0x109c7b74f67879e 0x2cdc08a88b29edf 0x2fd45cf8f3d1eee) (w 0x245c4998ce91abe 0x1df2674c91305c6 0x9b40fe4f7f8d76 0x3e061198085017a))) (q (q (w 0x1cf47878c591ba9 0x1df477483f29bab 0x1dc27f8f809dd3 0x3e0e27986049f03) (w 0x283a5dfc7a5177d 0xfca7c2c7a50f3e 0x1aec3774f879ab2 0x19ac34b8a609f13)) (q (w 0xd544954a619c86 0x8c27c5c1ff0422 0x3c427c6ce2b03fa 0xee43fb4f8f8b82) (w 0x2f3415a8b9a9f23 0x31643234ecd9d9a 0xc7c14d8c589f27 0x8447b58eb91cfe)))) (q (q (q (w 0x13d4218846c9cff 0x2fd44868c0e8863 0x3ca45a24f6b85c6 0x7947928d6c9f2b) (w 0x3e561718f949e4b 0x3cda5fbc1e917ed 0x1b243234f3780ee 0x9445e7813c9f2f)) (q (w 0xadc1058236827b 0x1dac25486049f33 0x1d3c3ca85cd13fe 0x3e6e3cf8e428c0b) (w 0x3e7634b866b0c61 0x178a5abc66716ad 0x10fc29a4f9f8902 0x6f60de840c9f43))) (q (q (w 0x3e225f7cbef182d 0x1c5c3be4fa39ab2 0x2d5e0388b569f4b 0x1ade35b82010c81) (w 0x33fa7a0c68b1e81 0xa143be4fa78e26 0x3bc62c98ef09f53 0x3b325f8ccd317e1)) (q (w 0x1cd44d44cd38382 0x10bc31b49a98da2 0xecc7c34ecd8d32 0x3e261528f889f0f) (w 0x18da7d5c6b10bc1 0x3eb633681ef086e 0x32b27d7c7210c65 0x315c2114e739ce6))))) (q (q (q (q (w 0x886147822098af 0x187a147c2a10de1 0x1ed44be4fb185e6 0x3ece1f0832892fb) (w 0xdf27dac4f70e21 0x754118437d8382 0x80c6e44fb783a6 0x36e61518db89f73)) (q (w 0x147616b832b0a39 0x2b121d5c3a50755 0x396a7ddc593070a 0x3e5c1284fbd876a) (w 0x3cf4194872f05d2 0x9741bc4f978e7a 0x1a7c7b3840e9f7f 0x1d3c0194fc18596))) (q (q (w 0xe143b740339902 0x29ac2bf8caa9f87 0x245c3a78d0d1e2a 0x244c1ad8c1e9e2b) (w 0x74c7ce89a6983f 0x10547bc84109f3b 0xa445914f798376 0x7260e483cc9f8b)) (q (w 0x1d3c3c484d31a19 0xc843db8e689f8f 0x3f2e14c86dc9f93 0xf327e6c6c70bc1) (w 0x1d443b74fcf8d3e 0x3f4e13680b89fa3 0x3f560e5869f1671 0x3e9a7ebc6c70e1d)))) (q (q (q (w 0x1e043bf86bb0d72 0x3f3c38446b9925e 0x3e9e63686c50396 0x3f3e21b81f50c65) (w 0x266a7ecc2b5081d 0x1d44631842f12c6 0x3c024b1c6310c5e 0x2c0411b4fdb85d2)) (q (w 0x1c9c4b14b3f967e 0x258e34b8c8b1ab6 0x2912285c6d30a15 0x1252645ca4d0cb2) (w 0x326224acb4b1556 0x192a64cc16300fe 0x112c2f04f939f26 0xe3c1e6850a9fbb))) (q (q (w 0x19a44b1450b97ce 0x3f7e4cb8f6692c7 0x282a4e0c6551381 0x8247c64fe187a2) (w 0x296432b8a529f1b 0x356e6ad8c629fc7 0x35227e6c44b1f99 0x1a7c7b14fe5865e)) (q (w 0x2eae2178baa9ec7 0x1dba7ebc4ef1fad 0x1a7c1284fe78b0e 0x1d4c6d687731fd3) (w 0x3aa27f5c76f0e4e 0x1b3c3834ea98d8e 0x3fb657b8bfa8e0f 0x3fbe1d78b8507ea)))))) (q (q (q (q (q (w 0x1dc27f8c1a71291 0x316a7f9c7510b0e 0x3fd63bf877b0752 0x9421efc3df07cd) (w 0xf9e39387531b5a 0x32da32ec65d1cc5 0x1b745fe46d38da6 0x36b62e585fe996f)) (q (w 0x166c3b54e6389da 0x12a44ff4ff78d46 0x32de7e38cb69ff3 0x20327fdc34d0735) (w 0x3fe43b54ffd9f8e 0x3ece10b8fb29ff3 0x86a7ffc2a51de5 0x3fb45e4421b8d6a))) (q (q (w 0x3ece39e8fb29fdb 0xb5c1d78add05f1 0x12be01f84ae95bb 0x3b326bec73b1af9) (w 0x198c7e64ecd8cd2 0x314e3ce8c529f9b 0x3e7226fc1b709bd 0x198c7544f9d83b2)) (q (w 0x32d632b8cb49d53 0x30ba122c6530489 0xe0409e4c2f83ae 0x2efe0e08bbe827b) (w 0x29ba7d3c79b1f4d 0xc344bc4a6f9e2e 0x3d063398f4092f3 0x3f02127c673049d)))) (q (q (q (w 0x19d410d4fc18f42 0x303e78b8c0e8437 0x20fa565c2011595 0xcf425c483f8e56) (w 0xce3cb80328973 0x2b7278ac7351e29 0x6fc7c04add8656 0x2f7e6bc8bde9f03)) (q (w 0x148a67fc67719fd 0x3c42cc83050e62 0x1e5478a4397872e 0x34345358caa9af3) (w 0x17042bf85fe94d7 0x1fa63f481e09a1b 0x1dbc3b987531fd1 0x13bc367870e9e2b))) (q (q (w 0x3fa62da8fbc8d9f 0x3bc45f58c691f1d 0xca2778c593036e 0x1b7a7c7c71f0e56) (w 0x38bc23985e10996 0x132e229821300ca 0x5a717c2610ddd 0xfd2800c4f509da)) (q (w 0x6bc4884fed9fda 0x27044df50038356 0x15fc2e08602937f 0x2e8e2768ba29383) (w 0x4016390872f0645 0x2ce2803c4530845 0x3d8e3c981cb1ec6 0xe667b181d90731))))) (q (q (q (q (w 0x3d8e52e865514cd 0x40264eb865513b1 0x246a57ccaf9148d 0x1954495500b867a) (w 0x3484128500d9252 0x19544ce4d21973e 0x1b1464d500f9332 0x326e0ea81d9135e)) (q (w 0x740108017084d 0x33c66788fe2a023 0x26627f1c7270edd 0x3752809c9a70cb2) (w 0xce480550158536 0x277c32b89d8a017 0x40662df8deca02f 0x19fc17e81df0009))) (q (q (w 0x406e3a889fe800b 0x407607485151649 0x1c3a80fc50b1579 0x10429450218d92) (w 0x409621e8c072047 0x3fac5f384072041 0x1cf427e8b050cc6 0x2a9a813c7a30b16)) (q (w 0xc924f4c74f13d2 0x2442814c1d703aa 0x1e4c5284f579eae 0x3ffc1fb502b8f3e) (w 0x2e227ffc0a707ea 0x2ea816c6110cbe 0x3d4291502f898e 0x1d4428988df1d0e)))) (q (q (q (w 0x10447e28414a063 0x40ce2a489189f8b 0x8c4715826f03f9 0xf1e11e83c6a06b) (w 0x2d92148c29104a1 0x2d961088f9709fa 0x40de58281871585 0xbac4c68e87200d)) (q (w 0x3cea803c72f0e62 0x267c0ba8771007e 0xfe2c581b701de 0x267e1658fc10e21) (w 0x191c4c68ca918b1 0x1cf43b78fe30e56 0xaa40534f3b8422 0x18440f78c069f83))) (q (q (w 0x109c211898ca073 0x3cf40f38e36931b 0x38de08d8115131a 0x1b4a80ad0151e5d) (w 0x162c3ca8fbb13d2 0x1cc467b8e748da7 0x3f041fc4cf78e56 0xdc43fd4e7587ea)) (q (w 0x3f846174fbb86c2 0x30bc2858032985f 0x1ca471f450b8e7a 0x29aa34ec69d1a5e) (w 0x1d3c39a87950b9a 0x39d411d8ef294d7 0x65c4884c2f9ffe 0x1d6c49a85fd0da6)))))))) (q (q (q (q (q (q (q (w 0x132a73ac917123a 0x132e333811b00e2 0x263448880c51821 0x141c17c8e8706d2) (w 0x263238dc9170e36 0x244401f8c11a03a 0xfe48b835b06d2 0x40e473885151319)) (q (w 0x3bc6084ef38cce 0x11cc2cf8fa09823 0x23e427f80770c02 0x219c60889110352) (w 0x3bcc59a87411196 0x245c26588e10e36 0x1c6e33381910b16 0x11cc21a84530841))) (q (q (w 0x13fc03b901d08ea 0x67c0cb88f91222 0x3b1a608c667122e 0x1c6c7798b2b166a) (w 0x247460889130996 0x39d43ba858b122e 0x1a062c581910d02 0xab40ed8dd90465)) (q (w 0x2cd446d82fd0542 0x245c2658ef3007e 0x199c498858b0422 0xa847c088f8807f) (w 0x402c59a88c9168e 0x3bca38dc3b51262 0x24426eccf0f08a6 0x244c38d8a3306d2)))) (q (q (q (w 0x1d0446b87c7007e 0x245c3338dd9166a 0x1a042c5891d0422 0x40cc2a4891b2016) (w 0x40dc489403f8eea 0x3fb41d183b50652 0xd6c56190070b3e 0xfc3cf86651fd6)) (q (w 0x2474108873d122e 0x246c80586810b16 0x317a01fd0330a92 0x1ff417c8005009a) (w 0xa943f187c710ce 0x236c46b88cb0552 0x1a8c4948b350e82 0xe6c78883410922))) (q (q (w 0x17242df835b1222 0x1b4c4f489310b3e 0x1e546bc8ea5158a 0xfc49a85fd0732) (w 0x2484819875b0d02 0x246c4968917123a 0x15242c5891f2016 0x347c2e08568807f)) (q (w 0x1cb478e8e991e22 0x23842f086470e4e 0x3ecc5d184cb0dbe 0x199c60890071226) (w 0x84439e89170322 0x1363ba80f70b16 0xda41508f811221 0x20e447c83f507ee))))) (q (q (q (q (w 0x1d041d188d7168e 0x37648038b350652 0x245c498804d0cce 0x40cc48e82110e7a) (w 0x15242c5900b1236 0xed47f6404d81ee 0x2d940c889130683 0x3fac1ad852f160a)) (q (w 0x245c026879f0cca 0x246c819891d0e7a 0x3dc2a4858b2016 0x2ce41748328809b) (w 0x2b1436989e90736 0x3dc02689350f2a 0x1cf448b858b007e 0x247c819891d0422))) (q (q (w 0xb6417c403f8a92 0xe662a38926809b 0xc8201fc549007e 0x3cec640900707fa) (w 0x199c81387a30b16 0x1cf448b8547124e 0xfc295850b0422 0xfe8198549123a)) (q (w 0x3d21cdc4ff08e9 0x14a439485151d9e 0x10cc3d1858b1ce2 0x142e07488c28997) (w 0xfe22fec0e91811 0x1a061b382fd04aa 0x23dc1ad8d170efd 0x23e238dc821154a)))) (q (q (q (w 0x6440d48867944a 0x3bc448883691fda 0x251428e89130a5e 0x249c2c5832f05ae) (w 0x2592512c3af0a8e 0x40747788e871856 0x24445ab87290e86 0xd6c1b481db0ede)) (q (w 0x2cac47b8fe515aa 0x162c51288191042 0x2b12512c547124e 0x162c48b8a6b183e) (w 0xd9c1548adc954b 0xb4e6bd82d296af 0x1d040ed902d1669 0x1f1c5a08b6595aa))) (q (q (w 0x302619788f711e2 0x2ebc087852f05a5 0x2d92087c3af0a3a 0x206440b8b2b1196) (w 0x24c45ab8c09021e 0x24b431c8a250f3e 0x249c5528935065e 0xfc48f89190a8e)) (q (w 0x3c42087c5491236 0x2ed471a89c118d2 0x1e8c169c5e51226 0x16d41e0871a9383) (w 0x407c49a89c1143a 0xcbc48b87a30b16 0x43c2a4891b007e 0x3d5a01fc5490732)))))) (q (q (q (q (q (w 0x3f0a087c35b06d2 0x2854550471b8b32 0x28562cc8b250a52 0x1082512c47d1f3d) (w 0x10e4247801d0042 0x7047e2443d887a 0x2852550c3910f46 0x216a50ac5990e3a)) (q (w 0x4140804aa585ae 0x11f424085da8203 0x2d5e2c58a6a8bb7 0x24843d787d301c9) (w 0x192c333891881cb 0x33223e9c4530432 0xebc5d7852f03fe 0x2aac3e9891d0a3a))) (q (q (w 0x1d0446b88cb1042 0x2cd43d1891f2016 0x10b47888ea91432 0x1c74391872d0a26) (w 0x162c4688e4108a6 0x3642a3892711c2 0x24d448b891b007e 0x16fc21e452f8a92)) (q (w 0x231c7208a190b92 0xe6448b87951af2 0xfc06c85490a5e 0x1dac1748c00807f) (w 0x14be7c783290ede 0x723e9ce7f1361 0x3a625b2c4a50992 0x1ff46d34c018842)))) (q (q (q (w 0x37407187ba9813 0x349c75f4c119f76 0x307e34b84330cd2 0x148262fc0e31349) (w 0x78a664c5830a26 0x1cc419040298052 0x7941814d178e46 0x8fc12183ea9a4f)) (q (w 0x434082891287d7 0x109407a85269af3 0x123c0108017003a 0x37226d3c6a3087a) (w 0x16647674dc983ba 0x29843a8843c9bb3 0x12b42944a619c86 0x2a9e3a78aa713fe))) (q (q (w 0x390600b802101e9 0x3ab273ac7290a41 0x2f9c78a4ecf8b7e 0x3bce2a489269de3) (w 0x37ca787c4ef08e5 0x94278ac5830b2a 0x1d4c5fb838d1436 0x286e33586970e4e)) (q (w 0x40d25fbc3d71d69 0x162c3a88e3f0dea 0x38fe06f8fe48deb 0x3d4c2f182990de9) (w 0x152416981771586 0x162c77882cb0a56 0xb2c3378f8c8deb 0xe2c1814f3b847e))))) (q (q (q (q (w 0x20327abc1d303ae 0x162c56189351c22 0xcec19e89cc901b 0x16fc0b48e409f03) (w 0x162c7088ac5118e 0x39062a488b2918f 0x7127cfc549123d 0xadc1668b23070a)) (q (w 0x398c26989af1ea6 0x162c5828ac3039e 0x2c8e50d8a60870b 0xf236bc6d717ed) (w 0x145472b80f50532 0x2c0455388ff0e46 0x27a448b83cd17ce 0x2b1c562837f1cd6))) (q (q (w 0x39c201ec5490b16 0x2b1c01e8da70a26 0xdfe2c58ea51cd6 0x2fde2ff81bb0bc5) (w 0x1d6c36b85491385 0x13b42ff49c38b16 0x3e8636e878c9caf 0x3d27e0cea71ff6)) (q (w 0x5a450a4fc3818a 0x1aac71d4a1598d2 0x27fc395838b1a4e 0x13d42ff4fc58b16) (w 0x148c1ad8ef49fc3 0x1ca474c4ef58ede 0x3fb6370870c9fd7 0x3faa6d6c4f31b59)))) (q (q (q (w 0x162c71d876f0c52 0x369c4358e988c53 0x1092435c58b087a 0x3fdc00e8da7891e) (w 0x3a6480e84830e52 0x21ae2c5843d10d6 0x34824d4c5c91351 0x198c7eb4af395e6)) (q (w 0x3fae2168df29faf 0x3c027fbc5471379 0x39d43b742198432 0x3ffe6f3897e9ceb) (w 0x401e0ae815b05f9 0x110635a844107a9 0x2a0c3bd82890d85 0x1acc69d42898e2a))) (q (q (w 0x1dee01680e48e2b 0x11ba541c4f11691 0x2e7a237c66d0866 0x1ce417183951e72) (w 0x3ddc07588b29693 0x222279ccce719d2 0x2c4a813c07100ea 0x40de1c58fdf0f42)) (q (w 0x35ca81cc66d1711 0x1294317503b83da 0x195c49844a58952 0xadc810503d9256) (w 0x5c212502195e6 0x3c967928f3ca07f 0x2cfe59f83c91fb5 0x3f6e81681ed007d))))))) (q (q (q (q (q (q (w 0x6ec3a886cf0bc5 0x410658c8ac70576 0x3c4234ec58b0d39 0x244c6d690439a1a) (w 0x4116082851c9b5b 0x2fca823c7190aa9 0x16c2354bf38a26 0x77467f504988ea)) (q (w 0x24bc2228281040a 0x214c6568d3b1cb6 0x183435985b5143a 0x233444888d71042) (w 0x28764658aab1696 0x1c8c5f383fd1c49 0x231c37a4e258e62 0x2c1456190410d9e))) (q (q (w 0x247c77882cb0cde 0x151c29589dd122e 0x1bd61cc858b2066 0x1102463c4e30dd9) (w 0x28764658a1d1696 0x10c7438e251ce9 0x227c7c550419902 0x1c7c41f832511e2)) (q (w 0x14540628d2f13fe 0x2a8448e904101ea 0xbbc50e8741065e 0x24a449689171242) (w 0x162c67b89310d66 0x24d44e085b51432 0x39d201ec7a3007a 0x20fe7e2838b085a)))) (q (q (q (w 0x247c3d1803d1236 0xe642c586f519e2 0x162c41f403da066 0x152401e46f58f46) (w 0x11761b4845c807b 0x14ce42985331cb5 0xe163cf83851019 0x1a7427e8e632085)) (q (w 0x6dc23e8fc0901b 0x27a430285cd13fe 0x162c3a78795158a 0xebc299851c8c0b) (w 0x25144898605126a 0x24a41f682ef05ae 0x3f844ff45339262 0x244c3a787950b9a))) (q (q (w 0x162c1d783ad126a 0x95401887e88c0b 0xd6c7338d7107e6 0x162c7528ac50d06) (w 0x16d40868dbc8fd3 0x214c2968e5a821b 0x13f40868dac907f 0xfb43cf83850d3a)) (q (w 0x22ca086c3330b16 0x11c28a894581e6 0x1e543f488ff154e 0x246c084883f126a) (w 0x43449885330c0a 0x20844488b4b1556 0x235c46688cb1072 0x40cc19989290e82))))) (q (q (q (q (w 0xe642c58921007a 0x1e7c2c5880c8213 0xb3438d81c4821b 0x1ac43a18f53056e) (w 0x2c141f687811856 0x1e7c2c58ac30b3e 0x82479b4533876a 0x402c1cb8af3038a)) (q (w 0x14cc4788b410e82 0x2474582810d1226 0x40cc3cf8385122e 0xe642c5803d07da) (w 0x2854753410d8212 0x2ce44ff8cb71692 0x1e5439c8ac513d2 0x245c48e89350e9e))) (q (q (w 0x162c01e83ed2066 0xe1608681090732 0x33fc10282551969 0xa0c09c8137049e) (w 0x24440cb818102fe 0x402c2228531072e 0x22f43a088530882 0x1f8c4488b41113e)) (q (w 0x23dc47788f111e6 0xed42da8fe91b76 0x1834498892d1242 0x93c1548cb482ff) (w 0x32b469d8445040a 0x2aac45e88530882 0x1acc46588d31696 0x402a0c0c3b30752)))) (q (q (q (w 0xe8c0c087411e72 0x24c448e892d1242 0x2aac41f41819226 0x3c9419242839696) (w 0x1c408d820f1eee 0x339c67480eb1166 0x232c3a0900b05c6 0x5fc48981810506)) (q (w 0x24a448b891d1262 0x1d6c084810d070a 0xf6806803d2066 0x42627784f7002d) (w 0xf2086c41b1451 0x2c8c7cd403d8a92 0x5fe3718f9d0b16 0xdfa0c0d02b124e))) (q (q (w 0xe6449a891f1386 0xa0e2a389f50302 0x3f1c00b89d112c9 0x14542898f130f16) (w 0x1e5477a86a30e46 0x24d42c5874f1d4a 0x235c3e383ad05ae 0xe8c14183390e82)) (q (w 0x1ce47fe878a86ff 0x3a943ca86a3123a 0xe8c1bf89350e9e 0xdfe1cc9033007a) (w 0x24c41f982ad10cd 0x2b141ad83f50322 0xce43a088d71072 0xdfc49a87950b16)))))) (q (q (q (q (q (w 0xf40c082830732 0x60481e85472066 0x60601e90330a8e 0x247a141c9dd02fd) (w 0xe640c083c11382 0x132c820871c86ff 0x245c48f891d0f46 0xe642c582ef06fe)) (q (w 0xb4a1bfd033007a 0x1e8c5558e5b0b6a 0x1c74820891c85a7 0x232c3a0832f0996) (w 0x247c49887a305a6 0x162c141837f122e 0xf481985470732 0x5fa141c18105de))) (q (q (w 0x6dc5d1417f8f3e 0x2eac81280f51e22 0x1c74664872d0a2a 0x162c219866d1ce2) (w 0x5fc4988fe91226 0x1d044658aab0732 0xf481982830672 0x249a0c0c18105de)) (q (w 0x40e2141d03d02fe 0x7b4169ce710e5a 0x6041cc858b1236 0xf481985470506) (w 0x172480c403d8a92 0x152401e892a8303 0xa0e278846c807b 0xf21bfc5490731)))) (q (q (q (w 0x199c69f4385807e 0x261a222c72d0e46 0x13f481044cb9eae 0x3d62298c6670f3e) (w 0x2382299c2110e7a 0x181646884451e2e 0x13b447f8eed16b5 0x1c422284730bc2)) (q (w 0x22cc29884530426 0x181407580f3122e 0x40cc2a486670b16 0xdfe1bf803d070a) (w 0xdfc01e8fdb1fed 0x32f4229846a8a63 0x39c466480eb084a 0x7d4298858b1c62))) (q (q (w 0x18bc7ed86a5070a 0x40b4219865f03a6 0xf601e837f0c22 0xdfe15987b91001) (w 0x1ae21c2c3a31e01 0x12ac3554531969a 0x313439486d48c0b 0x199c32546a38e7e)) (q (w 0xdac5e846b9889e 0x20062e28dca8fd3 0x1d02406c54b1259 0x10d4632483f919e) (w 0x3824224886790c6 0x386c2888c190daa 0x26844068a490b8a 0x29c44f98a3b0e7e))))) (q (q (q (q (w 0x5c01088629383 0x144429d4863803a 0x276c7168a089387 0x1cfc22489c293eb) (w 0x306250ac9f31476 0x38244334a1d823e 0x1cfc4d085111832 0x28ec39f89c31c36)) (q (w 0x103a433ca1513e6 0x3be44314a158446 0x6741da87e8954f 0x15ac2888ae88fd3) (w 0x2b944778a8d097e 0x218c33a8aa714da 0x219c2cf85c30b7a 0x292225fca3b1382))) (q (q (w 0x3c1a25fc4bf101a 0x169c2f9480d898e 0x218e3418e2c8b4f 0x1ed4428857101c9) (w 0x15f430040e59242 0x77410d48518b82 0xefc1008e7290cf 0x4a41bd8c629383)) (q (w 0x2bba094ccdb17b2 0x59c0a44aa78e42 0x59e0c180cd06a2 0x1d4427e8e711ff1) (w 0x15fc2ff85130afe 0x2bce12681488307 0x2c8e19d832f1239 0x28025a4c3691465)))) (q (q (q (w 0x7643994b4d807a 0xcd44f24b5b83ae 0x67447e4bab867a 0x66c48248fd835a) (w 0x2bca47ec8fd12c2 0x16f40c14905803e 0x7f25ecc7a315e7 0x18ae11b822f0c56)) (q (w 0xa7c36c8f9b1e75 0x30f431580710142 0x101c5f38209166e 0x1dbc3b5838f07fa) (w 0x2c6424387390e7a 0x2f643d187510afe 0x492050c1c30376 0x30f4175862b00e2))) (q (q (w 0x2f9c1048b370642 0x1dac1c783fd080e 0x40c2315cb190ede 0x26ea615ce710c26) (w 0x1e8c5ec81bb0c56 0x30aa315c7510afe 0x2c64315803f0a26 0x18ae3d187510afe)) (q (w 0x284615d0331375 0x292a050cbd90c56 0xf44c8462b8b7e 0x26ea050cbd90142) (w 0x2f643d189911902 0x1d446ec803d0142 0x3cec77840a18f46 0x2f662c587a3206e))))))))) (q (q (q (q (q (q (q (q (w 0x31fa632cb01081d 0xb443db83210e3e 0x7cc7b3840f1ab6 0x35cc171838b0f46) (w 0x26063ad8f751302 0x19c64c0858b0ce1 0xc9411f8d93043d 0x6439f8119121a)) (q (w 0x260601e89bb05d6 0x234263fc4490a75 0x336e2888e9301ea 0x26042c58aa11376) (w 0x123a4c0c671007a 0xe440e084ab17d6 0x26447a58cdb0b16 0x2604550c7a3003e))) (q (q (w 0x19c6050803d0ce2 0x39c24c0c5c31cad 0x1e8c2c58c811c4a 0x1d4c7b38c6499d3) (w 0x33a471d876f0d4a 0x2843d1903b1542 0x31962c58671007a 0x1aa42cf8e571b5d)) (q (w 0xe8c7b38aab0efe 0x2c043a0840f1196 0x1dbc52187430ea6 0x162c05080331c76) (w 0x2f6451f86590f46 0x319451b86711322 0xce01e89250676 0x7f411784690a41)))) (q (q (q (w 0x82459b8f8d187a 0xff42038be71c4a 0x162c4e98033071e 0x26443d18c810166) (w 0xce632803d0ce2 0x265c7ef8fd91a41 0x1e8c4c880330716 0xce2c58671007a)) (q (w 0xe2c81b84ab1f89 0x2ce3d1875b1eea 0x170c1fe84ab0041 0xbac08c8e1b0646) (w 0x2a846698c8119b6 0xcc39f8f4b0166 0xf405087a318ca 0x2cdc5f340338ce2))) (q (q (w 0x170c63f40a187fa 0x386c70084248167 0x13b422480b31c12 0x3dfa255c5c30e7e) (w 0x170c71946718786 0x108465187488d53 0x8400b8ded1b4a 0x1cb43274997803a)) (q (w 0x3d2a550c73b0a76 0x171c0914bd98842 0x31fe2c5898098cb 0x1e8c5798c01003a) (w 0x150c0dd81229803 0x336e00d848f0d52 0xcc66d85111801 0x3452600c7a315e6))))) (q (q (q (q (w 0x3be46004cdb8e3e 0x2bcc01080171803 0x440914ce98f46 0x33a43d18c7e99ef) (w 0x15042af85de99d3 0x16145f9455f8a7a 0x10cc336863697e7 0x1b4422a8f0499ff)) (q (w 0x48408c84209a2b 0x34ee1ba8e3e9a43 0x2a4634686851521 0x34fe1b6835f0b55) (w 0x3aca3c2c7850dbd 0x17143104da5867a 0x1d3c3d546218e6e 0x2b823d5c7730ee2))) (q (q (w 0x16242904ae187a2 0x1cc476a4dad887a 0x7d46488c069bb3 0xe1c1bd8f7a9923) (w 0x11ea704c9b51ef2 0x46406b4e258ada 0x14ea06bc51905d6 0x14ea718c7250e62)) (q (w 0x21fa71fc423084a 0x18861d183af0c42 0x92c4718ec11b11 0x39ce2e081828497) (w 0x1a563fe88af0d29 0x3026e1cdc31061 0xdac0604e9386d2 0x3bd61748c629d67)))) (q (q (q (w 0x8ba782ce690826 0x86c3764f1383ce 0x3ce606281249e4b 0x76c38b88630c6d) (w 0x218e1b582fd05f2 0xb8c7ca8d271ecd 0xf44e94f3b9b2a 0x3dd61658fb69eb3)) (q (w 0x111c7bcc83b0fed 0x399c65a84b704aa 0x7640ea8c929ef7 0x3e6e1b583f29927) (w 0x1d3c7e0c51116b5 0x1d1466a877c9f8b 0x3f6e2508e809fb3 0x324a560cac10b71))) (q (q (w 0x15ac3b24c93889e 0x21927f4c5291fbf 0x6a41594ff78cde 0x10a430d8fe89ff3) (w 0x3f1639b8fc48c37 0x2e227f4c4bd0fb9 0x3ff60ec81d30cd2 0x15f42c484ed091d)) (q (w 0x319a80cc6030c0e 0x16fc2478c678b12 0x40663ce90190b92 0x40862c487a51609) (w 0x21b2815c3c11e4d 0xe2c7ff5031982e 0x74c6114fff92fe 0x18c43568c2383b2)))))) (q (q (q (q (q (w 0x75c6f483068d5b 0x256281dc1d30036 0xebc1da888d1b36 0x6c00a81d7003e) (w 0x1ab26cdc3a303aa 0x1ab60ec81d30482 0x41064bf8de90611 0x2a8a821c3b91b3d)) (q (w 0x152c48b4aa3865e 0x41363368864a097 0x38763208e1d0c7d 0xcec827cfff130d) (w 0x6ec6375051867a 0xdac1b7904098df 0x74c00d81d706b6 0x38ec3028e74a083))) (q (q (w 0x414446d46058b16 0x10cc3025053922e 0x1b8c829835b1e96 0x222c82589950482) (w 0x8c48b81a7007a 0x6c00f80150cae 0x8bc2348230a0ab 0x222c0ea81d31e96)) (q (w 0x6c00f8015007a 0x41540e9c2a112f6 0x261282ad04b132a 0xfd44188aab089e) (w 0x3f147e089af1b36 0x245c0d3905103aa 0xf4445873b0046 0x261600d801f002a)))) (q (q (q (w 0x18a421e84550c95 0xd6c7a5860515e6 0x41544ce873b130a 0x7640ea82410dc6) (w 0xf4445904b132a 0x132c00d801f002a 0xf42b2888a8997 0x162c00d801f002a)) (q (w 0x2672302d04b132a 0x366c54a877f1e8e 0x3b943b8871f0e86 0x404c3a088cb1556) (w 0x1b8c2c58f4b0c0a 0x26bc01e888b0482 0x21bc48b90510f2a 0x412c4ca84cb0f46))) (q (q (w 0x18a600a801f0036 0x22ac32b81d320a5 0x69c314835b130a 0x132c3d1886f122e) (w 0x6c011904b132a 0x404a0e9c015003e 0x2662265c6510d5a 0x1d8c639856b0aca)) (q (w 0x1ab62be86028c53 0x1d641ff83fd0b7a 0x34f439f8b5b1416 0x5400f8335111a) (w 0xffe288824d0036 0x233454687430c51 0x1b8c26589ab0e82 0x26bc3a28628930b))))) (q (q (q (q (w 0x2334546835b0e6e 0x265448b83ff0e82 0x904126839f2096 0x1b8c0e984cb1356) (w 0x132c4c28b5a8997 0x2654288891707fe 0x74c1cf835b2096 0x39020e9c241049a)) (q (w 0xffe00d801f002a 0xffc44581d31bcd 0x74e00f801b002a 0x10a4265c6850495) (w 0xab40d683f88c53 0x25ec39d86b8930b 0x7640ea8657133a 0x412c6c3899483b3))) (q (q (w 0x2f5c7aa41d383a6 0x26425ebc745075e 0x74e48b81d30a92 0x34f62c4857d091d) (w 0x18fc24d874710cd 0x38b44d1824b0c3e 0x22445468b4b1dae 0x233446586850c1a)) (q (w 0x34f42b2874110da 0xdac6e580b31156 0x262c43789171f02 0x14440ec81d31186) (w 0x1cdc2e289c3087e 0x3f144d5904b132a 0x7c00a83ff1116 0xf4c3c648678036)))) (q (q (q (w 0x2cc0dd86dd0246 0x6c00f90191b96 0x171460c8511048e 0x222c371879d0e6e) (w 0x6c00f801507fe 0x219e825899510ce 0x22ac43686b305fd 0x137c26d8dcb0aca)) (q (w 0x1f1c69d893b0b1a 0x25642e388d3117a 0x1d0446b88211dc6 0x219c4d789170676) (w 0x26540ec81d31186 0x541ff888b2096 0x26aa17fc01b003e 0x412c4ca82ff1802))) (q (q (w 0x7c00a83ff1116 0x15f473842ff8036 0x14445ad87591317 0xf44194424d849a) (w 0x9325adc73f023e 0x2654019873f10ce 0x222c17f888d2096 0x5400f801b07fe)) (q (w 0xf0c0298f7a849b 0x1acc7938853195a 0x3abc36f8c931156 0x2d2c44889a1048e) (w 0x234c45e88cb1556 0x75c0ea8b5b12ca 0x305c2b586851346 0x31cc1ba893b0382))))))) (q (q (q (q (q (q (w 0x2334546824d10da 0x222c0ec833b0e82 0x219c4d7874507fe 0x26ac0e988c30dc6) (w 0x5417f888d0066 0x265448b801f0036 0x47c5b541d7a096 0x51c5eb8959111a)) (q (w 0x2a3446b883906d6 0x1d044658aab119a 0xffc44581d910de 0x3e044618867135e) (w 0x540eb891703a6 0x2f6a126c01b003e 0x13fc03b81bf1d5e 0x24ec462897b0b26))) (q (q (w 0xed422e8b470542 0x91c0bb819d1b4a 0x235c41c904b132a 0x222c0ec886f0e82) (w 0x230c43389af07fe 0x75c48b81d31f02 0x26ac00d801f002a 0x164c6104247849a)) (q (w 0x13fc0dc82ff9276 0x12e41fa88c506d2 0x235c41c904b132a 0x222c0ec886f0e82) (w 0x74c7c088c307fe 0x7c00a81d7122e 0x256412689ab0036 0x1cfc44641d3848e)))) (q (q (q (w 0x5400f86211b36 0x13fc17f46218036 0x74c4628191034e 0x91c4ac86210972) (w 0x21bc48b824d1356 0x76443389af03ae 0x412c4ca83ff1116 0x74e00f80150036)) (q (w 0x2f620ebc4ff1841 0x171471f41d983a6 0x93639d88aa848f 0xbfe32b86b31fb1) (w 0x74c12343ff8666 0x12147a282478e6e 0x22cc0e9848b08fe 0x37cc2a58f108c43))) (q (q (w 0x37cc2a588b290cf 0xb5c1b58dee9343 0x2f5e7b78864968f 0x14ec2a08c651be5) (w 0x108c2458bd98a96 0x74c212847f090a 0x21dc74c8df297b7 0x195c3598fd90a96)) (q (w 0x122c5ed873b1156 0x109423f84850842 0xebc186833d03a6 0x2f5a5edc62110fe) (w 0x21dc1da8cfb0cae 0x167c08f8f4b12ca 0x152c29d85411be6 0xcf45ed888d0e7e))))) (q (q (q (q (w 0x121421184210916 0x21fc0e9842508fe 0x12142458f110c42 0x18ba5ebc1d308fe) (w 0x305c3418ad7209a 0x1d044668a8d0ebe 0x3a6429088770ad6 0x1084213854b1be6)) (q (w 0x11fc2458485084a 0x1ddc0e98657066a 0x22ac459873f111a 0x30047a247778e76) (w 0x34cc5558c8d10ee 0x1cec45588b317ae 0x11fc242848b0eee 0xcd43a088cb03a6))) (q (q (w 0x195c459873f111a 0x1b7a3bbc73b1156 0x2f6e32586450532 0x12143ba87770cce) (w 0x1b8c21381d30846 0x167c5724c2190ca 0x232c43b853b1556 0x1482632c7411d32)) (q (w 0x108c21089c30bea 0x17d60e98777084a 0x3e541908a1517c9 0x21942fa8bd905c6) (w 0x2f5c69984250846 0x74c23f848b090a 0x26843bb88b30746 0x74c245847f090a)))) (q (q (q (w 0x108c2108c648beb 0x1acc3bb81d3084a 0x17d446188b30676 0x3d1461088ab0cae) (w 0x74c23f84850916 0xb5c76145f59166 0x22ac39d8e3e8eef 0x2aac53f8f270b3e)) (q (w 0x17d40e9876311ba 0x15ac29049a18e8a 0xe2c43b89a1142b 0x34cc212842106b6) (w 0x11fc245848517ae 0x2bbc56b49a183a6 0x2f5e37186510cb2 0x28525ecc3351fb1))) (q (q (w 0x28560e984250842 0x2a346b681ed2061 0x3c9c7ec88ef136a 0x1cec5eb88ab0d66) (w 0x108424584270a76 0x109423f84850846 0x1d144d085f503a6 0x33ea4d0ca1510ee)) (q (w 0x18d40f68bd7136a 0x1d7c60b868315ae 0x167c53f88ef151a 0x122c2138a151342) (w 0x74c23f84850842 0x76443b87450bea 0x122c242847f10ce 0x2f6c45541d983a6)))))) (q (q (q (q (q (w 0x109c37186510cae 0x9340e984850846 0x219a126c7750cae 0x3f64433c8771d32) (w 0x108439d88ab0d66 0x11fc2458485084a 0x268612685f503a6 0x10842cf8cfb10cd)) (q (w 0x11fc2458485084a 0x14ec0e985f5049a 0x74c21284231342 0x230c19d8f10849b) (w 0x1214245824d03b2 0x21fa0ecc1d308fe 0x31d20ecc1d90c42 0x774777424d81b2))) (q (q (w 0x36ba2facc1b06e6 0x11fc24281d90a92 0x122c78881d30916 0x7660e9847f090a) (w 0x1f72310c2e315cd 0x15c41b283771f46 0x170c77048678af2 0x28562de8ee09343)) (q (w 0xe7a573c19f19b1 0xf5e1a6823f07ae 0x60a5ebc20f045d 0x3ccc57741838f2a) (w 0xddc3b04bdb88d6 0x320a610c7fd1e82 0x31961718cbb00be 0x2edc747886718e5)))) (q (q (q (w 0x233454686850e8a 0x234c45e88cb1556 0x31d619e892490cf 0xfc23d9c0db0f65) (w 0x20e430685551ace 0xfc64658b4b11ae 0x324e30685551c31 0x32b66f6801703b1)) (q (w 0x336627a8cbd0042 0x34ce4fd82d701a9 0x359e5958a8d1e11 0xddc2b885790fb9) (w 0x1148114de786ca 0x3a662198dd29c33 0x3afa15cc2b91735 0x17445ea4e999d32))) (q (q (w 0x30561b58c149d87 0x3bbe08b811d10fd 0x3c2648682e904a1 0x48a799c58915dd) (w 0x3bbc062873f00ae 0x36642a180b308da 0x3c6c2be8ca31a6e 0x29426ccc511135e)) (q (w 0x24d46cc8f458a96 0x3cfc21985650082 0x1914269853a9b33 0x134c29e4f478e76) (w 0x4646a04f6f899e 0x165c2c280169a83 0x1cec22a8c449ef7 0x16242be8016988b))))) (q (q (q (q (w 0x150c4cd4fc19c32 0x14442be85229f8b 0x404c76a8fc4a027 0x152c49a4fc58a22) (w 0x3f14811ca512033 0x40c62be8f449f8b 0x299c7b1860d1d05 0x1782741ca5d03b6)) (q (w 0x131c2698473044a 0x266c7418dcb0cce 0x10b429190311946 0x34844fd8935066a) (w 0x10a428889af1f8a 0x16f46514e83808a 0x26bc2a58a51085a 0x150429f8fc5926a))) (q (q (w 0x40c602285110e7e 0x11442a18c9d1335 0x152c43f8a51085a 0x1144f1893501d6) (w 0x412e6cc89c91d06 0x299c818860d1a65 0x3642148a5d03b6 0x412c6cc89c91d06)) (q (w 0x382c7e285409a67 0x3f1628889af0e76 0x1147e28f631a65 0xcec49a4d339b32) (w 0x1cfc79d4fc5a096 0x34ce7e28d32a063 0x81c32a860d01a9 0x1fdc40b87ef1b42)))) (q (q (q (w 0xedc1de880b04a6 0x2d9c56a82d703fa 0x81e19a81db05de 0x29dc53c8ec10c4d) (w 0x1d44059899a876f 0x1aac1db87710e3e 0x152c528842d1636 0x10a452e851103b6)) (q (w 0x17821dbce830a3e 0x3d8c11b84730dfa 0xc041db865119da 0x15c10389e303ca) (w 0xcd4023806100be 0x27ec49a897710fe 0x3dc6908eef018a 0x11474180d91a66))) (q (q (w 0x297453889af0852 0x358a103c9c91b32 0x21fc35c8559018a 0xdc02b82251a6e) (w 0x11ac23884ef09ee 0x1cec6c9844f1b96 0x8963288ced1ec6 0xede23584fd1e89)) (q (w 0x1ae611f8b5d101d 0x118c35c8e0303f9 0x24d443f83b7089e 0x19bc288803700e2) (w 0x7f41318236876f 0x1ae60ff887f1c06 0x21046b38fbb12a9 0x10ac4f1856b0b0a)))))))) (q (q (q (q (q (q (q (w 0x1ae401281eb1c32 0x190c1ea849d050a 0x22445a586230c3e 0x29e43a088cd1196) (w 0x299c69b860d1992 0x1124227845109ee 0xedc2388475087e 0x14440ed8a710cde)) (q (w 0x2724103822514ba 0x10429243b79b32 0x24e429246238a22 0x199c238807110fe) (w 0x1ae6288873b089e 0x1a143a08d691ccd 0x408a407ca7714f2 0x1ae4533880f1e96))) (q (q (w 0x29740ed83b70c46 0x36644e48207044a 0x89619a8934840f 0x278c0f58d411e75) (w 0x24d419e833b1422 0x81c11289fb0e7e 0x2622103c9af1392 0x3340b742258c22)) (q (w 0xdd417e43b7818a 0x15740a8462381be 0x157628a8e0282a3 0x1ae61bb868d0ec9) (w 0x81e10385491485 0x5d2136c26d095d 0x24d21cec171073a 0x6a41fc4207840e)))) (q (q (q (w 0x16f45ea44af86de 0x1f1c5468862901f 0x8c2431c8d7119a 0x113c3a449398596) (w 0x2d9e2c285229337 0x2e72676c58d0c01 0x10dc7d6847509ea 0x14540758522973b)) (q (w 0x31c38f85689a67 0x1444809880f0b7a 0x69c06f8bc89a6f 0x1df26a0c2d70656) (w 0x2aac0728edd0986 0x20c401680dd009e 0x30545e48def0af2 0xcac5c28dd107ea))) (q (q (w 0xebc6a0874505ae 0x1e646b740e586de 0x3f0c69b80f4970b 0x145c2be85231d0e) (w 0x358e3508fb49a6f 0x246a6b4c5111e35 0x121c2ce4d998a96 0x131c2824da188fa)) (q (w 0x328c22480168a0b 0x1b8c6e590169947 0x3a0e2be8cc29c07 0x292760c49b1d01) (w 0xed45c3429d853a 0x2a045568c169e77 0x23ac7934f458e8a 0x30fe61f878891d7))))) (q (q (q (q (w 0x30d27d6c29b04a1 0x20ec3ff85a10e96 0x328c2a045a1908a 0x144477c8c190ba2) (w 0x36f44184fbb823e 0x47408b8e3e9f8b 0x4407a4e0b9c16 0x13cc27d8cc2a047)) (q (w 0x41362cf8dbca097 0x3eb2828c5491235 0xd34388870f04e6 0x3d042bd875e9f5b) (w 0x21d41e183bb1842 0x1d1423d88091582 0x21d639f8a1c9013 0x1a2465a82551ccd))) (q (q (w 0x28763298d708d13 0x10fc227885313b1 0x3bd677a840e90a7 0x2aac2d0c5a11c39) (w 0xae416150539696 0x13dc72542b9979a 0xaec5f38d5a8587 0x340c2168cc2979b)) (q (w 0x266e2888c451336 0x15944fe8f1b1d05 0x266e288899b2012 0x1cca6adcdad1985) (w 0x32429f85618ac2 0x16f46ad40c9818a 0x405c6758e03188a 0x36644ea899b13be)))) (q (q (q (w 0x135c14e499b8a22 0x135e2338528853b 0x33ae2768d031985 0x129c2be84ed1985) (w 0x10cc3088aee9ab7 0x380e3cd8eac9b5b 0x220a725ccf319c9 0x356c4ea48838b52)) (q (w 0xebc3be4d5b9b32 0x3ab680587409d07 0x4c2804cd9913a9 0x4c63598b4b1556) (w 0x388280bc6ff0ee1 0x2f9c4b14e2180a2 0x175c66150558f42 0x295c57950578ba2))) (q (q (w 0x230a82ccf5913aa 0x266c7ac48c3822e 0x2f363d08bcca0b7 0x356e7ac8d5b0ac9) (w 0x41762c185651eb1 0x3be42198ca308d5 0x356c7ac897f20ba 0x356c33689b09ab7)) (q (w 0x417621f863e9ab7 0x184432f82990c95 0x1b6436f873b089e 0x3d6439f89c28db3) (w 0x2a6e54d8e82a0bf 0x417c4e58b43075e 0x14f407b88171556 0x232c756505f9eb2)))))) (q (q (q (q (q (w 0x167c82d905f1d5b 0x214c5a58eaca0bf 0x275c82d8f5920be 0x25fc7dd48539ab6) (w 0x1e041da895d0e7e 0x402c3a088cb1556 0x3ab67ac885320b6 0x1e02029c0530409)) (q (w 0x2d0c1d787411576 0x416c4298ead1396 0x178433389b0840b 0x1ac4188885383fe) (w 0x3d641028ce1089e 0x2d0c3a089cb075e 0x338255dc6e320b6 0x1b8c7ac82051bf2))) (q (q (w 0xc5a55dcabb0b3e 0x208455d80f710a6 0x2d0c1d7874111ae 0x113c358905b1396) (w 0x3d64371820519c2 0x26c41088aa090a7 0x814670844f0d62 0x167c4298f590dc6)) (q (w 0x33843e988529543 0x1f4e3718775040a 0x14c401282a91ec9 0x246c0ec83b51b4a) (w 0x47c08c812112ba 0x2aac5508d7b0fa6 0x1d0446688cb1122 0x81435d88532016)))) (q (q (q (w 0x416c7ac89db139e 0x2752102cd5b13ae 0x1f4e2e285318a96 0x152c4ea851111fd) (w 0x1b8c6ad891b1eb2 0x3d62102c20513c6 0x31fc66148539df2 0x3d644298ce891ff)) (q (w 0x8168048205139a 0x3582550c47d1d91 0x24bc62d4abb8e6e 0x416442988fe9687) (w 0x3d644ea820514ae 0x175455d42059b32 0x412c2ff46cb8d96 0x23fe138808e90a7))) (q (q (w 0x3b1252bc5b51e89 0xebc5154abb88b2 0xbac08c832498ff 0x11342374ce98e7e) (w 0x10cc598446f80e2 0x14842cb80f49663 0x257482b842d1daa 0x266c19a8cfb0782)) (q (w 0x14f439b859f13c6 0x6410289e10a82 0x32fc4e584510022 0x26c26adc91b0a22) (w 0x3f644ea8ce11636 0xf044cd83351b32 0x278439b873b13c6 0x32fc4e58451040a))))) (q (q (q (q (w 0x257402b891b0a22 0x33ea4d8cd5b023a 0x35864cd8ce1866a 0x272c10289e10782) (w 0x4744ae891b197e 0x26c4770859f1ab6 0x1b542984d5b8a22 0x246c4d88d5b13c6)) (q (w 0x1bb236ac51108a2 0x3bc28549b19616 0x2c2e2c485308a17 0x230a6adc5891985) (w 0x9844d648c3823a 0x1d8c6a985af0d7e 0x2a346b08fd91ae2 0x257446683c11122))) (q (q (w 0x10d419a88c30e82 0x275c29289cb0852 0x2cc79f85430e7e 0x330c25a8c4513b2) (w 0x15ac2c6857d127a 0x266c48d89db139e 0x402446889e10e8a 0x98628885230a22)) (q (w 0x246c1308b0b1606 0x144478d900884c3 0x24f436a850a9187 0x26b600c902292bb) (w 0x272e2908d1f0ad1 0x13b47e180431e0d 0x25fc6618ca30a86 0x230c6cc89d504c2)))) (q (q (q (w 0x54c69b404382a6 0x25746cc89d50086 0x51468c404384c2 0x9863aa8e04828b) (w 0x13d467584fd1986 0x1e744e185ff098a 0x10c4f187370b8a 0x1b542858522898b)) (q (w 0xf4c091450b8a22 0x131429846d587b2 0x3842461c56b1236 0x1f4c48d495d8f26) (w 0x2e523e9c04313c6 0x1d3c3c58cab0536 0x148c0628246939f 0x14446598ee11d0e))) (q (q (w 0x278c4ef90090e6e 0x91e2b587d30086 0x10c4f1879910a5 0x91c29887d30ad6) (w 0x1802123c4811236 0x1e4c4e74531837e 0x273e2b5850a90a7 0x232c3c88b4b0885)) (q (w 0x33cc51587410746 0x27844ec89d70eaa 0x8146e585651946 0x24f40d389c3087e) (w 0x266c7c08247139e 0x15ac46189cd0fa6 0x278c39b891b12fe 0x1ac45f642478086))))))) (q (q (q (q (q (w 0x33cc1ea87631456 0x1cdc2b2850b13ae 0x2a34123804313c6 0x1d044658b4b119a) (w 0x372c4ec820513c2 0x15f46ad42059336 0x27340d38204848f 0x91c28584c5127a)) (q (w 0x10fc48d854b13aa 0x144469687370a76 0x1312102c04313c6 0x27342a589d5048e) (w 0x144469682052016 0x81602189e31236 0x91e4488a8d1b11 0x110e21a8d211b25))) (q (q (w 0xfd2262c0e10f65 0x1cac190450b95ee 0x2a423d9c7390f22 0x1d8c3b287131c42) (w 0x20843e38a8d1696 0x235c46688cb01ba 0xb5c32b87411442 0xa423e9c375065e)) (q (w 0x8bc148c34d04ca 0x249406f89469187 0x9e013842a927b 0x3e607c80fd12f9) (w 0x20d207ec03d1459 0x156a4bec73d08a6 0xd346af451b8a36 0x156c0688cae8ab7)))) (q (q (q (w 0x31465740d18196 0x1ccc1a983571abe 0xb8c308873d01a2 0x18c41398be481a3) (w 0x184410b825103e6 0xc9210bc0d1003e 0x1cf410b82e3018a 0x18c4139830886af)) (q (w 0x32a4128430983e6 0x85c32383570612 0x184439e801f01a2 0x263443240d185c6) (w 0x74c7fe89a6842f 0x18cc60384208613 0x156e0ec888886af 0x85a1abc35703ea))) (q (q (w 0x1844184897d1f9e 0x116441a40d181a2 0x74c4d342178e7a 0x34632f80d088b3) (w 0x24ca318c36f1221 0x2d145f446338a92 0x67449b48359ece 0x22260908c9e90cb)) (q (w 0xb8c5fa8a27181d 0x266e5468b7c92ff 0x26b221ec43d0c5d 0x144c29285210b0a) (w 0x31641248758939b 0x107420f8a3c8493 0x1b0c45887ff0fe6 0x9fc37484a104b6))))) (q (q (q (w 0x38b46a584c30a9e 0x1df41f98741177a 0x20cc46688e90efe 0x202c59587c71556) (w 0xdac19c87450eb6 0x130c2a78b92883b 0x1dfc3be827f0dce 0x2aac46b883907e6)) (q (w 0x12843ad8d4b1196 0xdac5de87451c5a 0x38f220fc8cd151a 0x2512361c57d0b12) (w 0x13dc23a46e981d6 0x3a1418b48b1885a 0x2e424a2c3c10e82 0x2dcc3b08ee90942))) (w 0x1d143b1854f0e8a 0x233454688d71072 0x130c3a088cb1556 0x4e7cfd919f6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,419245490366227134823456305071734728589318),(4,9408924951217087725728),(5,224307217989731),(7,3456732573873856003056359062939966033562222596),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,178125984538633),(20,1315106069726666765),(25,139103321989303),(30,2072663),(31,139103724535895),(33,118209580621876),(38,11363464597822077575188),(40,13208337187768711176199),(41,32039153918684608174850087),(66,7674638256169058181253),(73,370272078236985594391291418254612587675654),(75,4422080338314117699579800034803847),(76,8781650092015765151889),(80,626455997522892336470261244054),(83,14905541226988472623148),(85,11806208971939372064785),(87,673467491848248150193405566990),(89,1108009217821393103),(96,4685909879624235917343),(100,74357276821027540949966995),(104,127008962437301),(105,1491011),(106,2109620692288900960889202582781972),(107,968374535534575763),(114,314474552821352054828417941533),(118,815233455163146264),(124,2150098845719631791801134525636612),(126,8322211907),(128,819741999438700567),(129,14647012062339038109700),(132,132505782591621),(134,13208949690512576405571),(135,77380587633773209278914584),(136,13577312602189103489072),(147,117659959279767),(148,633898146196650609570183643295),(152,124826276857169123924820030),(158,77075699505508196780597405),(160,8080475631340185878675),(161,63475505413779753958277267),(162,8080642276071874658451),(163,96718751334932021088870425),(166,20871708728),(167,981889732597473426),(168,995397782834733202),(172,2576175538829464527169595507990557),(175,1711436585126035507),(179,103914654621847),(182,32040297616812779986280454),(191,1139543212245655721),(192,9408920465212465315952),(193,1148557008301703387),(196,216060880781411),(197,11806208974138932191257),(222,7121298999746992775313),(228,9408979014204631015586),(229,1148557009375518910),(230,1139543210634780829),(231,1148550411231920335),(232,1612345298226036774),(233,1335409),(235,8302025743295558443153),(236,80273342496881),(240,1315079681447600132),(241,1315106069726666756),(248,99517413433477),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,1026919682631049348),(258,122060220563508),(259,17047003262),(267,8560329705974398378119),(268,1040435979809603719),(269,279808000370424893023302664236),(270,1711437685778645052),(271,1035923583082487942),(272,1035927981732978822),(274,8560329707622524969126),(275,113945870734198511432958029),(276,21104030009139818081447655068085469228),(286,1806001728584532012),(290,108505778346419773397311553),(291,126035128867289459990233148),(292,76776087835077566113988807),(293,37782916828106974120345656),(294,13154099221),(295,279807395833728110513388732462),(296,102266259734690),(304,633902378211994207992644591822),(310,108312969576589),(321,932353987671367816),(323,11437233557518980341775),(324,945896811412502722554310058062),(326,128452426897000134244352014),(327,13577600837514064363600),(328,105016045478050),(330,1107986125795221654),(334,131402243891334),(348,77378373722796522057474193),(353,9445818460808205148336),(355,77380587593332631719485585),(359,881501563393400308432514744324),(361,125908846715044),(367,9445881518900173848699),(368,14646976032994075500562),(374,11363757331797856657444),(378,881445952805698018997334089749),(383,4686036006804967112760),(388,1876131),(392,113945944395045975534002214),(397,1139540463197888669),(399,104465886920854),(403,1107989974220185750),(416,2576098772038406225590269522468884),(421,130870721258093759498174490),(426,1612349146651205670),(427,594281345004146879235148103814),(444,307041168638452088749129302044),(446,9408852893622244491421),(447,33853833920188962826453008),(448,851279847053607069),(450,1040432131183263807),(454,1085469776657326242),(459,16980025501),(460,15033098264),(461,1044958821762605192),(462,5111711971772587458231506138464396),(469,14905446628856175190060),(475,6936696433976968110220),(483,311992928758686608703401328670),(485,869299742987010207),(486,1148524020670759074),(490,13208364209916567396422),(491,9408974489714014150812),(495,1148522919883980959),(499,5132071149981424160061995609325730),(501,1144019320927789214),(504,7646725943238417499071848217174048),(511,38388006967746290789105719),(523,1071984270166909094),(525,13208440776058102145091),(526,93394205601230858849075253),(527,7646782895129353532439450266042421),(528,887298196832829572),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(533,178125984538628),(536,1013422629388877957),(542,8707908163813708087502),(544,108203030288100962368938063),(545,1040449724644516002),(546,127007754363015),(547,1468220762757849094),(555,14020088513050473668653),(556,1966243),(557,1035945575865442438),(558,96716463925153882997776413),(560,38388006967746843095318584),(567,1031438677770051719),(573,15053020595190753755202),(575,923326993851793540),(577,125908846616709),(578,932334193106534532),(580,13208422760010325221414),(581,986377388634980484),(582,15385134050510213890067),(583,119860593524899),(585,14093884496543895789647),(586,124826276857169123925016614),(591,703177750449056501326776868884),(593,126941195970631135958433804),(594,1044961022799651021),(597,8560302678328783331490),(599,96718677547953526690521105),(603,13577312604388730724423),(604,4169432570757894053905),(605,13208337187768711651407),(607,7181353014),(610,14499438108649850052614),(613,37783101295547711215861816),(619,120960306020489),(623,1013428127618293917),(629,277330608654923736974124138512),(642,8855446084306689687696),(645,14130498728526183071776),(647,1801489334743490578),(653,9076816019291618295955),(654,11437553318590417379350),(663,348491185552425198702022601028300457607318),(664,8302034753246813462673),(665,1040435979809628329),(670,122060220711062),(673,123709488226454),(680,206715770167352),(682,13208337187768711503919),(683,129661795582611912733114394),(685,131951194325124),(686,13154820243),(687,628947897159989211547749826710),(688,9076816020391130185906),(690,15369732311),(691,9445872500153832145056),(712,118210789040263),(720,285879038751113741322322270426359037289875089757143106),(721,100615985537171),(722,1720444884026400827),(723,106389051208812818512216095),(725,2576128491667288936085707345477676),(733,144295676237479092629783422816950273032236),(749,1008928926440464542),(750,1144037465621446814),(752,1071984270166769830),(762,940927521757194316084163289133),(764,9335178524913900683425),(766,8117414157133750182035),(770,16980418723),(775,968374537145360519),(777,15436906723),(781,114853413662641073013882917),(784,9408965501757622247605),(785,93091900048575592447320089),(786,15053034108739421585474),(787,107599010140684363212816420),(788,59544208811002853518180408),(789,77380661420837475651690679),(790,14020088513049668362285),(792,702630265709109272),(793,16912449623),(804,9408924972109419520162),(806,9445881510650816422063),(814,1085497268072390820),(824,14093884496544566468639),(827,1603340298196131876),(829,1711436585125773371),(830,6752310062980900307046),(831,93091014645394101443600404),(832,792374714829082662683344633876),(836,111234310058345647269781549),(841,13429734148748914294828),(842,307042076882518952194490089516),(845,1085493417432424617),(846,139104395993293),(849,9408852905718818807991),(852,1153045214095073440),(853,1080994217999302828),(854,1153045214564933792),(855,1135037413527748780),(859,108203030288100962167349295),(860,14020088508101261893661),(865,123709890871464),(869,1148557009375387855),(871,9445818460806728515759),(873,77078356093389128183595165),(874,9408708777333448917126),(875,9445881507353221144751),(876,9372026984762030350542),(877,1144046262788341934),(878,1080995317645164718),(879,1144046262788145326),(880,1144045712428351662),(884,99515802632216),(890,76473413554725098937032873),(899,77380144848956864553672879),(906,14093884491596093415511),(909,9445872513895646904477),(910,15369732244),(932,1085494518890414276),(939,9408969986663605567636),(940,1144052860663316666),(955,11437260579116945711126),(957,1365185175439622160390),(962,8855513638300898812078),(966,1153061708313116862),(967,14093884498192089202719),(981,76473413590753348012212412),(983,1751936540138848260),(984,93696436745360301518741529),(985,9408911456361728368806),(986,1787965337157812228),(987,1153027620096827559),(988,1751958533056086060),(989,1823994134176776196),(990,3318039),(991,1842008532686258180),(992,99516138307731),(993,126035128795207673676472340),(994,3514653),(995,3547445),(996,1860053722890649650),(998,3318031),(999,3481873),(1000,3547409),(1001,309519165776192828636427362333),(1002,8855450585157538005104),(1003,314456417052422382028715196441),(1004,3514649),(1005,3547417),(1006,262470492037476332793191841836),(1007,3547421),(1008,206715165876279),(1009,3547423),(1011,3252517),(1012,2576175541549805776640902447751193),(1013,3186983),(1015,3252519),(1016,1035953270835454006),(1017,1769972931565568044),(1018,126035017979635242799349786),(1019,1783483730447679532),(1020,14352044320389790793794),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14499618272979467206722),(1024,140203236532439),(1027,3350833),(1028,34712080154089011957989827153442979962748488138815),(1030,8228180210862131421317),(1031,1108009218089869462),(1033,138003609215111),(1034,1711436585126060123),(1035,3383607),(1037,3137847),(1040,3547447),(1042,14942340130748496445506),(1043,126034501605920164077404172),(1044,1711436585125814331),(1046,12148080787),(1047,76473819180408546650243222),(1050,69218124476438118428688546),(1052,3547457),(1053,3252551),(1055,25569329208),(1056,3318085),(1059,1787978535861379090),(1060,3318087),(1062,3285353),(1063,126035128804232467466305562),(1064,1013430326641557663),(1065,77078356160951921304895650),(1066,1878068121400131634),(1067,1945622115810689074),(1068,3318109),(1069,11437274089915626545177),(1070,127008492937426),(1073,7647042893973143025875772632375316),(1074,5829873724570430832665),(1075,7646782895129759540974500065067037),(1076,3514711),(1077,77380587539285588571701428),(1078,1026900988382969956),(1079,864771401797632064),(1081,77078319244940828349309135),(1082,122060220588191),(1083,1134987379439861884),(1085,896315842521899142),(1087,1143994578694602878),(1089,314474552489432272435614580767),(1091,3514721),(1092,1040449723704950919),(1093,963850593599782998),(1094,819735405523927094),(1096,3416421),(1097,3449189),(1098,3481957),(1099,2924825),(1101,3121511),(1103,3449191),(1104,3481959),(1109,1035908187637710950),(1110,2271899778577775274351287710793772),(1112,132506722082952),(1113,80273342496792),(1117,38388006967746293204910118),(1118,3481969),(1119,1008886589873487968),(1120,77078356079878331919204533),(1121,57733181517058012800630920),(1122,657604719426961424),(1123,111225344864161882050240529),(1124,38387231988296573209804831),(1127,3121529),(1128,139103322128532),(1132,11437661403332273954866),(1133,3837215534296473141280),(1135,1126035161940942995),(1136,1139534411655708806),(1141,13171547294508356788286),(1142,14130674390354677497892),(1149,5756032705080064180249),(1150,864777999537676313),(1151,918838238302544004),(1152,1134992872366907445),(1154,89620802142363),(1155,132506520920200),(1158,9076667379610442629270),(1162,37783433305396048984211485),(1169,1085493419378278533),(1175,1720444882952609823),(1180,8892375584755768672420),(1182,963856087936049173),(1185,9445881516150992003248),(1186,38387231947763626136559638),(1191,14093884491595489198127),(1195,37783433336941040001228877),(1198,140204713058509),(1201,77380587593330981445533858),(1202,711649014467035166),(1208,1148522920622260288),(1212,7932991765037983121540),(1214,1044962122311065735),(1215,74356022280282247196229780),(1216,1153045214430683343),(1218,96718234826097957221376017),(1220,8560329705973257527462),(1221,125909182669010),(1222,574474000446768720772995268740),(1223,114861087508177387602190381),(1225,37783101241484723672686624),(1227,557138912068617926374031491174),(1229,1878122549037973564),(1231,42540427911504256113344858334688518306),(1232,9076811512392852299911),(1233,1711436585125765173),(1234,93091014604860055328292869),(1236,1148557008704381135),(1238,98966516703367),(1240,13245271212161739063376),(1242,1376313),(1243,15384854804241291034644),(1244,4686035992508094652447),(1247,126459139391593),(1248,314473646274736963223181254703),(1249,135254830145734),(1253,5071152112789361013403091452731526),(1254,120409678053511),(1255,172884213855163229083058753705734876659768),(1256,1148541615004549255),(1262,1157564208629153856),(1267,139102315380893),(1268,1153061709319733421),(1274,114855037223830736656498795),(1278,132506520838351),(1279,77380587633869427754893516),(1285,135252682399907),(1290,9076811514592211124359),(1292,9445872508401713160340),(1293,633901773933556344464017268898),(1294,13134590746619634556996),(1296,468407350286786580),(1297,1157565308946088000),(1298,1144036915261579422),(1299,9408663734191759048854),(1301,3837215535396253270048),(1303,3837215530447645442077),(1305,38387231988298772769931295),(1317,9445881521098123124919),(1323,314474553079768621790184005663),(1328,77380587593330983257620649),(1333,77078356093389130666623135),(1335,9076622342513382047892),(1337,9445602257235269116061),(1341,96716463916146683877253149),(1342,846776247090651269),(1343,1720444885033271358),(1344,14093884498192558907423),(1345,1044962121035686024),(1346,15369142419),(1347,279807698323500494243930701892),(1348,1148536116574019782),(1349,14093884498192760234015),(1350,3416445),(1351,14056855885013754445856),(1353,74357719601440899886145702),(1354,14093884496544566927422),(1355,1153061708313116883),(1356,837758051981418645),(1357,7748648029806748386947044244643862),(1358,945879886450947030959788580886),(1359,16846127252),(1360,1144037465621373086),(1361,1396149973036736534),(1362,11437274089915827871769),(1363,76171440408285519812329668),(1364,1148539965200285846),(1365,3383679),(1366,3137917),(1367,38388006873161902319960095),(1368,14094073989),(1369,14094344325),(1370,16845807749),(1371,309521886228302930912586989648),(1372,93089501971846011145134105),(1373,1040449725516660871),(1374,1148557007965921468),(1375,633901471333153050184327233708),(1376,2150173131189928875084353894891550),(1377,1153054010859307228),(1378,1148557008301686972),(1379,1148557007965921461),(1380,633902378027486230457500319903),(1381,886458763716739079472035536943),(1382,96718234826099057001693229),(1383,7932847631706153353351),(1384,2548021),(1385,1148518522240098454),(1386,1387138925356941332),(1387,1026940575633997924),(1388,9076843046387410722982),(1389,1017869596650553368),(1390,38385793119740276307787796),(1391,15827743316089871400992),(1392,7932969247040450322582),(1393,127008023134358),(1394,1720444885033402462),(1395,314474552120375780576875241489),(1396,14765670605),(1397,1720444885033402430),(1398,1153061709319864508),(1399,76171182117838041390874820),(1400,122060220391559),(1401,1153060607929049303),(1402,14765162643),(1404,1035953273654026336),(1405,309521886228302928163606331430),(1406,160950341060676716899353206806),(1407,135802303979668),(1408,869296994543542434),(1410,1153054010859290784),(1411,1139548159443697773),(1412,314473646385435442613838397520),(1414,9445872508951536042172),(1415,132506252222621),(1416,12617949331),(1417,9445818439365111021737),(1418,968383332164452484),(1419,631407152995754114171500994708),(1420,9445872513898734166197),(1421,1085491218543353992),(1422,14765711508),(1423,1148522370866495638),(1424,1107989974219931795),(1425,12214280245),(1426,139102315061396),(1427,127557107761288),(1428,105015844151461),(1429,3416373),(1430,8117513257767505510534),(1431,1108003719927292039),(1432,125908846616723),(1433,13758603411),(1434,131956697014296),(1435,855784546259771542),(1436,1148522920622260386),(1437,14130498728525914570784),(1438,107602810147442248493858840),(1439,70126220802705890685010056),(1440,3449209),(1441,63473212939603218722903377767884488735),(1442,869298644079460514),(1443,309504657153562303408113975318),(1444,314468204448125530483500245021),(1445,3383655),(1446,139102583783488),(1447,63777589254200074196631684),(1448,1004416529646256264),(1449,140204712927420),(1450,38387564200847578690469936),(1451,9408979015306289889439),(1452,38388006967746293205024816),(1453,7932969247040450379935),(1454,1144045712428294318),(1455,72846562326919316090921136),(1456,9224371956933029240979),(1457,8560158544446727987336),(1458,1076480171736342663),(1459,120410617389204),(1460,703187724824897537175839735820),(1461,118208439959606),(1462,1085473624411127944),(1463,4686036001854748819506),(1464,3121461),(1465,4686036001856426573880),(1466,1391681012522254396),(1467,309521885453314471244691963924),(1468,14020097521897922011165),(1469,13758603412),(1471,3121463),(1472,93696436785893249061896230),(1473,9076622340864584368191),(1474,77077913376038260135559344),(1475,314474552304843224613311152160),(1476,127558718603428),(1477,309521885637763895933809229853),(1478,67102393444996744342650904),(1479,86867928686625),(1481,2271904730338006202848682145497134),(1482,9445881522749001547998),(1483,314474552489270129104798400543),(1484,1711498158918287452),(1485,869298643609600157),(1486,623994323909329234521941409925),(1487,1139514621721690274),(1488,38388006895683748747452445),(1489,1013430876330262687),(1490,11363464596172743024676),(1491,13134635782615975370788),(1492,1139531116677685405),(1493,105565330546713),(1494,11437260579666835972134),(1495,11437553318590417379366),(1496,633901471333153050184327495884),(1497,9224412492627606724791),(1498,869283245211238424),(1499,1711437685778645084),(1500,9408884439712303276198),(1501,5132058759699407531524040141357188),(1502,1711437685778513980),(1503,8892344059559316570269),(1504,8855464076159572877366),(1505,8855400994427634491478),(1506,7708197100478707265419444872511524),(1507,309519165960709828213360525348),(1508,160950945671164982053786877972),(1509,633898146676441616215547707565),(1510,9335137994714264248482),(1511,1148555905367113890),(1512,309521886043632802900539277344),(1513,309521886043632799601534566432),(1514,1108007568822427798),(1515,6752301057431852613767),(1516,38388006954236041461424153),(1517,76171182117838041390825668),(1518,77380144655277889642840224),(1519,7748194942241286616875219410231340),(1520,14020088513049064480837),(1521,11806713380046446723104),(1522,103366375415972),(1523,1139516821281816738),(1525,1153045214430617760),(1527,7708197100478707265419444872773700),(1528,633902378211998707190869541023),(1529,140202430685341),(1530,99517749108884),(1531,42540448154296152099453737660669501601),(1532,869299192425062449),(1533,1720444882952634419),(1534,9445881522749001547966),(1535,96718677764131257546375213),(1536,9335065929423644672132),(1537,14094073949),(1538,14093623317),(1539,1044961022799282309),(1540,277332120402588641210264829996),(1541,62870636653085369849487502),(1542,129359674799147903906914324),(1544,262463237855265752723526688774),(1545,9408947493956987871391),(1546,309504657153562302308401053728),(1547,14020088513050473963612),(1548,135254830145686),(1549,14020088513050473570349),(1550,76169411045732989051043988),(1551,139104396026004),(1552,4561019643068894426825963467554573223954071581),(1553,127558718431395),(1554,14430011540),(1555,96718677547953526690521113),(1556,9224480046622352752787),(1557,1753256),(1558,9445818464106941358256),(1559,8194885799887981708993058002346016),(1560,77378373754332164943773841),(1561,77380661164111952100982929),(1562,14093884496544566927454),(1563,2150128559605231334346751075393563),(1564,14130701413602044952646),(1565,1144019871287582878),(1566,117658348609669),(1567,42540468498610616544782824195403022480),(1568,3121509),(1569,1607853794636169276),(1570,1040455223410835663),(1571,1108009218089869510),(1572,9408663735841026490518),(1573,118210789040275),(1574,9408965501208202059959),(1575,77078097884006443927306402),(1576,815249400767201437),(1577,9408965512753745240223),(1578,1026924081684324520),(1579,74356280534697629862477956),(1581,314470321470415540720478142508),(1582,14093884498192089145375),(1583,93091014604860055328366597),(1584,9408879915220948369577),(1585,1085473625552068770),(1586,1148524020133961863),(1587,140752589529248),(1588,1153060607928934560),(1589,703177750965524787600768081940),(1590,9408924972108614082722),(1591,9445746393866908999839),(1592,1801492083522560018),(1593,14020088513050473963580),(1594,117653516066873),(1595,77380513828852892863684768),(1596,9335137974922383736992),(1597,1040435979809603759),(1598,13208765030283403370534),(1599,38387231988298772770119712),(1600,77380587377132908953485472),(1601,1148524020133937318),(1602,13134969046789176180772),(1603,103366240837765),(1604,135802303979653),(1605,1080989269927731296),(1606,14093884498193834369118),(1607,9076843046387410083975),(1608,1044961019779252357),(1609,7261894951168312449307894360694816),(1610,96716463925156082222342169),(1611,9445818464106740195504),(1612,3166850113202627106908418604445470220431294481),(1613,1085495069048594558),(1614,1013430327111630998),(1616,7674638256169192398983),(1617,981902929958592674),(1618,38388006873161902521286687),(1619,9298023808193663434908),(1620,1108016912255041711),(1622,8855419053362740609158),(1624,1044962121102721159),(1625,1148541614467727510),(1626,13577375657532561612848),(1627,633902378470275652120437309614),(1628,122060220457095),(1629,1148524020133961878),(1630,123709689569415),(1631,118211594346631),(1632,1085494518890414216),(1634,1135011022027219100),(1635,122060220211335),(1636,16980336836),(1637,1108003719927218247),(1638,1085494518889906311),(1639,14093884498192089227295),(1640,9297978754048064987190),(1641,77379554359464781218594973),(1642,25703546936),(1643,6288180879510229744508012237086742),(1644,1080987620258488526),(1645,138003139313814),(1646,855784545655709831),(1647,77380661380311127124476073),(1648,38388006927208946139062297),(1649,1144014365272825887),(1650,3837215534296405893149),(1651,100617462030469),(1652,118209782268051),(1654,1013431975908999325),(1655,1080989267109158966),(1656,131956832239721),(1658,38388006927208945736409119),(1659,819742003734659205),(1660,38388006927208945669283871),(1661,4686036001856560807992),(1662,3837202021298500706326),(1663,129757741392036),(1664,1720506457818873918),(1665,127008694296791),(1666,103366241173637),(1667,213310356627460),(1668,126035128867289459990429732),(1669,77380587620352029118341288),(1670,9445872500154771832991),(1671,77380587534779238151790760),(1672,968383331761438748),(1673,7748761920290362835610211705143332),(1674,9408884439714182652111),(1675,116011228913830),(1676,7932901679850289528979),(1677,968373436358566035),(1678,11437260579666835742739),(1680,7932987261437885997188),(1681,2150158270771006118243477641109550),(1682,14093884489946423025695),(1683,846776247694762153),(1684,936862535100989575),(1685,120960373399709),(1686,140202162667727),(1687,16980263117),(1688,120960373399685),(1689,14765432979),(1690,115463853326510728799461423),(1692,1031424932129874068),(1693,11363757329598631878681),(1694,123709890871459),(1695,21104029996757999467943174895263260718),(1696,19647332235249081842376729),(1697,93694038668630720082337817),(1698,115758115495227372037423126),(1699,107599010140684363347304516),(1700,11363464596172743024660),(1702,14020097521898996146236),(1703,14765670421),(1704,1711436584052031547),(1705,1711436584052023325),(1706,9408965508355497582782),(1707,84629862033119411643269140),(1708,1720444884831576111),(1710,342311506240749574),(1711,103366375415956),(1713,9445818460806594298029),(1714,77077913330981370322133154),(1715,126035128795207673676472356),(1716,15101255885),(1717,1139516820879220884),(1718,135802303979684),(1719,77380661380308928101482672),(1720,13134568226422474448964),(1721,1139516820879220900),(1722,9445881489759759950000),(1723,13134550210374026240036),(1724,86867257516055),(1725,1720444882952659003),(1726,130857387729111),(1727,13208337187768912502791),(1728,519972560299795235629690440237428496515116),(1729,28317776302989068642133190450579977017154502541316),(1730,96718751605150747711701024),(1731,123709488013469),(1733,108312969494662),(1734,96718677547955176494858271),(1735,2576128490155799620174094440783916),(1736,9371954918371362455710),(1737,15503909014),(1738,968378385771700374),(1739,9297974246605583335548),(1741,9076766447803705073727),(1742,118207567093831),(1743,1720444884026376251),(1744,1135030266232430748),(1745,9298167939327006572692),(1746,4685941404820822024217),(1747,65894242622850078675615876),(1748,127556637491281),(1749,5152341173534926836467689682354326),(1750,9298240004619035779276),(1751,981902380337037398),(1752,9445602263833748308143),(1753,9445602263833748308127),(1754,132504910086280),(1755,8560253110688288637014),(1756,2576138394884560044429112944885777),(1757,38387564200851427920691238),(1758,124826276771579287373799446),(1759,1157565304919687264),(1760,106115154485405),(1761,1445725307562344510),(1762,117660965437526),(1763,93696436758871651297673238),(1764,17614319630945720700304928369056727044),(1765,15503966423),(1766,1044962121573073032),(1767,1085494518219407496),(1768,314474552304843223513531080736),(1769,70126147096801536703266948),(1770,76775645023141753464930473),(1771,74357129229057802106028178),(1772,13758783636),(1773,633902378211985201893505482950),(1774,122408425186410819356295234),(1775,9076883579334148350118),(1776,1085495068646211720),(1777,9408924972108949561510),(1778,2576140873485828577022894038941727),(1779,309517049787010571166800003101),(1780,99515802632220),(1781,869294244891959444),(1782,1080983771162443888),(1783,160950945671164983153298505750),(1784,107598382910851810973065293),(1785,1008926177124515936),(1786,14429888645),(1787,1044949476517675141),(1789,1108003719927685279),(1790,1044949476047986823),(1791,1085495066833854599),(1792,127557309087877),(1793,9408965510005369061569),(1794,633902378359595187678180262094),(1795,936857587298787463),(1796,77379554359463681237180473),(1797,74357461301979073706451076),(1798,12987449133546267705376),(1799,38387896242220013063675951),(1801,9408708777335999340706),(1802,7895918079571503816727),(1803,76775645059172200757969032),(1804,14765301893),(1805,122060220588179),(1806,886463599641382996314285588558),(1807,1013398437381013534),(1808,7261870192367526728186649626689543),(1809,8523188488508103868440),(1810,1010196854899879905402200621122),(1811,140202431144134),(1812,1085493419445690537),(1813,1044931881915957381),(1814,14020088513050138124341),(1815,111225344864159680141066285),(1816,122060220711091),(1817,1153045214564835488),(1818,1153045213557817503),(1819,4706091014078297540169694620868744),(1820,1035950524204638342),(1821,1153060608667295932),(1822,119860593524904),(1823,74357129229031411410845828),(1824,80273342496855),(1825,9445872513900143747292),(1826,1031427681043259561),(1827,7708197100478707247403394881036341),(1828,1711489367120257146),(1829,445705566861856298027951841309),(1830,1044961022799061125),(1831,14362673249),(1832,14429905031),(1833,13135149190774271000644),(1834,855784546259615879),(1835,1153045214564942031),(1836,111225344855152483302244369),(1837,14093884491596093440062),(1838,8560081978854747472005),(1839,8412530547011919970436),(1840,131956831748201),(1841,1153045214430617759),(1842,135254360244374),(1843,13134590746619634556964),(1844,74357424264358147099312296),(1845,140204712665245),(1846,77380661434330680401559725),(1847,1376353),(1848,15369732306),(1849,1153060607929049247),(1850,1153060607593316540),(1851,1035925232349929606),(1852,69520245214845237038596230),(1853,9445818463007429894320),(1854,15101173908),(1855,9372026980360896454806),(1856,262472305979671133941301526556),(1857,14093884496544365289527),(1859,14765670533),(1860,2576175532481275687022846613364761),(1861,887312492832915590),(1862,9445881516150320775343),(1863,113945944521174806136946767),(1864,129757943210148),(1865,4685909879623765975069),(1866,14765236357),(1867,13208620915095327490118),(1868,8560320673483221794948),(1869,3984965149814424109112),(1870,123709487833223),(1871,508966138299310136),(1872,1013431976714281105),(1873,1148557009039925468),(1874,140204713017569),(1875,864795044384989340),(1876,1108018014988288207),(1877,1148545463832297679),(1879,1013430876867518624),(1880,1071984270166999255),(1881,4686035998006323879967),(1882,9445881514501254799550),(1883,9445881516150522241214),(1884,1040432131183288470),(1885,1108003719927685270),(1886,14020097521897586565149),(1887,15369650324),(1888,262472305979671133940831764508),(1889,1108005919286091926),(1891,27918139448),(1893,1013430876397371487),(1894,132506520756388),(1895,77380661420846272550281435),(1896,100617461989524),(1897,11437260579116945760281),(1898,14094540948),(1899,14020088505352482988085),(1900,13208945174268498165830),(1901,25994783133581884581265412),(1902,14093884498192558989367),(1903,1044928033423917191),(1904,1108007568553951367),(1905,11437553313092724842521),(1906,1080994217999245484),(1907,999917328669073543),(1909,96717644530285399425548319),(1910,1144046262788145329),(1911,9371914350785645805694),(1912,77380587593326033643094178),(1913,15033172055),(1914,633898145016045481903590367394),(1915,93089686439286748240650260),(1916,16980304077),(1917,8449478080004202184840),(1918,1085495067438252168),(1919,14698111124),(1920,1040435979809603750),(1921,8818588628804915822788),(1922,348490022376541597985392620583243331420320),(1924,74356059173766546995822742),(1925,120960239321221),(1926,886453928013460644046087569414),(1927,1085495067438268552),(1928,119860593524760),(1929,6494033129601170997381),(1930,1139533865859792992),(1931,12148039828),(1932,9445872506202622533789),(1933,15101214925),(1934,15235555533),(1935,126035128795205474451865645),(1936,13134550211474074664996),(1937,519972560685230346670207241320874834755615),(1938,500914421643819640010504582637496452988972),(1939,14093884498193834369086),(1940,9076667379610442653865),(1941,9445818463006959730857),(1942,633902075796053850299794063534),(1943,1071983720276615337),(1944,12214345785),(1945,623994323909329235075456016580),(1946,37782769078492557694197789),(1947,132502493905041),(1948,963857191810539654),(1949,314474552304843223513530892319),(1950,860288145685758111),(1951,15369691284),(1952,309519165997544756919495245870),(1953,116010624778388),(1954,314474553079768622890031177759),(1955,70126220951342273326080198),(1956,886453928013460645695355011078),(1957,139103322169540),(1958,1139548160517701693),(1959,8560104498502420471974),(1960,981897982155915292),(1961,9445818464106471358633),(1962,11806488200064943972400),(1963,139101174407331),(1965,96718751334932021088878623),(1966,13134550210374361653293),(1967,1130538759152394390),(1968,93091014645394101443641389),(1969,1144040764491153513),(1970,32038674276312695781498884),(1971,869299743725289634),(1972,1040432131384615062),(1973,76775866167871466177216660),(1974,1324114369768120326),(1975,131406069620886),(1976,1040435979809603753),(1977,5192893615155299808382027172421801),(1978,1085495066498506915),(1979,855784545857036423),(1980,1472735356159115308),(1981,121509860581509),(1982,8892199938872742838407),(1983,14093884496544566591535),(1985,77380144799411771899764896),(1986,1157557610485874752),(1987,945882908765622169971827605551),(1988,111225861386506744799698991),(1989,108205613125040442461429784),(1990,574473093752453557095543177385),(1991,1130507972356915350),(1992,119688342092259209330933804),(1993,628947897750361596845895303334),(1994,74356059200793093166407842),(1995,4888635188480499354405059534512278),(1996,8892375574860163776647),(1997,96718677547956825762471984),(1998,1139536611148849264),(1999,12885614656),(2000,633902377990588238712735776942),(2001,945897415875457571913424764975),(2002,1720444884026376243),(2003,77078356138428975969476770),(2004,14093884496541143916583),(2005,1044962120431878255),(2006,633898146454972586095898132642),(2007,1112516666678870180),(2008,881445952805698035489740070933),(2009,8523220018653901873302),(2010,9445818463007429730480),(2011,127555161366691),(2012,17614360195764928077432756408097587204),(2013,9335160505015148495007),(2014,115457101755155197461012511),(2015,307041168638452088749129244700),(2016,123708883902597),(2017,810733704968315012),(2018,97020982920442816355557398),(2019,9445881522749001294014),(2020,5192905994554511962466671706652840),(2021,1080995317645164711),(2022,132506654990502),(2023,1044961022799421573),(2024,1153060607593504956),(2025,62870636653088118829883534),(2026,77078356138431724748464290),(2027,1153054011261837488),(2028,4686036005155766779960),(2029,269902968640626434001976442908),(2030,1071984270166843558),(2031,1711489362825150524),(2032,1153045214564942029),(2033,1153060608063275196),(2034,1387141674270367764),(2035,9445872513898667016349),(2036,2150170653798176453410861072367660),(2037,1008926177124458592),(2038,5192925804921273132636621099106478),(2039,314465182133594509959883964448),(2040,8264843959344669401113),(2041,1139540462795194525),(2042,63473212966837899587181743815665393708),(2043,1085495613099917444),(2044,752701396206757848011262664733),(2045,7084410015749225414812),(2047,139101174259764),(2048,123709689569413),(2049,85768417058849),(2050,124807321936022),(2051,93090719456954875036049437),(2052,15033860148),(2053,12080128057),(2054,126459138875416),(2055,126459139350633),(2056,124809201172684),(2057,123709756727444),(2058,76775645023141754001875113),(2059,77682819088773634267422908),(2060,17046683745),(2061,77380587588826833874542796),(2062,16979828883),(2063,9408979015305954599074),(2064,1085491219013312672),(2066,1044961022799741061),(2067,1080956829100482672),(2068,135252212474006),(2069,115457101809203891151495199),(2070,15504023716),(2071,67405252188283597323616392),(2072,64986884071757018981220502),(2073,1376343),(2074,71637415128336662732808358),(2075,76473450290564168848580770),(2076,125909249368228),(2077,12148039708),(2078,131956831232024),(2079,65894242622850079749456006),(2080,89618586804285),(2081,1720444884026351671),(2082,93696436884977388666396697),(2083,13208337187766362595375),(2084,127557309071495),(2086,124829818695060227310936086),(2087,139099160182836),(2088,12080308276),(2089,37726427264749947154101270990001396369246539841602),(2090,9335137994714264223906),(2094,13208765033582005379170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c36a8cb31329 0x6c00f8511122e 0x1b5472089908dab 0xf3400f80150036) (w 0x17fc6968d3c879b 0x171427e87990a22 0x152c2a489951116 0x269c00d8015003e)) (q (w 0xc5236ac91703a6 0x3e824d3c3131eda 0xf4c630879d0b8a 0x1e424eac73f1e52) (w 0x275e3a187131db2 0xdb41f9825b0ec1 0x74e0e98f9c93b3 0x3c524edcc9b08b1))) (q (q (w 0x1e7436b49df8b16 0x27867ba84588daf 0x21d23c2c29b0f09 0x16fc0c148758b8e) (w 0x28b61e78b368307 0x3f8251ec3871a4d 0x3d5c81b4a918b12 0x2c0e0798c9095ef)) (q (w 0x2b82315c7550c55 0x145c50a4ae1823e 0x75e0dc81d68a2f 0x20d2161c6690585) (w 0x1e844b14835879e 0x74e0e98a1a92c7 0x1a5250ac7a11de1 0x11547a346958ce6)))) (q (q (q (w 0x2c2e39d8e0a9437 0x30225bec2911f59 0x3c5c7b54b918cea 0xf9e38f83e697d3) (w 0x4a25f6c23f1f19 0x123c4cb41298f4a 0x25fe78b897e932f 0x107a4cfc7a1133d)) (q (w 0x1d45ce441f8672 0x219e32c8866973b 0x296a0cac1951931 0x3d3a604ca650caa) (w 0x14cc1e48f671602 0x2e12607c9e10422 0x19cc4fa4c5989fa 0x1e643aa8ece93eb))) (q (q (w 0x506175814098c3 0x324649a89431e21 0x2e1236ac6d51671 0x13cc26c4b8598da) (w 0x87412f8ba489e7 0x2a3446b87c706e6 0x15ec5db4c99919a 0x11ec3a28f411842)) (q (w 0x2aba438c7f910e2 0x8fc6534c218aee 0x1d1c2a787629937 0x171c8008b0a993f) (w 0x3d6a585cd0318de 0x95430f4ca79f8a 0xb5c19682f89957 0x32ce7b38320995f))))) (q (q (q (q (w 0x2ae2661c745182d 0xd0c1894ab986ea 0x197c56c4345868a 0x3b8256cc73b0c22) (w 0x38ea675c7370b8a 0x34043854cf38f3e 0x20c432886831556 0x1d141fa8a2b17a2)) (q (w 0xebc2858e829a03 0x3a457a4d1f834e 0x349e01e8a3895eb 0x1cbc1748e2904a1) (w 0x1ab62e086ac9a6f 0x228441088f31535 0x2f226a5c3af114a 0x3a526adc2d70656))) (q (q (w 0xd2442a4d618b1a 0x1ebc16e80c31a3a 0x97c16787e50f72 0x18347908d71005a) (w 0x16042b4402d9122 0x144c4c5413f827e 0xd261e08974859f 0x8e22c0c0751cb9)) (q (w 0x33143db47af83de 0x30fc63b82d08f6f 0xf4c209841104ca 0x262e3cd8d6e85a3) (w 0x11ca54ec3c11539 0x183474d4c3f889a 0xf046a14c778caa 0xd6c0ed8bc69adf)))) (q (q (q (w 0x2f1e3428305060e 0x2cfa1c7c38f1cd9 0x2c047894b3f8422 0x1aba6c4c3c91ece) (w 0x87213ac2750966 0x2a3444886911eba 0x36663cc8ac28967 0x341a6fcc2ad095d)) (q (w 0x114c6fe47f98ff2 0x10ee21d85289a0f 0x11d2654cca91cd1 0x1d46fb4dfd80ea) (w 0x382e4438e0c9bef 0x38363968e4d1ba5 0x1b7636e8bcf0f21 0x1a9e0f486a70c6d))) (q (q (w 0x38463d281bb1609 0x2eca726c79d0c55 0x274a5d9c251179e 0x3fd2021c04320a2) (w 0x176460c4bcf8b56 0x81272ec739023e 0x246c2a489d30b8a 0x10e804804313c6)) (q (w 0x8165168d370645 0xb423d7c0750f5d 0xae63ce837d0572 0x1a8c395844913a9) (w 0x19944c542d1989a 0x1634298437d8596 0x17340db8cec8a63 0x98624382608d47)))))) (q (q (q (q (q (w 0x318a48dc48f1945 0xb2c1c58bcd18aa 0x274e5868d0e9317 0x10a4eac7451715) (w 0x17247c149e38012 0x2e2e5a28042961b 0x195438786c71471 0x353c7f24bcd8ca2)) (q (w 0x18fa44cc8990f8e 0x196451b4d0f897a 0x13f43318b849a6f 0x353e27e8f72970b) (w 0x15fe2bf858f1b5d 0x10a2c7cc751455 0x126c5f04e6d8716 0x16fc2e48dae97c3))) (q (q (w 0x18ce01e86329d0b 0x726cbc0eb1b2d 0x1e2a4d0c5171342 0x1fd274dc7350eaa) (w 0x1d363a682dd0772 0x2064595812f195d 0xccc1d7851d1bde 0x22b23fac36b05ae)) (q (w 0x1df426187dd1efe 0x110c2384ead94fe 0x3b262c4843a9d8b 0x21ba3abc7570085) (w 0x1052767cd331d0e 0x37b220ac38b1316 0x1f520c0c1811c66 0x1aa430186090b7a)))) (q (q (q (w 0x38ce2e782608fab 0x3b6607780e90ab5 0x2882774c0ef1561 0x3a742ad4ef186ea) (w 0x35842c689730bfa 0x20844a88ee30382 0x288446b835b06ea 0x152451f832f0e82)) (q (w 0x37b2783c54b149a 0x2bcc2c58ef91302 0x371c6c14f138f46 0x4ac46b8c991042) (w 0x3c1c3a080db01c2 0x383c16b8a2914d2 0x29347898a750e8a 0xcbc2a48a3f0a96))) (q (q (w 0x37b455380b29b8f 0x33c421982cf1e36 0x14447898dc70ca2 0x15242a58a3f149a) (w 0x4fa553ca7714c6 0x1c9468c413f8b82 0x45c074813b1832 0x4ec774855a8277)) (q (w 0xa3209dc51115e2 0xa1c35f82011596 0x34d41464acb877e 0xefc14386bf0402) (w 0x1aa42b38dec850f 0x34b46f6428d95e6 0x17142888e331522 0x28fc5268dbf0e6e))))) (q (q (q (q (w 0x2c522b3c5490a96 0x1aa63aa85cf16c2 0x28fa2b3c567154d 0x29344008aa78a92) (w 0x28fa400c5670a96 0x2a9a579c5491e26 0x205c77189731616 0x25ca585c4591016)) (q (w 0x37b451f86ad1372 0x18245f587d509ea 0x2ae44a881c10b1a 0xcbc5798a751616) (w 0x2a023eaca7705ae 0x2a9a579cee31036 0x29d457989730b8e 0x2a9a585c59f0f46))) (q (q (w 0x29dc3ea8b0b1b96 0xd141408fbe8fab 0x2932585c3150626 0x20043ea8b618a96) (w 0xa047dc45678ace 0xb5c1978aa3062a 0x1cdc2e78bd48fab 0x36fc63381809003)) (q (w 0x159c4984181949a 0x371e2a489309a6b 0x1df43bf8d531bc9 0x232c1e08a8d1556) (w 0x25cc348868f119a 0x45c3a28c770e82 0x150c53b8a6319e2 0x29646f68181188a)))) (q (q (q (w 0x25442b5857d0852 0x15745428f1b14ea 0x3c4c6c380eb1a66 0x60628c85e51452) (w 0xa361c587a30519 0x60649883350301 0x28fc0c08df50ab5 0x60669a80431b8e)) (q (w 0x233410088210059 0x10a43a0894511ae 0x3cfc6128a5919e2 0xcd45148a6901b2) (w 0x209a016ca6301fe 0x2f8434789570102 0x1fec62d87bb0af2 0x16bc77d8a590966))) (q (q (w 0x18f416e89c500ce 0x2a043be82010c76 0x1ec468e83130266 0x20843ed8a8d1556) (w 0x116446b88cd1196 0x3fc19a8a2914d2 0x2063a283c10326 0x398467890271df5)) (q (w 0x298c01680810e82 0x6419a804308b2 0x1cec4d0463b808e 0x33ac53b863b1e36) (w 0x25cc6c389510a22 0x10c1468e9d14ea 0x24c40c08aa71262 0x144455341819a6a))))))) (q (q (q (q (q (q (w 0x18f6226846a851b 0x15f46f68d2d154d 0x33ac5534a299e36 0x2acc5148d330ab6) (w 0x33c410189449453 0x17dc6e58a63005a 0xcd406c8f3f0a46 0xb62a48a3f01fe)) (q (w 0x23546e58cf10e81 0x34cc54287d90bee 0x1a42ad813301d6 0x1d024a2c191008e) (w 0x372c5318cf10102 0x254479f85230bee 0x3c4c53a89450382 0x28a453b8549147e))) (q (q (w 0x25cc07f828d1566 0xcd40e1890f0376 0x268439d863a8103 0xb404080eb0ab6) (w 0x152451f8f1314ea 0x2acc78d8a2914ee 0x7044a88043051a 0x60449881bb12e6)) (q (w 0x18445ed402d9a6a 0x6065b089308103 0xbac2ad402d805a 0x123616d848c851b) (w 0x18ee09081190ab5 0x1944678842f0d4d 0xc8c2cf83a319f6 0x3c242ad82eb1c36)))) (q (q (q (w 0x203c51684511946 0x18ec53b8e7f12f2 0x29d422c82d10e7e 0xb464e28aa70066) (w 0xba45808fc1045d 0x7440ff8d890642 0x1d422c843f0892 0x1a9e4658b4b0e7e)) (q (w 0x37b4487c5c31385 0x1cfc03a8c470862 0x25e63368b9c928b 0x33c43a086a71289) (w 0xcc4bc8a5914c6 0x25163338b3e8d4f 0x1d44a286a7154d 0xb464fb89c505a2))) (q (q (w 0x371c51f863b2061 0xcec0218ce708b2 0x60449882d1136a 0x1aba016c02d13ee) (w 0x39ec3d78df70b02 0x26d40c0c2cb0cde 0x602168c4fd0f4a 0x60627e87a50066)) (q (w 0x365418f87b71e11 0x39a2353cf670e7e 0xd3e66283a1069e 0x8721d0cef51f91) (w 0x8723dbc935151a 0xd47644945907e 0x16f429b80170862 0x545df86a70b86))))) (q (q (q (q (w 0x1aba218c0330f4a 0xb8c1a749798962 0x39ec38686631952 0x13f43d28033080e) (w 0x198c2278e00938b 0x1b845ae890e9453 0x11242e184d8921f 0x20fe41f8bb689b3)) (q (w 0x5c2de857d0bfd 0x243c38686a109b2 0x3d9c1e983cf013e 0x2f741d081c30802) (w 0x1e94637873f0022 0x60427e8a29002a 0x9cc487870c94d3 0x1e947b383cf07f6))) (q (q (w 0x3c121fdc73f09fa 0x243a203c2bb080e 0x13f438689c5047e 0x243e3d284130e7e) (w 0x9cc4bc84311585 0x243a218c0330f4a 0x1cfc3d283fb080e 0x1cac6544407977e)) (q (w 0xf4c2e28c4d0f1a 0xd4768490f8e7e 0x10c41a781f51246 0xcc1d0840704e6) (w 0x243c00a8bbf0e7e 0x1e940c084fd1452 0x7d41fd8a6883eb 0x60400a87a5121e)))) (q (q (q (w 0x24420fac4fd1452 0xdd44a2434f86ea 0xfee1628d628743 0x3c2c2f1864908b5) (w 0x120454885891c22 0x5427e87a508fa 0x5a203c1f50022 0x1e941e9862b1d6e)) (q (w 0xd43318de08863 0x15f4785852908b6 0x10d400884fd002e 0x1d2622587488c93) (w 0x290a200c4011cf1 0x24d2491ca41107e 0x248c2a48933107e 0x1c3c38686510d06))) (q (q (w 0x6ec2b58c3d0802 0x38e426786071586 0x10c400884fd0f4a 0x1d240c0803305a2) (w 0x10a200c4350c92 0xd6c1ba8649990e 0x29044a38a4316e6 0x19442b580332066)) (q (w 0x10047008f0b08da 0x358421a82d10302 0x60621884fd0066 0xb4630385590c11) (w 0xb40fa84070301 0x10846a78e3c8303 0x123c00e8021170a 0x1e941e9862b1d6e)))))) (q (q (q (q (q (w 0x10062a48f1083eb 0x10a42198c771251 0x3f5c78186831256 0xb2c3378f531e56) (w 0x1e9420085491232 0x84449c440189fa 0x1abc11f826f0dc2 0xb2c3378f531e56)) (q (w 0x40cc137c7a50066 0x10040fa8487059e 0xb3c13789ba83eb 0x9be3d284870c56) (w 0x3f5c5e68dc51e05 0x13f43d282cb1ea6 0x15ac41f44019376 0x3cac26986831586))) (q (q (w 0x10044dd82cb1ea6 0x290c0198a410f4a 0x100433789ba8803 0x10041e98eb68803) (w 0x1e940fa826f1b5e 0x353a0fac181005a 0x28f460786af0866 0x3cac337803305c6)) (q (w 0x3c42137c7a50596 0xb3c2358f030896 0x1edc44e44018866 0x24a41398f8b1aea) (w 0xdd420086af206a 0x10c19d89331222 0x334c27e803304de 0x3d4c358866f13c2)))) (q (q (q (w 0x26d41658f2b0d06 0x7d601681f50f4a 0x464690842308d5 0x1084235426f8242) (w 0x203c651801d0042 0x100639f84ab04de 0x464625880f1945 0x150c00e44078e7e)) (q (w 0x10c639f81210a2e 0x13f420084071fed 0x16f456144018862 0x1444059848f1a7a) (w 0x7d439f84010863 0x7d60c0802d0f4a 0x10064bd866f13c1 0xf3c63186a11fd9))) (q (q (w 0x12ae23e83c91ece 0x334c1fd826f0d4d 0x13f43d280330cde 0x1c3448786e084df) (w 0xb146b186a10cc6 0xcc5df86a7047e 0x9bc23e84fd0f4a 0x46423f426f8802)) (q (w 0x100413781210a2f 0x178c632812484df 0x39f470880c51f86 0x1e945878a910b12) (w 0x10a315c48108fa 0x145478d46a79aca 0x38442f18cbb01ea 0x2c3c54885891cfa))))) (q (q (q (q (w 0x11f4240826f0c56 0xb43d2818103ea 0x7d66e080428303 0x1e8457b838b13a5) (w 0x97e12f82fc84df 0x1f72315c373043a 0x10923dbc3bb0786 0x243e2918d331c32)) (q (w 0x2902491c0711ef9 0x4645f449c58c66 0x37d465f88b30dd2 0x151c492873f0a22) (w 0x274e2a587750086 0x26544f0cf951379 0x20b2514c2e31a0a 0x22fc06283051f2a))) (q (q (w 0x17c4ca82e31452 0x28a617189951966 0x1c418580c5117d 0x19bc5b181e50b02) (w 0x28a44de8387058a 0x16067798a34858b 0xb1602182c50e7e 0x26545a28a2d1379)) (q (w 0x22fc49189bc9453 0x28f448649239622 0x248a486c9bd05c6 0x322448649239452) (w 0x274c1628a291246 0xb160218181005a 0x103c5898c6d1ced 0x319464189e1121b)))) (q (q (q (w 0x294439c83d31b7e 0x145a491c2e3132a 0x1abc05b85db00e6 0x1c3c386866904ea) (w 0x32ec0c381c70a02 0xe243cd80091aca 0x8541bd8c63070e 0x7545a28299052e)) (q (w 0x7545a282091392 0x2464190188013 0x248a004c92305c6 0x1ce01681812032) (w 0x31946418a0b1219 0x1cc39c83d30f36 0x60401682c50012 0x12aa004c04305c6))) (q (q (w 0xf4c27b8d630cc6 0x1bc24286e080e7 0x1c34163846d0cc6 0x2c440e38c570a02) (w 0x342c0fc83d30d3e 0x36c46d9816b0a3e 0x9bc6828963081e 0x35cc6b584151316)) (q (w 0x3ffc3d08af70716 0xb402182e30012 0x11429240098302 0x1492022c1fb0082) (w 0x249201dc4350076 0x61e51a816b8a96 0x75610f848519d2 0x61a0fcc121030d)))))))) (q (q (q (q (q (q (q (w 0x134c0ea81f91832 0x234280870d0dc2 0x198c02282770076 0x318c7b38073079e) (w 0xee394871f0792 0xec3888501038d 0xf3c82a83d118f2 0xf43b683c918c6)) (q (w 0x3d9c34f87730b32 0x2417781810f42 0x3c640e3403b805a 0x2cfc10884631312) (w 0x32044cf8f2d0a02 0x318c34f803b0cde 0xb43d081811ece 0x2f9c1e783d10792))) (q (q (w 0xee01683cf0802 0x39ba022c0350909 0xb43d0803b1626 0x1e8401d8b13137a) (w 0x28d201dc02d0302 0x1cfc7dd4073807a 0x24642a589bc811b 0x7e601e8a3683ab)) (q (w 0x307a0fdc18103a9 0x8245f68e2b1f86 0x7ec3378c810142 0xec1c88be70576) (w 0xb43d0800905de 0x357201dc02d0802 0x15ac74a40a1893a 0x8562b9822883f7)))) (q (q (q (w 0x87e3f9882b0789 0x26da114c5d11e21 0x9be5e988330e2e 0x3a6a13ac7171c59) (w 0x1d143f442778b7e 0x9941358230852f 0x3a5457a81d884d7 0xb1608e8aba8577)) (q (w 0xbe2163c36d0ff9 0x13fc683427584ea 0x70415c438b8576 0xf161e78c7a8573) (w 0xe3a200c72d12f9 0xf4466e438f87a6 0x22445468bc4893b 0x5440b744ab8d0a))) (q (q (w 0x5be0ce834082a3 0x2fba1a0c2730d5d 0x145e3428891151a 0x176e02180f11bd5) (w 0x10ee00b8f7b0875 0x11c42f08b6508e5 0x1b861d68dee8d3f 0x330a3f4c4c31725)) (q (w 0x1b4475a482b9882 0x30cc7098c30921b 0x26262898b669247 0x1a14123861b0955) (w 0x323c658461b951a 0x26de5d38e2c933f 0x40fa082c1051c29 0x274e27a84ed197a))))) (q (q (q (q (w 0x1a7a4f0c0171b4d 0x3d0a34fc05700be 0x28a669880f31c32 0x28b6500836f128d) (w 0x2ec05a8267011d 0x8400e8cac811f 0x99e3a58ac0816b 0x1d146398de71985)) (q (w 0x2a462b6876294d3 0x35024f0c01d13c1 0x166c05a4aa786d2 0xd745e445878b0e) (w 0x160c2ca80b48b37 0x2bde4108ee29577 0x2b8c29d85d10245 0x2cfe57989689627))) (q (q (w 0x3a1c2b480c70841 0x23a44db4b458a42 0xbdc40887c7112a 0x2dc4657481186d6) (w 0x26de06f83750ec2 0x2d766468aad1a99 0xbe25b0c3311a3d 0xcac0728bbd02b6)) (q (w 0x32525b1c36f05ae 0x34bc4ff4b658662 0x2bd25b3c58b1ce2 0x1a145024b938b1a) (w 0xebc5a34b9d936e 0x28345ce8940968f 0x26144814b9d93ca 0x69c47d490393ee)))) (q (q (q (w 0xb5c1d78bc891f7 0x11d428a89d2974f 0x2ede21982cf1ce2 0x2efe05a8cbd187d) (w 0x194c359860d150d 0x27dc4f889ef1782 0x45c08e886e950f 0x23742709052978b)) (q (w 0x1a143298c17156e 0x2ade3a2860d0d66 0x15cc2f489b10b41 0x18346468493156e) (w 0x1acc34287450ca6 0x11d42148a1c8b43 0x2c2447784db1122 0x1a143a28653191a))) (q (q (w 0x26c62cc8e948bd3 0x148a130c73704c1 0x28763a885831396 0x1d621c4c3890085) (w 0x120480d435386a6 0x2ade3298d468eb3 0x16862d08aad1985 0x2e523acc5830eb1)) (q (w 0x1cdc2ea8a89099e 0x1c343a18b98899f 0x34140214a898f0e 0x2e663948524972b) (w 0x105a5e6ce4f1379 0x37c77844178cc6 0x3b4c5688d3a97a7 0x2f6e08b853c95a3)))))) (q (q (q (q (q (w 0x31623c2c4d30f09 0x12d42234bdd8cc6 0x20845558a9a97d3 0x2a6e1d788d71196) (w 0x10a5f6cd870085 0x17645f840f181e2 0x2f1e5e3804297df 0x2de2173c2e70085)) (q (w 0x2f225f8cc8d155a 0xda448a81ab0e2e 0x29b601e8a6c9793 0x1a060d380df0d01) (w 0x10a1c9c3930085 0xc0c02141e583ca 0xc1e18380428607 0x10a0f8c1f10085))) (q (q (w 0xc140214327864e 0xdee1bd8042860b 0x10a1c3c3870085 0x29f4021430b8616) (w 0x3d617780f494fb 0x10a073c0e70085 0x3cc02140eb81d6 0x7ae0f5804281e7)) (q (w 0x10a171c2e30085 0xe0c02142e585ca 0x7b60f680428707 0x10a0f9c1f30085) (w 0xbbc0fb4ab5956a 0x7f617781fc83ef 0x10a180c3010085 0x2f940214395872a)))) (q (q (q (w 0x29be537804297cb 0x10a1c0c3810085 0x30740214bf597ea 0x2e7e5cf8042981f) (w 0x10a60ecc490085 0x346c0214295852a 0x30ce62a80429863 0x10a61ecd950085)) (q (w 0x20b40214c3f9abe 0x2ace5598042905b 0x10a563cac70085 0x37a40214c4198a2) (w 0x314674580429893 0x10a58ccb190085 0xbbc6e947c18f82 0x315e6fa804298ab))) (q (q (w 0x10a62ccd390085 0x21ec0214b2d965a 0x31e6673804290f7 0x3a9a640cd6d0085) (w 0x20bc0214c8785de 0x23064608042905f 0x10a644cf950085 0x3da402140ed81da)) (q (w 0x4f609e8042991f 0x10a64ace450085 0x2bfc0214b17962e 0xe5e1cb804295ff) (w 0x402a654cfcf0085 0xbbc2974cad85de 0x32c61778ffa8a5f 0x40d251eca3d0085))))) (q (q (q (q (w 0x14cc0214cbb85de 0x21ae177886a8a67 0x10a37ac6f50085 0x38240214b039606) (w 0x4a60948042997b 0xfa662d03b0085 0xbbc7e1403f85de 0x339e699804299bb)) (q (w 0x10a1cec2ef0739 0x397c02146218c42 0x15762ae80429a0b 0x10a588cb110085) (w 0x20d40214c6598ca 0x27d617789f4906b 0x10a4bfc97f0085 0xbbc4e6435786ae))) (q (q (w 0x1ba63748042939b 0x10a4d6c2ef1359 0xbbc72540d181a2 0x342e1778e0c9a0f) (w 0x10a20ac4150085 0x365c0214d1b9d9e 0x243e48780429a3f 0x3a624c5c98b0085)) (q (w 0x248c02142ef85de 0x28a651480429247 0x1092021cd2b0085 0x3872222c515088a) (w 0x1eda695c60d0d66 0x2b023dbc5b70b5e 0x1d143be8a7f0986 0x46c08a888a9583)))) (q (q (q (w 0x16142cb80b49a5f 0x80415287d69a63 0x34ce8218d828faf 0x196451c8dad146d) (w 0x34d637186510cae 0x20541a18d591a45 0x2a344a28e8f0dde 0x3f6446988bd119a)) (q (w 0x89c4658aab15ca 0x2022691c7450e82 0x132a404c5af0b6e 0x132e4948931166a) (w 0x20fc488856b15e9 0x2a1449486850742 0x245c00c88e11266 0xdd45c989109a73))) (q (q (w 0x245c00c88e11266 0x199c1088f929a83 0x1acc29683d49a8f 0x2abc489452d96ba) (w 0x39fc7b881150746 0x148c2b5852d1256 0x24946a0861b113a 0x26d459182eb080e)) (q (w 0x24a428a8e7d1a72 0x245c00c88e11266 0x24d45428b351262 0xc1c0ed8626955f) (w 0x10a460b88e31126 0x339c2ae82e70ad6 0x24a44988b35155e 0x24cc49a8745150a))))))) (q (q (q (q (q (q (w 0x2abe48b801911c2 0x26125aec4ed19b1 0xdac0d682ad04de 0xd5c3968ebe84df) (w 0x11ac23a805b10f6 0xd7c16343578aba 0x15dc5478b78858f 0x33662888d2c951f)) (q (w 0x9d65958a8d04e9 0x11ac4d680350845 0x2edc38e851513a6 0x274e1678e710866) (w 0xcac5e886191829 0xdac3a283af05ae 0x34b621a8dfc982b 0x305632a8c15140d))) (q (q (w 0x3944a580e92025 0x302460a8a55140a 0x28747b187a50322 0x339c6cc8ac30c02) (w 0x328c245857d0b7a 0x1fc4807842d08a2 0x241c6e68de108e6 0x295627e86510a22)) (q (w 0x3fc4a584df12d5 0xebc4948aa70fea 0x167c5798928954f 0x1e9463785ff12d6) (w 0x3662553caa7140a 0x2a9c4f74c158b8a 0x28ca637cce71c36 0x331c1b7896b14aa)))) (q (q (q (w 0x2fb4436894b1d3a 0x27bc553833318ae 0x1e9450286010322 0x2b0c3cf8a5b18de) (w 0x13f42b28c1514ba 0x340416689be94ab 0x35841b581c51466 0x21b41da833d165a)) (q (w 0x32fc4b589291386 0x31bc52a88750e7e 0x1e940c88a5b140a 0x372c56186010f3e) (w 0x29744cc84fd0a22 0x2b5a4cccc150aca 0x26642e185bd15d2 0x11fa4ccc5650a22))) (q (q (w 0x7624dfce9501d2 0x144465f81811d0e 0x7c6b4840683b3 0x3a1a0ecc1d914ab) (w 0x410471f4aa78a22 0xcf467d8a330b3e 0x2b5e0ce83b50caa 0x1e7c7a584310841)) (q (w 0x21fc4598ad710ee 0x22ac437855b182a 0x1594553886d12ca 0x144465f873f10ea) (w 0x7666b48a5503b2 0x10c64cb86e30169 0x35a40ec86391a06 0x766288873f0166))))) (q (q (q (q (w 0x1e940c88b47140d 0x3054561860114ce 0x27c42de832f09fa 0x10aa43bc1d91a06) (w 0x391c76b81df0936 0x25b2408c6851022 0xe841e08d110276 0x1e741304997865e)) (q (w 0x2044503899714ce 0x268c14087fb1082 0x2a3455183150bea 0x233441087c71122) (w 0x298c342874111ae 0xcbc532887719e2 0x2cb450e80f705ae 0x14444d08c4717aa))) (q (q (w 0x26742b28a5314be 0x76468189f10b7a 0x18742db824e84c3 0x1c6416e8bfb1efe) (w 0x224455583130e2e 0x235c46688cb1042 0x294c6788a630e82 0x3d461945f58782)) (q (w 0x18040b28a9902ce 0xcd42fa84fd1636 0x25b429e80f71256 0x31c74e8cc708a2) (w 0x15a45338429168a 0x1cdc74385210a46 0x27c44ce82610e3e 0x14442a68d030b7a)))) (q (q (q (w 0x59e0ec80d30aca 0x3f645038c0114c9 0x194435887411536 0x25b423984d90782) (w 0x3a74663805d066a 0x148c06288ab1256 0x299c07b8f0b13e2 0x13b42e18c450892)) (q (w 0x7642888cd90a86 0x9840b3843084c3 0x39920b3c5111e36 0x3a1c66e42619c0e) (w 0x822facc190863 0x150c29e801f1396 0x1c7c7438cdd01ea 0x17d4408cd690a22))) (q (q (w 0x17d674e859f0a22 0x347c1d7836f1455 0x1e7c68d8bab0caa 0x30545618e1110fe) (w 0x23142ad888d034a 0x339c62486e910da 0x3a740eb85f518ae 0x59c0ec85650a22)) (q (w 0xdbc67245f58b3e 0x31244b28d1b1a3e 0x9b4181487799ce 0x17438180b711fe) (w 0x331c392853d1bfe 0x2de27e89a108a2 0x2dc446865510ed 0x18043d2879f038a)))))) (q (q (q (q (q (w 0x76427e89991586 0x17d42cf8d6902ce 0x339c288852118ae 0x1c0e4758ab684db) (w 0x1ffc5a588451a55 0x19cc34388cb10ef 0x24ca455cc770e82 0xf0445583350e06)) (q (w 0x31da381c5b70b5e 0x24d4475c685066a 0x23ac48948ff94f2 0x23ae47f870312ea) (w 0x1acc4cbc3c117b1 0x29744b58a5b1252 0x14ac600802d11d6 0x1d02475c63919e2))) (q (q (w 0x296435983331536 0x18e46788a5d140a 0xcd4798891e9333 0xdbc3b88a74933b) (w 0x25440c98a2b06b6 0xf044558931141a 0x31dc34185b70b5e 0xeb47a68a2a92a3)) (q (w 0x255450888ff0326 0x1a0c4a88a77126a 0x1acc54d495198ee 0x25444bb896112e6) (w 0x23ac4cc899d0e82 0x3dc40980d30a56 0x167c2ad84510a7a 0x223a475c63919e2)))) (q (q (q (w 0x2a1c55b895710ee 0x2eac60089f90e8a 0x16dc2d7860d1156 0x27bc4fb891d12be) (w 0x33c447584bf13f6 0x10a4136855b19d6 0x14ac62b852119ce 0x76406985650a22)) (q (w 0x9b62fa81670c72 0x204460c80c50245 0x167c2fa826d135a 0x246c2a0426d83b2) (w 0x2cc4d08123101e 0x123c2de85688beb 0x48c2108543120a 0x72247c5f50e3e))) (q (q (w 0x203e2288543193a 0x18043d280b70389 0x3a1c6b484fd1586 0x71205bc5110a42) (w 0x1ea42ff860309fe 0x8dc1508b5490ef 0x17a44ba89c70782 0xf0467045e991fe)) (q (w 0x29744b5892914b6 0x2a1c4fc45e98bd2 0x18e467885e913f6 0x10a426d8465005a) (w 0x24a419a89ee8bd3 0x2d047908741111f 0x22ae47788f11122 0x32343c0834913f1))))) (q (q (q (q (w 0x81c35983499156 0x11cc328830303b6 0x1dc443b802d0bd2 0x52412183511dca) (w 0xd2410341498852 0xb4205830303b6 0xa4c04b81c51802 0x194435886db047e)) (q (w 0x2efc4c08eaf09b2 0x5242b480b516ba 0x15c02e805f016e 0x123c228880f0a72) (w 0x3a1c29080f50852 0x17d438f87250e6e 0x18e40ec85650a22 0x2de1368d6902ce))) (q (q (w 0x842de881117a9 0x6467380c50a86 0x33ec68f41499ad2 0x2b0c68d879f075e) (w 0x21fc32a83351c22 0x1ba4436855b111a 0x144439b88111d0e 0x9b40b381d90aca)) (q (w 0x52405b85c71d3a 0x19548208a2a84db 0x3bbc68d8bab1b36 0x347c60a8e11034a) (w 0x2eec436855b118a 0x315c62486e9165a 0x35a40b381d90aca 0x144405981d71d3a)))) (q (q (q (w 0x75e2e389c31832 0x9b40eb8e8701e9 0x2de2888149016e 0x24d459183c119f9) (w 0x18e4806891d1226 0x25cc55b83788293 0xd1412e896f12d6 0x2b2c56a8ee30a3a)) (q (w 0x208446982d71442 0x233444888d70f8e 0x33c43a088cb1696 0xd6c48141d78c72) (w 0x27e418d877113ca 0x27dc63b8ab70d06 0x2c1c63b425d93de 0x297453b88ff04db))) (q (q (w 0x97451081d706b6 0x235c46688391122 0x18e467881530e82 0x3a8438f80d91646) (w 0x203c07b81490a72 0x14842148e9d1ad2 0x2dc5f687370a22 0x5262b281d902ce)) (q (w 0x1bdc2b484f30039 0x2b0c300847302ca 0x15c02e814909fa 0x1444228880f0a72) (w 0x52638f80b71ad2 0x25ec150866f1f6d 0x137c43789651b4a 0x21fc27e8b0f0caa))))))))) (q (q (q (q (q (q (q (q (w 0x22cc436855b0842 0x144439b85210292 0x3a474a81670aca 0x13f426f4149816e) (w 0x5244d085f50ab6 0x144405b8e9501d2 0x14442918d6903b2 0x19cc41087d4816f)) (q (w 0x1d0463b836311ae 0x3540ee81df1442 0x35616b860d0caa 0x255449b814d1dc5) (w 0x35632a80d501be 0x1d145518b7f0ec5 0x244449a83c106ea 0x2c6a06ac0d51226))) (q (q (w 0x207c4e387d91aae 0x254c771819301be 0x3544ba8a791266 0x296c1e08ad081ab) (w 0x29744b5894b1252 0x1f0c46640d581aa 0x37c1ba81498e82 0x24fc48e89f9029b)) (q (w 0x34c59180d50fe2 0x5963a28f2281ab 0x1e9416583411e55 0x59e4da899d1622) (w 0x75e3d282cb1e55 0x9768068b731265 0xebc6808c091455 0x19541e08fd88527)))) (q (q (q (w 0xa4c5028f8512c2 0x2842149c25d11fa 0x3d8c4bb895519ca 0x136435886fb0526) (w 0x71464d8607013e 0xc141ad834103ae 0x38c400c8b1b00ee 0x149421480d502ce)) (q (w 0x144462280f7022e 0x328c66c84ed0b86 0x3cfc2b5858d017e 0x15f40108543018a) (w 0x162c2c4801f080e 0x10a406a882d016e 0x311407b81170a4a 0x101c6518cd90a22))) (q (q (w 0x15ac2c680bf003e 0x842a180c51e7e 0x2dc2c585890afa 0x59e00c8c50813f) (w 0xfd2149c1d71a09 0x27945d5883919c6 0xd043b1829311d2 0x1d140c9816706b6)) (q (w 0x24fc48e895f13f2 0x15ac06a809f13f6 0x2fc009858d0b16 0x38c46228cd9080e) (w 0x10a479f811701ee 0x7c65185c30a4a 0x15f40108543018a 0x27e28880b70b12))))) (q (q (q (q (w 0xd046e88293140d 0x2b446288a6506b6 0x24ac0c983c1066a 0x253453389f112da) (w 0x162c2b5809f14ca 0x101c00c80130b1a 0x45c7188c4519b2 0x328c2e185251e7e)) (q (w 0x842a180c5003e 0x144405b85890afa 0x33c419a883e813f 0x294c4f88a630d0a) (w 0x2e7206aca6514ce 0x59c28b87f50ace 0x1d143b1835b0852 0xcd43a088cd151a))) (q (q (w 0x25ac8158a5882cf 0x1d044658aab02ce 0x1c0c72d4167866a 0x296c4ba8a750782) (w 0x2aac21480d302ce 0x59e19a87411196 0xa4e52e88ff14ed 0x2ada0b3c42902ce)) (q (w 0x27bc4fb89f91056 0x33c40b3431b93f6 0x2abc06a84290636 0x45c79f8525013e) (w 0x150c62280f7018a 0x7c203802119b2 0x162c2b585110a56 0x2dc2c685890afa)))) (q (q (q (w 0x11b46638044813f 0x14442198ebf008b 0x11628f804482cf 0x296c4b589971251) (w 0xd260168a0c8683 0x1d0463b8a9b0d0a 0xcd45e3893086f3 0x396a1bcc379065e)) (q (w 0x1c0c19a840799aa 0x25d44998a750782 0xc6c149834106f2 0x38c466c852b19e2) (w 0x10a422c816701a6 0x24aa149c5110a4a 0x1364358829301aa 0x10d42ad8e9d00ba))) (q (q (w 0x1cfc0b380450a4a 0x170c62280b301ee 0x2d746518cd90a86 0x15ac2888459016a) (w 0x2dc2c4857d0b16 0xf044ad40d5813e 0x27244d989c71fb2 0x2c6c2398651136a)) (q (w 0x2dc2c5812300ae 0x35466c84fd013e 0x2cc39f84490a86 0x2ac424241678a22) (w 0x1162248511008a 0x25ec1d781d7130d 0x26ac48b83351fb2 0x16242c582410d5e)))))) (q (q (q (q (q (w 0x59c74e8045201e 0x2dc04f84fd0b86 0x3544fe8511188a 0x3a740228983135e) (w 0x13f404f80b702ce 0x1cfc2e18cd901aa 0xfd20b3c5110166 0x2f1441c83af2082)) (q (w 0x1d040d287a511ae 0x403c4628e35066a 0x245c49d89af1356 0x2640c280151306) (w 0x13cc02e8123008a 0x16342c581670d62 0x336427e809f016e 0x112462285c30a86))) (q (q (w 0x2cc39f80d513fa 0x19bc36140458a22 0x5c211842108d6 0x13f4022801d1a7a) (w 0x15f42c4809f01aa 0x9ac3244045816e 0x46c79e8e37131a 0x8446478533022a)) (q (w 0x27e73683048133 0x3d92059c25b1955 0x342428b8d530062 0x1e1a05bc685151a) (w 0x35639b87550b9e 0x59e16b832f0629 0x154c423887d0b71 0x61655587c90efe)))) (q (q (q (w 0x25d4520887513f1 0x21d45a64241949e 0x27aa135c03312c2 0x9ae1358293808a) (w 0x14842568f5f0ee1 0x3aec76189df1be6 0x47c288873f17ce 0x280c4b489ed132a)) (q (w 0x18cc120826b146a 0x9e41d983c3077e 0x1b646be42418746 0x3ee07d89a684d7) (w 0x5d218dc725060d 0x1e5c1c7415182a2 0xd061958ba682eb 0x10bc34c86690c5d))) (q (q (w 0xb5c1b48dee86f3 0x38b42508692871f 0x18da205c36b0ec6 0x220a217c66d03da) (w 0x42423a448f8332 0x1acc51f44ad8cd2 0x2ff4148870889b3 0x103c0f283cc89bf)) (q (w 0xb2c3cd8b8b1272 0x3c8406d80a089db 0x183432a861f15aa 0x2b40d280828143) (w 0x11dc25d84c10162 0x1f2c42582b11c3a 0x1eec3da87bf100a 0x1c4484888b017e))))) (q (q (q (q (w 0x8cc033807500ee 0x2840ed81dd03be 0x804101866f09da 0x2d2c1aa83d503fe) (w 0x232c3e387d11122 0x18343a088d7119a 0xcd450989910caa 0x2804165892513d6)) (q (w 0x1b1451c86cd0d62 0x353c51a4083947e 0x28dc492854b0866 0x28043cd86c50106) (w 0x3d4c51a4083947e 0xb2c04189250a96 0x20e51f8a010f36 0x24942a584fd1469))) (q (q (w 0x20e04189ba815b 0x20c0c0854b1469 0x4a2041c9251402 0x1c5c3b040b18376) (w 0xac6253859c8253 0x13061ba85770f85 0x10f2276c4f11a51 0x10f62ce90110d2e)) (q (w 0x13f42c0854702d5 0x3afc01a8cdd0a7a 0x13bc21e85130ab2 0x11c423584a709fa) (w 0x2472279c6690866 0x2c8c2a589d505ae 0x14762a589328a2f 0x145c2a1c54b1221)))) (q (q (q (w 0x200470d82070a3a 0x5ac2ac80f519ba 0x76c34b859d0082 0x3ebc31783791d7e) (w 0x19a421987210e46 0x337410242078bca 0xb2c102cf670f5e 0x26d4591891f0d36)) (q (w 0x19a421983090672 0x19a418482048a2f 0x81616584330d36 0x313c16185591921) (w 0x23a45bc90190f36 0x81448e8d490f8e 0x36433483090596 0x816219869b06ea))) (q (q (w 0xf1c3b28b7115a9 0x377434981e302f6 0x2a403f807b0be6 0x22bc3f388030566) (w 0x1fec3fe87f70fe6 0x58413e8259068e 0x400c1fc8bc916d2 0x1f1448c8205123e)) (q (w 0x13046068833110a 0xdd4490892d0a2e 0x15ac37186150a96 0x332421e40a981b2) (w 0x27f433484331df2 0x150c054851d02f7 0x81c0b585e51e7e 0x162c03940a98a8e))))))) (q (q (q (q (q (q (w 0x8162a48a3482d7 0x259a103c0a90b01 0xfd41d180f9031e 0x353a07cca131476) (w 0x3e4500818f8f4a 0x4cc0b1807d00f6 0x2a1406380c5034a 0x34b403b84231212)) (q (w 0x1f643e288331376 0x13342688c0d0f86 0x29046d783750e92 0x10cc184893d128e) (w 0x19c16784fd0cd2 0x1e203dc33b120e 0x342c0e18ebf006a 0x10cc71c818f0c0e))) (q (q (w 0x1e9448384fd0cd2 0x15ac2a4807a80f3 0x81c2c480a902d6 0x342c75f407b89e6) (w 0x1f62198075006a 0xfd40ca83a31719 0x23e425781a90546 0x1f14419891900ee)) (q (w 0x247c6568c0d0f86 0x1334268837500f2 0x244406c84b50e92 0x844908933125a) (w 0x1ec54280c7018a 0xb3c2c4807d0846 0xc240b58207120e 0x13cc2b586690866)))) (q (q (q (w 0x1a0c4db40798152 0x27b4528862f0e8a 0x306470d8aa90e42 0x11449385110866) (w 0x1e0c5728a5080f7 0x19a4161870b0d62 0x8ac0fb40c78b3e 0x202c55580c704c6)) (q (w 0x3b3425881db0c46 0x337403d85590b3a 0xc24231807d0846 0x5ec5278f3f0cd2) (w 0x13cc493833b1292 0x31e0548079008a 0x1ee79f80c500f5 0x18dc38082391379))) (q (q (w 0x156403d848b0082 0x252406384750562 0x3cfc022817b149e 0x10cc18480a900f2) (w 0x241c2ce40798cd2 0xbbc396807106f2 0x26b44e68ebf183e 0x19a421980790022)) (q (w 0x145481280f480f3 0x1e429085290e5a 0x7203cc6690866 0x10941bc80711dfa) (w 0x2bd4396851318aa 0x10cc18485210906 0x11ba03dc0790cd2 0x278462a842509de))))) (q (q (q (q (w 0x19a421983090a2a 0x74277863c8153 0x3e62a588be818f 0x2a475f80e91166) (w 0x165c2c280c70b1a 0x10cc334807900f6 0x2a403e84ac8153 0x10cc03c807b0b0a)) (q (w 0x32a424240798cd2 0x262439689e1018e 0xc240788b7b1d7e 0x10cc03c855d0cd2) (w 0x148427e843c80f7 0x11fc242842508d6 0x157433483090846 0x1ee03d843300f2))) (q (q (w 0x1ec06384f72091 0x19a403c8b030866 0x1c847708c2a80f7 0xc243348b030916) (w 0x1e429085590aba 0x1f603d85130866 0x27aa054c5490159 0x8da056c101020a)) (q (w 0x18c03e842f0e02 0x2c0c245904900b6 0x1e403d855d0612 0x246202dc4330cd2) (w 0x16c23880710152 0x14842ac87211dc2 0x1ec24590490a26 0x1e42ae83091606)))) (q (q (q (w 0x11c202dc4330cd2 0x2f34031c451198e 0x156402d8b8903da 0xb3c289848b0a42) (w 0x1e42ae8b0300f6 0x16e33484330612 0x1e628a851313c1 0x1e2203dc2e70e65)) (q (w 0x1c1c5cf407d9672 0x3a454240c78ece 0x1be03784ec8203 0x156a082c63b1879) (w 0x16c79f8c5701d6 0x63e27e8cec82f7 0x30aa0fbc5710aad 0x24ba0eac1d5008a))) (q (q (w 0xed428542078b52 0xd74026422b999e 0xed46e18f5a84b3 0xace1d9894e8547) (w 0x387212ac2551749 0x1df43f98713108a 0x9ec24442c39b3e 0x13c55142ef9ab2)) (q (w 0x2740324347975a 0xd760ed8f20813b 0x1d0c3898e530ee1 0x11401e8a4286f3) (w 0x349c32b8a20885f 0x2b1c80f835b127a 0x20c2c58b531cd6 0x10bc2a483ed1322)))))) (q (q (q (q (q (w 0xf4492442f808a 0x10be217843d808a 0x1aac237c3eb081d 0x120e0098cf688ff) (w 0x2b0c7a984d30039 0x413c37a82cb0842 0x2ad4216843303aa 0x339c58c8e750ea2)) (q (w 0x162c3d183ed1cda 0x12b61658f528917 0x10bc3ba847f1c75 0x1d4c580830d1cc6) (w 0x134c25689ff08b2 0x162c3d1847d1cae 0x20645958fe488ff 0x2f9c14f81ff062a))) (q (q (w 0x2c0423f835b07fa 0x28644ff80d90ea6 0x11f424582d7065a 0x398c05684d517d6) (w 0x116421e8045061a 0x162c72b84d3095a 0x19b44e943158f46 0x7042568459062a)) (q (w 0x1e8c72b8beb09a6 0x21aa18ac48b0b16 0x2fdc304432d859e 0x162c3d1875916ba) (w 0x2f9c14c8cba87fb 0x148c07a876f003e 0x178c03c8d2d0ea2 0x19bc0eb82cb095a)))) (q (q (q (w 0x384427e8b0f0d3a 0xc5419683fd1586 0x11421787750f46 0x75e0ea848b0b16) (w 0xa7c14cc2b503a9 0x32dc643876e856b 0x3ea45d643158e9e 0xcb61df88171556)) (q (w 0x1d5c28a86130c41 0x83c37488b318b2 0x1ce417185330642 0x15c19243bf98f2) (w 0x794160820f17ae 0xefc6078b390dd2 0xff639c82e3122e 0x794459882f1851))) (q (q (w 0x32545f28b950c26 0x183c75c8917173e 0x10be39f829505c6 0xb8c30786e912fd) (w 0x3cc44da83390e7e 0x31e4459443d923e 0x8c4148831e88ff 0x7b433586e9041e)) (q (w 0x3cc448b8c9518b2 0x19bc118448b8672 0xc04107831f0522 0xce44da89170dd2) (w 0x10a256c91f1e62 0x3cf44898ca50ad6 0xf44998917181e 0xce479882e317ea))))) (q (q (q (q (w 0xd443e044af923e 0x2cdc10782511166 0x1ce449a84af063e 0x12b44bf8bf50e46) (w 0x26d463c891706b6 0x10f44928f3105c6 0x14821a8c91f0672 0x15ac4778891190a)) (q (w 0x3cf44898ca5199e 0x244449a831f06de 0x3c45a78a27041e 0x2c440ed81e50dd2) (w 0x24cc1a88be5060a 0x24a4806860d007a 0x10f44928c790916 0x26d448b8eb91256))) (q (q (w 0x247c798833905c6 0x308458d892686a3 0xff44898935076a 0x46c03080571222) (w 0xf437480f11266 0x247c19c89b51e62 0xce4078863106a2 0x18601e8933123e)) (q (w 0xce479882e3060a 0x46423f443d923e 0x10f463a847f8c1e 0x3cc419c82e3136a) (w 0x22ca21ec351123e 0x82463a8ce90c1e 0xb8c48b8b9f007a 0x122e798833918f2)))) (q (q (q (w 0x12b630781191165 0xb8c39c8b170641 0x32942b5890e8983 0x245c26084cd926a) (w 0x1332268c2e3060e 0x24cc1ad891707fa 0x184183843d0916 0x244c17184ad124a)) (q (w 0xce463c88b3022a 0xd4448f8f31136a 0x310410484d0899b 0x22cc08a8913099a) (w 0x122c499835b122e 0x12b44928061087a 0xce4171835118f2 0x133648f8f31136a))) (q (q (w 0x245c620866f1f31 0x300c65244d185c6 0xff460789351a2e 0x83c02b891309a2) (w 0x249403084cd0236 0x31e42458933095a 0x3cc419c82e3136a 0x10f41ad8351123e)) (q (w 0x40f40688b3480c3 0xff6461832086a3 0xb8c39f84ad12fd 0x2ce41078d16887b) (w 0x15ac49a890f0a46 0x2fd448b8bc70a5a 0xc1c0ed84ab113a 0xc141ad8c591252)))))))) (q (q (q (q (q (q (w 0x2ce449a44ad85c6 0x24ac2998445095e 0x24cc21e8925095a 0xc145fa835b0916) (w 0xd4449882e3122e 0x3cc419c8c7900c2 0x333a21ec9b5123e 0x2f92222cd4d155a)) (q (w 0x2ce41fec1e507fa 0x24a44898445126a 0x34439e811b00ae 0x83c48b8533191e) (w 0x1116171860f124a 0xc9459c805707f9 0xb8c48b8739077e 0x91429643bf841e))) (q (q (w 0x19b476f424586de 0x24d4122892903da 0xdbc222892b077e 0x2444492803d1266) (w 0x1ba4078820f0c1e 0x1844988351087a 0x3cc44da833905c6 0xecc2d54061923e)) (q (w 0x3c9c64682270b4a 0x115c4658aab0d66 0x7b63a288cd151a 0x91648880f1187d) (w 0x24a46a6886706b6 0x2a340f6892b01a2 0x1b8c1a88741119a 0x24d4030892d1242)))) (q (q (q (w 0xd6c61f41ed923e 0x11e42a3857a86a3 0x29c2d5885917be 0x25144e7868f0752) (w 0x54c078835116e6 0x18b431c892d1242 0x34449488cd151a 0x1d044658aab0e8a)) (q (w 0x3c421a8c91f00c2 0x7521fece7d10a2 0xdbc4e783a30a66 0x24b449083511222) (w 0xd4648f80610c72 0x10f61ad836f0489 0x20e455583511f0e 0x1843a088d71196))) (q (q (w 0x388a1a8c745123e 0x8ac150835b1622 0x3cdc47c819f15ce 0x246410880991226) (w 0x18448b83510ca2 0xff204cc931123e 0x13f4078822b9746 0x8542b889271222)) (q (w 0xea42d58ae51fea 0x24841fc83f30322 0x3e1c6678913125a 0x15ac3a28061123e) (w 0x21465088b286a3 0x3b2a042c5a30366 0x15c44938ff50372 0x140404289110aee))))) (q (q (q (q (w 0x2162b587451242 0x6a42b88d85179d 0xf847bb41b38e8a 0x24442d18c411166) (w 0x23e40ea8c790366 0x1a3c1a882a1010a 0x10f412e89451f0e 0x12cc5558ccf1226)) (q (w 0x235c46688cb1072 0x24a4806860d0e82 0x24b448b892100b6 0x1d14171891f00c2) (w 0x264498892b1266 0x24d449981ed1266 0x16c8064085807a 0x6ce23f8c8e8133))) (q (q (w 0x7b617180991232 0x2a520d9c2e30365 0x1acc5a58aab0912 0xf479f892484bb) (w 0xfe60f481d486a3 0x166401e85651249 0xf475d892487fb 0x3c4431a804119ba)) (q (w 0x1ca43a885950a3e 0x1db43b9871f0e4e 0x203466e40418d4a 0x2aec6518ebb0a76) (w 0x3be421985651992 0xf4492873f0a22 0xd441fe80410f42 0x245c5f38f67106a)))) (q (q (q (w 0xd46124041879e 0x131c21a846d06a3 0x328c75d853b0c76 0x245c2ca85831576) (w 0xf449285110e7e 0x24ac0ff8dba87fb 0x3a1c210844319d2 0x144448b8cbf0a42)) (q (w 0x16a401e892507fa 0x24d401d86e31262 0x1044948033124e 0xf4448983d30746) (w 0xff61718a3c8083 0x26d41fe8cd3069d 0x60432c8c7319f6 0x1e3c2da88ef151a))) (q (q (w 0x3d9c1d18045124a 0x1d141e88913122e 0x24cc1e989351252 0x33a4711434f8082) (w 0x3622210d00d0422 0x245c67488b300ea 0x150463e892a887b 0x10f40ff831d0422)) (q (w 0x1cfc2888421197e 0xf245808547124a 0x23c444f8929122e 0xd3c49385a914fe) (w 0x24cc1d183d11226 0x7541e989350082 0x182c39e8d46869f 0xbc4733861f1256)))))) (q (q (q (q (w 0x31cc67d89b507fa 0x1e940c08b350d0a 0x24a43a28547124e 0x224454689351266) (w 0x24d42da878f11de 0x332c32143c99266 0x227c21e81ff063a 0x29fc67d88f1136a)) (q (w 0x11465f89270b52 0x403449285110e7e 0xf3c48b8f670792 0x104499834f0746) (w 0xf4c49a83d11226 0xff6494892b0c1a 0x198c20b86f908d5 0x110c22787a7063a))) (q (q (w 0x14441fe804515c6 0xe8c1a783c9124a 0xf4c48b8f67079e 0xd3e02083d11226) (w 0x24621e4ce2903a9 0xf2630883c91baa 0xb4c341856b0ebd 0x2a344da81e919fe)) (q (w 0x3c9c35988ef1fb2 0x1d1402d8931207a 0x24cc1a783c91256 0xf3c48b8f670082) (w 0x1061e989350746 0xd6c1b7836b0489 0x1d14020891f0ec6 0xd3e31c8098848b)))) (q (q (q (w 0x8544928bed124d 0xdac1af8911010a 0x1dd448f892106de 0x201c7fc8e80842b) (w 0xfcc25086250bd6 0x153c10a8a2b128a 0x1afc4ec86bd048a 0x233441c8a8d1fb2)) (q (w 0xd3c67d874111ae 0x1841d1892d1242 0x24c43a28041123e 0x24940d981d4842b) (w 0x24843a0841f010a 0x24ac3ba891f00c2 0x2140f689248367 0x1c2c16688f883db))) (q (q (w 0x139c17e84fd015e 0x249c740885f1232 0x22b42f387ff0c32 0x2ef464f86830942) (w 0x2a343e7877f1c5a 0x20c441988371556 0x9fc14586c107e6 0x1d1449689210476)) (w 0x1ac41b586511262 0x15f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,419245490366227134823456305071734728589318),(4,106115153920052),(5,224307217989731),(7,3456732573873856003056359062939966033562222596),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,178125984538633),(20,1315106069726666765),(22,16107708528),(25,139103321989303),(29,1144053406526529648),(30,2072663),(31,139103723774005),(32,106115691372568),(33,120960373202996),(34,1843415),(38,11363464597822077575188),(40,13208337187768711176199),(41,32039153918684608174850087),(45,1974501),(48,12885368856),(49,1044957173770649735),(55,113812608000135),(57,139103255052384),(60,14161658060),(61,9224480046622016954420),(62,633902378359595186575514108066),(64,76171182117839141103780036),(65,1148535560240545856),(66,9371810781184060194840),(70,1139528915506970783),(71,515044717463179285298995593348),(73,370272078236985594391291418254612587675654),(75,4422080338314117699579800034803847),(76,132506587045912),(78,62569216823395208158838919),(79,1139516820543406132),(80,7221300421097760810281268876091398),(83,14905541226988472623148),(84,132505514156057),(85,11806208971939372064785),(86,963870386418819095),(87,3434487644787571139405284931973179011659849752),(88,8892344059557907259444),(89,13134550210374361554989),(90,131956026753228),(91,567611759503734256304188192348828246310941),(96,4685909879624235917343),(99,42041724011790268927789950927698673716),(100,74357276821027540949966995),(104,127008962437172),(105,1491011),(106,1153061708313092311),(107,968374535534575763),(114,314474552821352054828417941533),(115,86321663205428),(117,10000425012),(118,671110015247155224),(120,10537312308),(121,10000310324),(122,702643465285042229),(124,1008886589873487897),(125,6288274916704792318260056982446086),(126,8322211907),(128,15369216147),(129,14647012062339038109700),(130,8855405533766356074548),(132,132505782591621),(134,13208949690512576405571),(135,77380587633773209278914584),(136,13577312602189103489072),(147,117659959279767),(148,1711436585125773363),(152,124826276857169123924820030),(157,1080985970789310621),(158,77075441242078467832651828),(159,9224385467181551575197),(160,8080498149338322731155),(161,63475505413779753958277267),(162,8080642276071874658451),(163,96718751334932021088870425),(164,37782769200088648121753620),(166,37782769200086448896974873),(167,981889732597473426),(168,465521675725584822268471689356),(172,2576175538829464527169595507990557),(175,1711436585126035507),(178,63473212974265539158703144723340951583),(179,1396146124611698710),(181,139103053725792),(182,32040297616812779986280454),(183,2576098772038406225590269455310868),(186,1148557006153900205),(189,125908510883892),(191,1139543212245655721),(192,123708011634800),(193,140204712927451),(194,562167574122520064091573787716445307912210),(195,15034138710),(196,216060880781411),(197,11806208974138932191257),(199,1085491220153893021),(202,386578382959305066761281567924922548912145),(217,475424288127869396703104188440),(222,7121298999746992775313),(228,9408979014204631015586),(229,1148557009375518910),(230,1139543210634780829),(231,1148550411231920335),(232,1612345298226036774),(233,77380587638373577205080233),(234,168),(235,139103321989175),(236,123709823836343),(240,1315079681447600132),(241,1315106069726666756),(242,95119098552372),(245,92919806599220),(246,76775681740964221413654552),(248,95118292983860),(249,125905692565556),(250,106115154288692),(251,1062190337140148175408543801370),(252,139103523487844),(253,10537181277),(254,1026915284114505781),(258,123159664394265),(259,1720444883153936415),(266,57732959966955400457936920),(267,8560329705974398378119),(268,1040435979809603719),(269,279808000370424893023302664236),(270,1711437685778645052),(271,262462633466165444101101944862),(272,1035927981732978822),(274,8560329707622524969126),(275,113945870734198511432958029),(276,8228216244057733849112),(277,68010194857552017374740504),(286,1806001728584532012),(288,572025328839942191),(291,126035128867289459990233148),(292,76776087835077566113988807),(293,37782916828106974120345656),(294,13154099221),(295,279807395833728110513388732462),(296,102266259734690),(298,93089501971847110858252333),(300,11363487115820214427668),(302,124826276857169123924754470),(303,93091309770781282659573780),(304,9076766472547482501255),(307,21103989431939094691250178431488901150),(309,9372026980363983839438),(310,626473225859542459216151740472),(311,2535581007548732757490821440372753),(314,1032479775680659593313728765972),(315,9445881510652964200638),(321,932353987671367816),(323,8620969961438410917737639629439023),(324,945896811412502722554310058062),(326,1080964527896445060),(327,13577600837514064363600),(328,105016045478050),(329,123707272642614),(330,1107986125392363572),(331,314474552895139031673011953689),(332,12953460911),(334,131402243891334),(337,314473645684265488836488069151),(344,9298167940976811319452),(345,14093884491595489222703),(346,8781519478279179124878),(348,631423777828900811304695251101),(349,120956816244849),(353,4259929638372505564529667108835480893705797676),(354,1040449725516734599),(355,15089999660526313381934),(359,15369773275),(360,1153045214363517088),(361,125908846715044),(367,9445881518900173848699),(368,14646976032994075500562),(369,12282388532),(370,12550823988),(371,12013690932),(374,11363757331797856657444),(375,945894393560854487196821233711),(378,881445952805698018997334089749),(383,4686036006804967112760),(384,103914923008052),(385,103366039732276),(386,103366039601204),(387,97867541938228),(388,1876131),(389,103365100077108),(392,113945944395045975534002214),(394,348491518001465399547181101263222794846261),(397,135800693096500),(399,104465886920854),(403,1107989974219931700),(406,124826276897675129070723119),(416,38385793119740276307656724),(418,11437256077716543168534),(419,11437260579666835972103),(420,16107044928),(421,130870721258093759498174490),(423,132498198421528),(424,118210654445701),(425,1144052860663316669),(426,1612349146651205670),(427,72544109497566628746117172),(430,13134824931601234567236),(444,881489780646695517812570234948),(445,106115557187636),(446,9408924972109620846761),(447,33853833920188962826453008),(448,851275997957562420),(449,139100906020916),(450,1040432131183263807),(451,106115557072948),(452,106115556941876),(453,70126220946841418920501361),(454,1085469776657326242),(455,160950945523586525863275110422),(457,103915459944500),(458,139100905906228),(459,16979828788),(460,15033098264),(461,1044958821762605192),(462,5111711971772292256281481385705525),(464,38388006945228841804013597),(469,14905446628856175190060),(475,6936696433976968110220),(479,631407455227154967484627845144),(482,1040437629077045423),(483,311992928758686608703401328670),(485,869299742987010207),(486,140200686117036),(490,13208364209916567396422),(491,9408974489714014150812),(495,1148522919883980959),(499,626473528865958842727098843298),(501,1144019320927789214),(504,7646725943238417499071848217174048),(508,15369347237),(509,9445818460806594437293),(511,38388006967746290789105719),(512,1044962121304432775),(515,38387564205356127059689528),(517,7708216907519667890909367100678188),(522,77380587593311188155629620),(525,13208440776058102145091),(526,93394205601230858849075253),(527,933445177628094913627862581301),(529,896305396087570564),(530,950348591616016516),(531,124804368744580),(533,178125984538628),(535,76472491014828641015463960),(536,8117513234125992140853),(541,981897979001733253),(544,108203030288100962368938063),(545,1040449724644516002),(547,1468220762757849094),(556,1966243),(557,1035945575865442438),(558,96716463925153882997776413),(560,38388006967746843095318584),(567,633902074024950218950148726942),(573,15053020595190753755202),(577,100066162565253),(578,932334193106534532),(582,15385134050510213914643),(583,314474552489432272435614572573),(585,14093884496543895789647),(586,124826276857169123925016614),(590,869295344537821319),(591,703177750449056501326776868884),(593,126941195970631135958433804),(594,1044961022799651021),(597,126035128889807458127020068),(601,126035202730826948493983789),(603,13577312604388730724423),(604,4169432570757894053905),(605,13208337187768711651407),(607,7181353014),(608,631404734627538493006247264308),(610,14499438108649850052614),(613,72543961455162702881554456),(615,9445881522746920943823),(619,120960306020489),(620,8855400995527280353366),(623,42540468506038256817591281268511187106),(629,277330608654923736974124138512),(642,8855446084306689687696),(647,1801489334743490578),(653,9076816019291618295955),(654,16912449633),(662,7261417112660377793911753280249916),(663,348491185552425198702022601020603205074997),(664,1013431975908974737),(670,122060220711062),(680,206715770167352),(682,13208337187768711503919),(683,129661795582611912733114394),(685,131951194325124),(686,13154541620),(687,628947897159989211547749826710),(688,9076816020391130185906),(690,15369732311),(703,9335065932723589333078),(704,15034138720),(707,1139542661952815261),(711,64681368659495298676523040),(712,118210789040263),(717,160950945634271493906367774740),(720,21104030014092485154350856367713730626),(721,100615985537171),(722,1720444884026400827),(723,106389051208812818512216095),(725,2576128491667288936085707345477676),(733,144295676237479092629783422816950273032236),(749,106113879220276),(750,1144037465621446814),(752,1071984270166769830),(764,9335178524913900683425),(766,8117414157133750182035),(770,16980418723),(775,968374537145360519),(777,15436906723),(781,126035977494082992298827836),(785,93091900048575592447320089),(787,107599010140684363212816420),(788,59544208811002853518180408),(789,940927521831035310835316924436),(790,14020088513049668362285),(797,1080982120351064196),(806,9445881510650816422063),(814,1085497268072390820),(824,14093884496544566468639),(827,1603340298196131876),(829,1711436585125773371),(830,6752310062980900307046),(831,93091014645394101443600404),(832,792374714829082662683344609305),(836,111234310058345647269781549),(842,37480722248663321169739820),(846,139104395993293),(847,8560329701575210754183),(849,1148541613997547677),(851,77077913330981370321977396),(852,631415919036265032420110344324),(853,1080994217999302828),(854,1153045214363123871),(855,1135037413527748780),(859,108203030288100962167349295),(860,14020088508101261893661),(869,1148557009375387855),(871,9445818460806728515759),(873,77078356093389128183595165),(874,140200551833772),(875,1148541613930717359),(876,9372026984762030350542),(878,42374132432687432042625728914939805858),(879,1144046262788145326),(880,160950341060676716899420332054),(884,81922609283096),(906,14093884491596093415511),(909,9445872513895646904477),(910,15369732244),(934,15385156547615750807578),(939,9408969986661927780404),(955,11437260579116945711126),(957,1365185175439622160390),(962,131957436178623),(966,1153061708313116862),(981,76473413590753348012212412),(984,93696436745360301518741529),(985,9408911456361728368806),(986,1787965337157812228),(987,314468810017930061362114166815),(988,1751958533056086060),(989,1823994134176776196),(990,3318039),(993,126035128795207673676472340),(994,3514653),(995,3547445),(996,1860053722890649650),(998,3318031),(1000,3547409),(1001,309519165776192828636427362333),(1002,421967749342159459622661977496996930535428),(1003,2576145825244878819315182056243225),(1004,3514649),(1005,3547417),(1006,262470492037476332793191841836),(1007,3547421),(1008,206715165876279),(1009,3547423),(1011,3252517),(1012,2271904730338006225373277352116270),(1013,3186983),(1015,3252519),(1017,1769972931565568044),(1018,38388006751547119590645782),(1019,1783483730447679532),(1020,32039854985043497856811012),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14499618272979467206722),(1024,140202431144086),(1028,4237314471934693842528055072423750118110912543),(1030,8228180210862131421317),(1033,138003609215111),(1034,1711436585126060123),(1035,3383607),(1037,3137847),(1040,3547447),(1042,14942340130748496445506),(1043,126034501605920164077404172),(1044,1711436585125814331),(1050,8449478085502699847732),(1052,3547457),(1053,3252551),(1055,4686036004056255397944),(1056,3318085),(1059,1787978535861379090),(1060,3318087),(1062,3285353),(1063,126035128804232467466305562),(1064,1013430326641557663),(1065,77078356160951921304895650),(1066,1878068121400131634),(1067,1945622115810689074),(1069,11437274089915626545177),(1070,127008492937426),(1073,7647042893973143025875772632375316),(1074,5829873724570430832665),(1075,933445177628144475216412164125),(1076,3514711),(1077,77380587539285588571701301),(1080,4237314471934693842528054887920280583996391470),(1081,77078319244940828349309135),(1082,123709488029855),(1085,896305396288897076),(1087,1143994578694602878),(1091,3514721),(1092,1040449723704950919),(1093,963850593599782998),(1095,125356540198969),(1096,3416421),(1097,3449189),(1098,3481957),(1099,2924825),(1100,13171966175999389261877),(1101,3121511),(1104,3481959),(1112,132506722082952),(1113,80273342496792),(1117,38388006967746293204910118),(1118,3481969),(1119,1008886589873487968),(1120,77078356079878331919204404),(1123,111225344864161882050240529),(1124,38387231988296573209804831),(1127,3121529),(1128,139103322128532),(1132,11437661403332273954866),(1133,3837215534296473141280),(1135,1126035161940942995),(1136,1139534411655708806),(1142,14130674390354677497892),(1149,702640711069343769),(1152,1134992872366907445),(1158,9445881510652964102334),(1162,37783433305396048984211485),(1169,77380661164097658315481140),(1182,963856087936049173),(1185,9445881516150992003248),(1186,4686036004056255135800),(1195,37783433336941040001228877),(1198,140204713058509),(1201,9335137994714264338594),(1202,711649014467035166),(1208,1148522920622260288),(1212,1135037413527888044),(1214,1044962122311065735),(1215,9076662876008936013876),(1218,96718234826097957221376017),(1220,14698127508),(1221,9335137974921981083700),(1223,114861087508177387602190381),(1225,37783101241484723672686624),(1229,1878122549037973564),(1231,9076843046387410665607),(1233,1711436585125765173),(1234,93091014604860055328292869),(1235,767611684168065468537604587526),(1236,1148557008704381135),(1238,85771907293237),(1240,16979828869),(1243,37783433354930146722947097),(1244,4686035992508094652447),(1247,8117490719426792824966),(1248,314473646274736963223181254703),(1250,16913186940),(1255,172884213855163229083058753705734876659768),(1256,1148541615004549255),(1257,70126147159865124417929269),(1259,7261734061884462672133291944763462),(1260,940931148534693672577527119917),(1261,127558852305022),(1262,1157564208629153856),(1263,139103053660256),(1265,9408924951215812640820),(1267,139102315380893),(1268,1153061709319733421),(1274,14020390255875379257397),(1285,135252682399907),(1290,9335137989766461898914),(1293,8560329705974398599375),(1294,76472749431397802812129414),(1296,468407350286786580),(1297,1157565308946088000),(1298,1144036915261579422),(1300,14765039668),(1301,3837215535396253270048),(1302,7896071240446439505981),(1303,3837215530447645442077),(1305,38387231988298772769931295),(1317,9445881521098123124919),(1323,314474553079768621790184005663),(1328,77380587593330983257620649),(1332,63140905975322333611988508737368604701),(1333,77078356093389130666623135),(1334,8322375767),(1335,9076622330418150146100),(1337,9445602257235269116061),(1341,96716463916146683877253149),(1342,846769649215381556),(1343,1720444885033271358),(1344,14093884498192558907423),(1345,1044962121035686024),(1346,15369142419),(1348,517271738188315170049328972197987919831132),(1349,14093884498192760234015),(1350,3416445),(1351,314474552489441279634735104029),(1352,14020088513049400139836),(1353,74357719601440899886145702),(1354,14093884496544566927422),(1355,1153061708313116883),(1357,113945944467105218839371798),(1358,945879886450947027661186392086),(1359,16846127252),(1360,1144037465621373086),(1361,1396149973036736534),(1362,11437274089915827871769),(1365,3383679),(1369,14093951028),(1371,13134644792563942072388),(1372,93091900048575593386844185),(1373,139104328851662),(1374,1148557007965921468),(1375,633901471333153050184327233708),(1376,519972560685190730473846523740230540312606),(1377,1153054010859307228),(1378,1148557008301686972),(1380,633902378027486230457500319903),(1381,70622499146272974635121726990330511407),(1382,96718234826099057001693229),(1383,7932847631706153353351),(1384,37781219506949420338094105),(1385,1148518522240098454),(1386,1387138925356941332),(1388,127008962699430),(1389,1017869596650553368),(1390,38385793119740276307787796),(1391,15827743316089871400992),(1392,968380035039117471),(1393,127008023134358),(1394,1720444885033402462),(1396,14765670605),(1397,1720444885033402430),(1398,1153061709319864508),(1399,76171182117838041390874820),(1400,122060220391559),(1401,38388006882151508784439321),(1403,15975452355225274540057),(1404,1035953273654026336),(1405,309521886228302928163606331430),(1406,160950341060676716899353206806),(1407,135802303709236),(1410,1153054010859290784),(1412,314473646385435442613838397520),(1413,421970740165992253640905148023242815143958),(1414,77380661380305079072579744),(1415,132506252222621),(1416,12617670708),(1417,4990044756993082439695455248072838),(1418,968383332164452484),(1419,631407152995700067127346233396),(1420,9445872513898734166068),(1422,14765711508),(1423,1148522370866495638),(1424,1107989974219931795),(1425,12214280245),(1426,139102315061396),(1427,127557107761288),(1428,105015844151461),(1429,3416373),(1430,8117513257766230212660),(1431,1108003719927292039),(1432,125908846616723),(1433,13758603411),(1434,131956697014296),(1436,1148522920622260386),(1437,14130498728525914570784),(1438,107602810147442248493858840),(1439,4543650978658395246311201061642265),(1440,3449209),(1441,63473212939603218722903377767884488735),(1442,619037123143232545578948927622),(1444,314468204448125530483500245021),(1445,3383655),(1448,1004416529646256264),(1449,140204712927420),(1451,9408979015306289889439),(1452,38388006967746293205024816),(1453,7932969247040450379935),(1454,131956496613585),(1455,72846562326919316090921136),(1456,314473646274561299195126587417),(1457,7708078258839841491549495354630173),(1458,96716463925156082155233305),(1459,9445872513900076605650),(1461,118208439959606),(1462,1085473624411127944),(1463,4686036001854748819506),(1464,3121461),(1465,4686036001856426573880),(1466,1391681012522254396),(1467,309521885453314471244691963924),(1468,14020097521897922011165),(1469,13758603412),(1470,77380144830929270763659426),(1472,93696436785893249061896230),(1473,9076622340864584368191),(1474,9408924972110761697442),(1475,314474552304843224613311152160),(1477,869298643609600052),(1479,86867928686625),(1480,33854018585804027250196524),(1481,15100780691),(1482,103366039478324),(1483,314474552489270129104798400543),(1484,16845930644),(1485,869298643609600157),(1487,1139514621251829812),(1488,38388006895683748747452445),(1489,1013430876330262687),(1490,11363464596172743024676),(1492,1139531116677685405),(1493,105565330546713),(1494,11437260579666835972134),(1495,11437553318590417379366),(1496,633901471333153050184327495884),(1497,631419243840500862888850063522),(1498,869283245211238424),(1499,8560320698225723195528),(1500,9408884439712303276198),(1502,1711437685778513980),(1503,72544109479557728331432071),(1504,8855464076159572877366),(1505,8855400994427634491478),(1507,440751388853116100960460701748),(1508,309514328670826707031288946708),(1509,633898146676441616215547707565),(1512,309521886043632802900539277344),(1513,4612154423028761206809),(1515,6752301057431852613767),(1517,999917328065093779),(1518,1148550411634614448),(1520,1711436586065436741),(1521,11806713380046446723104),(1522,103366375276596),(1524,1468287283748200454),(1526,123709487816756),(1527,633902378211998703342578843807),(1528,314474553079777631738687561757),(1529,140202430685341),(1530,97868145918004),(1532,869299192425062449),(1533,1720444882952634419),(1535,96718677764131257546375213),(1538,14093623317),(1539,1044961022799282309),(1540,1135033565236396137),(1541,62870636653085369849487502),(1542,129359674799147903906914324),(1543,76169411045731338307141684),(1544,262463237855265752723526688774),(1545,9408947493956987871391),(1547,14020088513050473963612),(1548,135254830145686),(1549,14020088513050473570349),(1550,9408663730892552978484),(1553,127558718431395),(1554,14430011540),(1555,96718677547953526690521113),(1558,9445818464106941358256),(1559,8194885799887981708993058002346016),(1560,968361341596360756),(1562,14093884496544566927454),(1563,2150128559605231334346751075393563),(1564,14130701413602044952646),(1565,1144019871287582878),(1567,103366375145524),(1568,801736402056486964),(1569,1607853794636169276),(1570,1040455223410835663),(1572,81922609283100),(1573,118210789040275),(1574,9408965501208202059959),(1575,77078097884006443927306402),(1576,887312490618208308),(1577,9408965512753745240223),(1579,14429495348),(1580,1031424931324395572),(1581,314470321470415540720478142508),(1582,14093884498192089145375),(1583,93091014604860055328366597),(1584,1148550411634614491),(1585,1085473625552068770),(1586,1148524020133584948),(1587,140752589529248),(1588,1153060607928934560),(1589,703177750965524787600768081940),(1590,9408924972108614082722),(1592,1801492083522560018),(1593,14020088513050473963580),(1594,117653516066873),(1595,486445391383396408),(1596,100616656429108),(1597,1040435979809603759),(1599,38387231988298772770119712),(1600,135802303840308),(1601,1148524020133937318),(1604,74356059200793092361044020),(1605,1080989269927731296),(1606,14093884498193834369118),(1609,7261894951168312449307894360694816),(1610,1031427681043161140),(1611,9445818464106740195504),(1612,113945944534654265380479021),(1615,1711436584253612092),(1617,981902929958592674),(1619,2576098772038406225591369034096662),(1623,11363464595622852763668),(1624,7084410015748688412725),(1625,74356059173768746019111074),(1626,13577375657532561612848),(1628,122060220457095),(1630,77379554359453235674554420),(1631,118211594346631),(1632,1085494518890414216),(1633,14020097521898996146268),(1634,10939170844),(1635,122060220211335),(1636,16980336836),(1638,1085494518889906311),(1639,14093884498192089227295),(1640,9297978754048064987190),(1643,6288180879510229744508012237086742),(1644,17114521807),(1645,138003139313814),(1646,702644564997996597),(1647,77380661380311127124476073),(1650,3837215534296405893149),(1651,14765154356),(1652,118209782268051),(1655,1080989267109158966),(1657,1139543212715417788),(1658,38388006927208945736409119),(1660,38388006927208945669283871),(1661,4686036001856560807992),(1662,3837202021298500706326),(1664,40047212550011432053880776452055957536),(1665,127008694296791),(1667,386275075026117134477728931869),(1670,9445872500154771832991),(1671,108202919607636519910367311),(1673,7748761920290362835610211705143332),(1674,9408884439714182652111),(1675,116011228913830),(1676,7932901679850289528979),(1678,11437260579666835742739),(1680,7932987261437885997188),(1681,2576175538829796663166556833333304),(1682,14093884489946423025695),(1683,139103657705574),(1685,7261909813400476285068477719035982),(1687,7896030709700805820502),(1688,131956228079773),(1689,2341885167584851268079531367558193035520387233285576736772),(1690,9298122895627641495638),(1691,1026938370368806998),(1693,11363757329598631878681),(1695,21104029996757999467943174895263260718),(1697,93694038668630720082337817),(1698,115758115495227372037423126),(1700,11363464596172743024660),(1701,108505778278839387553194006),(1702,14020097521898996146236),(1704,1711436584052031547),(1705,1711436584052023325),(1706,9408965508355497582782),(1708,1720444884831576111),(1709,19647332235249081842401300),(1712,15100780677),(1713,9445818460806594298029),(1715,126035128795207673676472356),(1719,93696436745360302324047897),(1720,13134568226422474448964),(1723,13134550210374026240036),(1724,86867257516055),(1725,1720444882952659003),(1726,130857387729111),(1727,13208337187768912502791),(1728,519972560299795235629690440237428496515116),(1729,28317776302989068642133190450579977017154502541316),(1730,96718751605150747711701024),(1733,108312969494662),(1734,96718677547955176494858271),(1735,2576128490155799620174094440783916),(1736,9371954918371362455710),(1737,15503909014),(1740,1148550411231936732),(1742,118207567093831),(1743,1720444884026376251),(1744,1135030266232430748),(1745,9298167939327006572692),(1746,4685941404820822024217),(1748,127556637491281),(1749,5152341173534926836467689682354326),(1751,981902380337037398),(1754,132504910086280),(1755,8560253110688288637014),(1756,2576138394884560044429112944885777),(1758,124826276771579287373799446),(1759,1157565304919687264),(1761,1445725307562344510),(1763,16107044951),(1764,17614319630945720700304928369056727044),(1765,15503966423),(1766,1044962121573073032),(1767,1085494518219407496),(1771,74357129229057802106028178),(1772,13758783636),(1773,633902378211985201893505482950),(1775,9076883579334148350118),(1776,1085495068646211720),(1777,9408924972108949561510),(1783,160950945671164983153298505750),(1784,107598382910851810973065293),(1785,1008926177124515936),(1788,96718677764131257143500817),(1789,1108003719927685279),(1791,1085495066833854599),(1792,127557309087877),(1793,9408965510005369061569),(1794,633902378359595187678180262094),(1797,15828247720897538654240),(1799,38387896242220013063675951),(1803,76775645059172200757969032),(1805,122060220588179),(1806,886463599641382996314285588558),(1807,1013398437381013534),(1808,7261870192367526728186649626689543),(1810,1010196854899879905402200621122),(1811,140202431144134),(1814,14020088513050138124341),(1815,111225344864159680141066285),(1816,122060220711091),(1824,80273342496855),(1825,9445872513900143747292),(1828,1711489367120257146),(1830,1148541614736023735),(1832,14429905031),(1834,855784546259615879),(1835,1153045214564942031),(1836,111225344855152483302244369),(1837,14093884491596093440062),(1838,140202162446495),(1842,135254360244374),(1843,13134590746619634556964),(1845,140204712665245),(1846,139101174472756),(1849,1153060607929049247),(1850,1153060607593316540),(1853,9445818463007429894320),(1854,15101173908),(1856,262472305979671133941301526556),(1857,14093884496544365289527),(1858,9408852910117939150934),(1859,14765670533),(1860,2576175532481275687022846613364761),(1862,9445881516150320775343),(1863,113945944521174806136946767),(1864,129757943210148),(1865,4685909879623765975069),(1866,14765236357),(1867,13208620915095327490118),(1871,508966138299310136),(1872,1013431976714281105),(1873,1148557009039925468),(1874,140204713017569),(1876,1108018014988288207),(1877,1148545463832297679),(1878,34894767858756870265132534910787480476180216758316),(1880,1071984270166999255),(1881,4686035998006323879967),(1885,1108003719927685270),(1886,14020097521897586565149),(1887,15369650324),(1888,262472305979671133940831764508),(1889,1108005919286091926),(1890,70126220901793329763860616),(1891,27918139448),(1898,14094540948),(1899,14020088505352482988085),(1900,131951932645510),(1901,25994783133581884581265412),(1902,14093884498192558989367),(1904,1108007568553951367),(1905,11437553313092724842521),(1906,1080994217999245484),(1907,999917328669073543),(1908,14094147717),(1909,96717644530285399425548319),(1910,1144046262788145329),(1912,4612154423028761206804),(1915,93089686439286748240650260),(1916,16980304077),(1919,14698111124),(1920,1040435979809603750),(1921,8818588628804915822788),(1924,74356059173766546995822742),(1926,886453928013460644046087569414),(1927,1085495067438268552),(1928,119860593524760),(1933,15101214925),(1934,15235555533),(1935,126035128795205474451865645),(1936,13134550211474074664996),(1938,500914421643819640010504582637496452988972),(1939,14093884498193834369086),(1943,1071983720276615337),(1944,12214345785),(1945,623994323909329235075456016580),(1946,37782769078492557694197789),(1948,963857191810539654),(1949,314474552304843223513530892319),(1950,860288145685758111),(1951,15369691284),(1954,314474553079768622890031177759),(1956,886453928013460645695355011078),(1960,981897982155915292),(1961,9445818464106471358633),(1962,11806488200064943972400),(1968,93091014645394101443641389),(1971,869299743725289634),(1975,131406069620886),(1979,855784545857036423),(1980,1472735356159115308),(1981,121509860581509),(1983,14093884496544566591535),(1987,945882908765622169971827605551),(1988,111225861386506744799698991),(1991,1130507972356915350),(1992,119688342092259209330933804),(1993,628947897750361596845895303334),(1995,4888635188480499354405059534512278),(1997,96718677547956825762471984),(1999,12885614656),(2001,945897415875457571913424764975),(2002,1720444884026376243),(2003,77078356138428975969476770),(2005,1044962120431878255),(2008,881445952805698035489740070933),(2009,8523220018653901873302),(2010,9445818463007429730480),(2014,115457101755155197461012511),(2019,9445881522749001294014),(2021,1080995317645164711),(2022,132506654990502),(2024,1153060607593504956),(2025,62870636653088118829883534),(2026,77078356138431724748464290),(2027,1153054011261837488),(2028,4686036005155766779960),(2029,269902968640626434001976442908),(2030,1071984270166843558),(2031,1711489362825150524),(2033,1153060608063275196),(2034,1387141674270367764),(2035,9445872513898667016349),(2036,2150170653798176453410861072367660),(2037,1008926177124458592),(2039,314465182133594509959883964448),(2040,8264843959344669401113),(2041,1139540462795194525),(2047,139101174259764),(2049,85768417058849),(2050,124807321936022),(2051,93090719456954875036049437),(2054,126459138875416),(2058,76775645023141754001875113),(2059,77682819088773634267422908),(2062,16979828883),(2063,9408979015305954599074),(2064,1085491219013312672),(2066,1044961022799741061),(2068,135252212474006),(2070,15504023716),(2071,67405252188283597323616392),(2076,125909249368228),(2078,131956831232024),(2081,1720444884026351671),(2082,93696436884977388666396697),(2083,13208337187766362595375),(2084,127557309071495),(2086,124829818695060227310936086),(2094,13208765033582005379170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719865 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c30c865d1251 0x5541a5423b83b6 0x8ec7168bd111d2 0xdac16c82ed1dee) (w 0x102c30c900682ab 0x2a341fa8e2d177a 0x1dfc47b88ef1072 0x2e443fe84c3115e)) (q (w 0x24c43a2892d02aa 0x55620e836b1256 0x167c2f6818f124d 0x23740c88aab0efe) (w 0x1d1411d8e2d17a2 0x17c42bd418f86d6 0x23bc41c8d6707ea 0x130c43c877f11ee))) (q (q (w 0x2e443fe847708f2 0x554488818f05da 0x24ac4988745125a 0x55620e80af06d6) (w 0x7544498f2f1679 0xfcc4ec825b11c6 0x12842618e80848b 0x359c3bf8e2d193e)) (q (w 0x20c44198aab151a 0x16342948429048a 0x1d1449689211222 0x91649386b106d6) (w 0x15c42bc87e90efd 0x65c4188f3b1556 0x96e1b5874508ba 0xbf438c80d90489)))) (q (q (q (w 0x96c488818f05ee 0x94c79e89131d66 0x24b448b80af02aa 0x10741b5892b00c2) (w 0x1dd449881b303da 0xe8c4908041123e 0xd340b940af842a 0xa6c78883e90ac6)) (q (w 0x224298870b09a6 0x30ec47c839d0a06 0x64448f8177033e 0x244c27e822a8113) (w 0x249c06c89110112 0x15ac2f882fd200e 0xa840c886830476 0xfcc1fa8e2d177a))) (q (q (w 0x23dc4778839151a 0xdac20e80af0efa 0x24ac0d9865103da 0x1d6c1d18931042a) (w 0x1dd4020891f00c2 0x405448c40898e8a 0x249a057cb35207a 0x20545f687dd0ae6)) (q (w 0x1a1466189111052 0x2ffc492892914d2 0x20e4546808501a2 0x235c466841f1256) (w 0x1d0426186b30d76 0x1b8c0578cfb1fb2 0x24b449087750112 0x10448f80610746))))) (q (q (q (q (w 0x3c41c08c3e8113 0x21e42bd40af922e 0x1d1c24d80d18ffa 0x38b476b8829054a) (w 0x233441c8a8d1f36 0x28ac5c7874111ae 0x24b4057836b0996 0x245c59c825307c6)) (q (w 0x1a1479a89110dc6 0x24d41f289131252 0x10448f80610112 0x30143b141558746) (w 0x7540f4903882e7 0x24d459c81550c22 0xb4a0aac9170112 0x151c0f489270b1a))) (q (q (w 0xe8c22e891103aa 0xf9448989171672 0x235c41c8089126a 0x10448f80610e82) (w 0xe4c1df86e8831f 0x63c0ea8c9518b2 0x245c04489351672 0x1d1c760418f8082)) (q (w 0x2bc7168ed70a8e 0x2adc2208f351222 0x24840c789290d0a 0x244c1f183a3125a) (w 0x2244044893507ca 0x232c5a588cd151a 0x1840aa892b0e82 0x3420c7c041123e)))) (q (q (q (w 0xa943a3849b171e 0x3e6c7168ed71456 0x20e449680af06d6 0x1a14414815311ae) (w 0x1d044668a8d1252 0x24a455b891f00c2 0x1843a088cd1122 0x3c41c0830a815f)) (q (w 0x762068c91703e6 0x28ac5c789270b1a 0xe8c05780d106d6 0x2ce412983e307ca) (w 0x24ac48b8089126a 0x10448f806102aa 0x2442057c18f124a 0xe8c05780d19e6a))) (q (q (w 0x244c020891f00c2 0x2be044893507ca 0x40f448c81e92059 0x2ce437180af166a) (w 0x2be48b8089126a 0x113c49385471249 0x8441c68de317ba 0xf7404c89171232)) (q (w 0x2bc4988089126a 0x17242b58a888133 0x154052829d161a 0x1e640438c0b017a) (w 0xa8449388f90a06 0xfcc0c88b8f033e 0x2a3446b88391456 0x3cd44888741119a)))))) (q (q (q (q (q (w 0x245c62040559226 0xdac171891107c6 0x1841d18f3500aa 0xf8c39c8041123e) (w 0xf9448989171672 0x2bc4988089126a 0x8440ea40558132 0x286c36c8eb08113)) (q (w 0x2962a785b88133 0xcd416b80df1ded 0x390c0e98a60817b 0x75c01989ea82ab) (w 0x6ce79781d4831f 0x36620e9cd450efd 0x7662c5895d1d0a 0x5b41c68f610705))) (q (q (w 0x13c35882851ea6 0x2cac6bd8bfb0f02 0x19544dd8aab1b7a 0x163c7f788311066) (w 0x264451d835b07ea 0x28041d78c750f3e 0x349a027ca37031e 0x10a46d78c771d52)) (q (w 0x39d4341871f0ea2 0x13c6798fe30ede 0x1a7456181910b3e 0x1e7c2c58a37160a) (w 0x290c0c78a0118ea 0x752027c9eb03b2 0x1e7c2c5804f02aa 0x5560bf81d4809f)))) (q (q (q (w 0x7520bfc66503a9 0x7ac0ea41d98cde 0x7ae084846c83d3 0x7520f6c23903a9) (w 0x20d408241f383ca 0x84610981d4820b 0x1052109c72f0609 0xb941ac42158f42)) (q (w 0x2a84282846c8457 0x8bc0ea42398a6e 0x83610681d4845f 0xc1211dc8911e41) (w 0x32240ea42458e56 0xa2e2d48a8e84b7 0x352214dc5b10b75 0x5ce5958a8d02e6))) (q (q (w 0xa761ba85770ec9 0x293a11ac23503a9 0x72169c0d91de2 0x752176c5950b06) (w 0x764238434b96da 0x34543938e02869b 0x12a46f983838baa 0x31b466f837d0cca)) (q (w 0x1b143cd80d5132a 0x2c721bec58103aa 0x36406f89490b0e 0xd0c6cf438d924e) (w 0x175c2e88df28687 0x3be450e8ca2873b 0x2e421dfc4510a22 0x2fec74183c98986))))) (q (q (q (q (w 0x9047bf43dd8e2e 0x99e24b82668483 0x282c19082090701 0x31e40ea438185c6) (w 0x45408d88b307d3 0xfce39c83e5064e 0xe4c04383b702a1 0x33411541518486)) (q (w 0x29f412282511166 0xc9c1c0820902a2 0x1ce40768b170982 0x7945eb40ed9222) (w 0x1b41908b39057e 0x23e40ea80ed041e 0xfcc4898197033e 0x245c39c819105c6))) (q (q (w 0x24dc1f2832680db 0x1b40d3819d0e72 0x7c4073896481db 0xc9460e8b17041e) (w 0x7541938ad32052 0x67439c82e301da 0x7945f240e780da 0x282c1908209027a)) (q (w 0xf9439c82e30702 0x82426040ed83aa 0xb8c0ea80f11882 0x1b40ce80ed12b2) (w 0x4541f4802281db 0x39c07689370236 0x1b6036819d034e 0x39e0d381971225)))) (q (q (q (w 0x39e07388651221 0x2e3c4b4819d124d 0x6ac0d1893681db 0x400c7f88926827b) (w 0x68e30781d482a3 0x1b40428bed1249 0x6740bb80ed07da 0x68e17181a28357)) (q (w 0x244c5f6854912cd 0x46c72a41ab8356 0x149c18d83e11b16 0x3c46628c410b46) (w 0x1c8c0a982e30b1a 0x216042892483cb 0x7520f2c1e50355 0x310418283e10702))) (q (q (w 0x54c17180f1198a 0x242a0d5c1e50356 0x249a0f2c8f9035e 0x31020d6c1ad0362) (w 0x1cfc08f9029052a 0x6c60d580ed05c6 0xfb404281af0409 0x6ae03681ab0362)) (q (w 0x2f920d7c20f03a9 0x3d4404580b91652 0x640a7818d0b96 0xf6c00d8f3d0236) (w 0x98c7e9408b812a 0x23c02c83251902 0x44171808b0902 0x25400d8f3d0236))))))) (q (q (q (q (q (q (w 0x99413880b88023 0x23ec04a84ff0022 0x3cf40a88191034e 0x460d580e70036) (w 0xfb400888750109 0x6ac073815100da 0x1667bb81d48023 0x460d580e70022)) (q (w 0x22e08a8c790045 0x2bfc0118143073d 0x1c8c6248c7917ea 0x754171808b064e) (w 0x4407383ed0eb6 0x251a011c1ab034e 0x47c193408b807a 0x8c4a9808b0e7e))) (q (q (w 0x8e0d381ab01ce 0x303a047c1f317c9 0x8c43a808b1892 0x39c1f682e3034e) (w 0x4600881ab02a2 0x154499842f1231 0x21439f811f064e 0x39c03683ed0022)) (q (w 0x2f8463b40118356 0xefc29d40238d1e 0x114528406d8a22 0x3f4205cc54b010b) (w 0x27aa0a1c5df1b22 0x175405a414f807a 0x8cc0ea418d8b9e 0x6c627e8b5c8357)))) (q (q (q (w 0x3b9a0f8c5c51d09 0x47c697420f8bae 0x8ce2e3839c8457 0x258a0d6c1ad03c9) (w 0x194c22041e58c0a 0x91633c89f48487 0x262a077c0ef0875 0xcbc64c42639ffe)) (q (w 0x9c61718cb284cb 0x2fba14ad0291e11 0xce477b42bf8e6e 0x1f639c807c8637) (w 0x322193c6bf1381 0x10643fc40c98196 0xe060a98d068197 0x2eda1c9c5131439))) (q (q (w 0x65c5a443098612 0x9fe13f82ee873b 0x329a13ac36b04e9 0x1d147c342ef8666) (w 0xcae195838e873f 0x31a1c7c79309bd 0xcdc0b740c78ed2 0xede2898b4482df)) (q (w 0x9ba1edc6531a55 0xaf40ea426f866e 0xb0616081d4857b 0x7520f3c1e703a9) (w 0xb2c0ea42c98592 0xf8633081d48597 0x7521f2c66d03a9 0xb340ea43e98cce))))) (q (q (q (q (w 0x88e11181d4859b 0x75215bc2b703a9 0x1dc0ea422d845a 0x1c603881d480ef) (w 0x752104c20903a9 0x7bc0ea420b8416 0x1d603a81d483df 0x752118c23103a9)) (q (w 0x8e42ee41d5846e 0x8e63398eac846f 0x192a1f9c2cb03a9 0x15543be43fd8112) (w 0x102e5558b4b0d7e 0x19121fec73d07f9 0x156c36289db0846 0x3e220ac87f084e))) (q (q (w 0xc7a07cc8b3008a 0x10661e884178112 0x103420ec2091735 0x47c1e88b6b063e) (w 0x5fc20a43d1861a 0x390444544158ab6 0x18ac10f441f81f2 0x105639a84148843)) (q (w 0xf721bfcd5906fd 0xc4c18b82dd050a 0xf7620a887e862f 0xebc741862d062d) (w 0x5fc0d543178e8a 0x290220ac2cd0112 0x33a407c44238a92 0x79c7b34037806e)))) (q (q (q (w 0x3f9a07cc2351e02 0xf521c8c7510722 0xadc12844278d7a 0x13742d3442f8582) (w 0x10f60448c828877 0x409425290490849 0x10e4290872d0a2a 0x10962c486511846)) (q (w 0x8c221cc03d1265 0x3a420f444183de 0x15f42c48f10888b 0xf0425f880888af) (w 0x1acc17f8c8d044e 0x232c55588cd151a 0x14f222ec7450e82 0x3dc2cf871320ba))) (q (q (w 0xf0455184070efa 0x2aac5a588d71042 0x11de35987411196 0x11fe0d78121063d) (w 0x2472244c3671599 0x1cfc29f40338066 0x11dc61a89ed0b3e 0x14446c98a470cae)) (q (w 0x167c39f806c8917 0x195c23b8c3513da 0x125e03986e308b2 0x1484292880d13bd) (w 0x27b4221863b094b 0x372c2cf877f0782 0x122c24b8a47089e 0x1cc37184590a22)))))) (q (q (q (q (q (w 0x20fc0fd8948892f 0x29143a0868510ce 0x1ac431d8d7d1916 0x167c5408ae513da) (w 0x292450b86e31b96 0x291c32b845c83f7 0x122c24b8a4f03f6 0x7ee2c08a170a56)) (q (w 0x13244cf8e01083d 0x35f432f86110db2 0x3802245c44f0e76 0x48424bc41f03b2) (w 0x2a0452741219896 0x167c06f8949203a 0x14640cd853b0266 0x1c403b81231216))) (q (q (w 0x23dc0ec847300ce 0x3b8c40f88210fb2 0x3dc493833b12d2 0x47424b44a993da) (w 0x125e09084a9022e 0x144465f84450a51 0x36c16d82fa888b 0x8bc1088a468953)) (q (w 0x1a0c3558c7704d2 0xaec3d5842900e2 0x293c2cc8ef90a42 0xfb41b4836b1292) (w 0x152451a85110676 0x152c526835b0c2a 0x25a4119853c84d3 0x20845858ee301ee)))) (q (q (q (w 0x16444f6874111ae 0x166473582bb14a2 0x280c524833b02a6 0x152451a8a4f1df2) (w 0x8cc4b444ad8a96 0x294429e8ee3095f 0x2c7455e8e8719ba 0xf6a260cef90a22)) (q (w 0x372c52382871ef2 0x294477189690466 0x13044ef84b519b2 0x234c4108b4b1556) (w 0xcec3a088d71196 0x152451a8ef91492 0x10d425242878a96 0x32fc625806d083e))) (q (q (w 0xd8414389ed0e7e 0x265452784ad1292 0x7742a48a350a22 0x18546458a4d06b6) (w 0x152c0ed82691406 0xa1e2888ee884d3 0x2aac42e81fb095d 0x1d0435988cb148e)) (q (w 0x336452887451a46 0x14445248a1708fa 0x178410882ba83f7 0x1ac43598a4707d2) (w 0x1a145248a171a46 0x9a252c6e31a62 0x1ee40998ab7107a 0xfa4153819b148e))))) (q (q (q (q (w 0x224445e86f31216 0x234c26d84f90fb6 0x11b459388d7119a 0x15c3a0837306c6) (w 0x25a406c89bf1442 0x12442168b7b13da 0x2d407b863b0bb2 0x1cdc7138e650a76)) (q (w 0x7ec69884a514a2 0x144452489950d0a 0x152451a82870dc6 0x291a0cdc33b0a96) (w 0x122c4f6896908ee 0x33642c8820f14a2 0x15940808d31083e 0xa1c371819b148a))) (q (q (w 0xcec2a58549146a 0x291c21980808203 0x40432886571916 0x4063ad854b0dc6) (w 0x22fc2ac80c50a51 0x13bc03880751be6 0x66e235847109ee 0x33640fdce271be5)) (q (w 0x25a4579828794a2 0x10b4690823313da 0x113c2cf819b086a 0x194457c8d9310ba) (w 0x152451a8511132a 0xa1a153c54b00b6 0x8cc4f6896919ea 0x265421a842d1a42)))) (q (q (q (w 0x21742cf844f1b26 0x2174227819b0a22 0xa1e28886631b26 0x156429480350699) (w 0x129603a81ea869b 0x14944f682d31291 0xd3429d873f1dd2 0x144462b84a51992)) (q (w 0xb4e2a58549146a 0x31420f81d900c5 0x28d4288853d0a4a 0x11aa031c54b0a92) (w 0x15646f984a703b2 0xd3651a85110a42 0x1482209c3d30825 0x152c2a48a350a22))) (q (q (w 0x53619d814c894b 0x12b662b855d117d 0x15ac25682a70299 0x14444f68cbf094a) (w 0x12be2a4854b146a 0x184c17585611945 0x110c29f88bf1cca 0x265421a842d1a42)) (q (w 0x13062888cbf0e7e 0x328c6f984ef08d5 0x13264ca8ef91992 0x130426484af149d) (w 0x28d40ec805b13da 0x2f4a257c54b0a92 0x114422784ad15f2 0x13362a58549146a)))))))) (q (q (q (q (q (q (q (w 0x37c1ba82a71441 0x13342388071095a 0x16c2a48a35095e 0x360a266c54b03b2) (w 0x292450b81850772 0x34742868d8e830b 0x3b8c0118427030a 0x1d14707826510aa)) (q (w 0x152c5248a170a92 0x388405081df151a 0x208416b88cb1696 0x224446b87c70c1a) (w 0x28619a8741119a 0x29320c2cf7b1d29 0x389c0808df31b6a 0x265445f8b1500e2))) (q (q (w 0x152451a8cd9030a 0x26246f941df8a96 0x77a213c0f116f6 0x28d466c84271666) (w 0x161435441df8a92 0x134666c81851c4e 0x37cc0ef8ef9149d 0x152451a8cd909a2)) (q (w 0x3520efc927132a 0x28aa26ec7050dfa 0xeb46ad44df875a 0x13b606c8f3e89cf) (w 0x328c6f985d50a79 0x11c2279c801132a 0x133c4ef450380e2 0x293c5018a23157a)))) (q (q (q (w 0x14441ad837506d2 0x65c61b8160899f 0x114c10885e0832f 0x36430d88cc8a0b) (w 0x142e1978a210e82 0xf8430881ef180d 0x143466e8ae28a1b 0x195c6458a471e7e)) (q (w 0x3b12289c6e30a22 0x3b6a28bc3e9089e 0x190432186b50096 0x18ec0ff8133004a) (w 0xb6c58f8c8301ee 0x2d2c17c82d50e32 0x235c46587db0f8e 0x64c28b8a470e82))) (q (q (w 0x27b472e83d312d2 0x133c19d85131442 0x25244ca8a1701be 0x12e371852b124e) (w 0x10b429082b108d9 0x14447138df31df2 0x184c28d419399b2 0x277c1738da3089e)) (q (w 0x2cb458a887b02f6 0x2654559819308a2 0x64e66c85110e6e 0x12e0c9804b1405) (w 0xe8c1ec8ad112d1 0x292c3c58a4f13da 0x173c3aa84510726 0x7644588df31c4e))))) (q (q (q (q (w 0x64c0258a4d1b7e 0x1cdc4938949132a 0x13ca025ccd91406 0x4cc07b84a50962) (w 0x1ac41ea88a50fb6 0x117c23187110e1e 0x242c0d28067087e 0x16c52281d900ee)) (q (w 0xcec0ef894901be 0x3fac0cd4393924e 0x1cdc7138e650a76 0x66e0ec8cd90a22) (w 0x66c22f83930959 0xb2c02d8a4715f2 0x1c45268dbf06fa 0x10b422f81fa8337))) (q (q (w 0x18ec59041fb99b2 0x144c51089ed07a6 0x7ec25680df099e 0x1c420f819b0dc6) (w 0x77c4a4804b00ea 0x12e5018737124e 0x66e22880571cc9 0x77c15385131499)) (q (w 0x1304266437d924e 0x249c0ef894900b6 0x1a1413a8ec68727 0x15ac0a643d9866e) (w 0x29341ec8a450aca 0xdf451089ed0726 0x12c1b4892701be 0x2c72025c1df1292)))) (q (q (q (w 0x3be44ef84f30862 0x14440ef804b149e 0x7ec256404b99b2 0x77c025819300e2) (w 0x64e01a8cdc8097 0x12e493804b0409 0x3c9c7d183bb00a5 0x22e4477863f0c82)) (q (w 0x77e3a286b3113a 0x147c037820f038d 0x1c7c57f8b1905da 0x39b4588841f072e) (w 0x13bc04b41fb98ae 0x50c0e383eb090e 0x7ec036819b165e 0x3be4588840f083e))) (q (q (w 0xe5c736821504c6 0x315c288804b132a 0x7ee67a8968812f 0x29447708b2f0b3e) (w 0xd4c39942638096 0x339c1738b110a36 0x14440258263117e 0xc1a131ca4f18ae)) (q (w 0x12b4075842906ba 0xc12176cc57117e 0x1c421a9c5231c92 0x119c0f6435d83b2) (w 0x15ac290835d08ca 0x25143b18c630d06 0x1d141ad837b0602 0xc063a088cd151a)))))) (q (q (q (q (q (w 0x14846d0834d00c5 0x76c790842900c7 0xd4c07883011902 0x98c39282ed08a2) (w 0x1d044668891151a 0x265404b8a4f0e8a 0x315c288804b14a2 0x2be43098549146a)) (q (w 0x244f683350c72 0xc06526805b148a 0x28d462b851100c5 0x8cc0fd40638a92) (w 0x32e411741fb8b3e 0xc0c20481fb198e 0x10a42168f2103b6 0xd4c22880f100c6))) (q (q (w 0x1c944488a8d05da 0x293c13188cd0e8a 0x294418089dd0e82 0x152451a85110096) (w 0xcd431c8af90c26 0x2914501800913da 0x22fa031ca4d00b6 0x98e578853d022e)) (q (w 0x20845558fa51a85 0x1d041e088d71196 0x3bfc7f542ed866a 0x112443d82e71a32) (w 0x2bc413188bf095a 0x293a180cc57132a 0x167c1198ef908c2 0xcd417689690602)))) (q (q (q (w 0x29443598549146a 0x12b21a6c6570096 0x32fc082835d8982 0x18c371834d13da) (w 0x152451a851118ae 0x18ea031ca03132a 0x8da004c0090dc6 0xb1402b8d910506)) (q (w 0x144402584ad0a42 0x4166e5844f1b26 0x232c4108aab1539 0x322c4b4874111ae) (w 0x41421684330466 0x3dc0258a510dc6 0x4166e5859f1b26 0x41452689dd012d))) (q (q (w 0x364c00489ed066a 0x152451a8a0318ae 0x2c4a04bc063148e 0xd4c6f9807101d6) (w 0x7fc16a8ddf03aa 0x2a3416587b11a86 0x2a0447b88ef1042 0xf0404b8a4f0e8a)) (q (w 0x12c528823312d2 0x167c22785110e76 0x41452686631b96 0x364c00489ed066a) (w 0x152451a8a0318ae 0x12b204bc063148e 0x25c240842d0d3e 0xcd40828a4d0cc6))))) (q (q (q (q (w 0x364c227800913da 0x291c2a48a3518ae 0x2c72004ca0300c6 0x293c4ee839119ba) (w 0x208447b877f0e8a 0x27b424183c11dc6 0x372c2cf8d931406 0xa9c143406392d2)) (q (w 0x3644031803b149e 0x13dc27782331be6 0x113c6e5873b092e 0xcec0258a511b26) (w 0x18e0048a030dc6 0x25e0c284af1291 0x167c4b48b4315c9 0x22fc08c8e1b1d86))) (q (q (w 0x285c243854d012e 0x144465f873f061a 0x232c555860d0966 0x1d044668a8d0046) (w 0x1d14523833b15f2 0x12c528805b148a 0x13bc0908eba8047 0x1cfc4ca8df31946)) (q (w 0x10fc74b8b5a8243 0x386c62582eb1542 0x48423e8097117e 0x1d044658b4b0046) (w 0xc3465f803b149e 0x2be419d804b0a22 0x2914523860d0dc6 0x10fc050409780b6)))) (q (q (q (w 0x10b427b8a4f08d6 0x29440ec8a451df2 0x25a2141c05b0096 0x1d0413188d715ee) (w 0xcec0258a5103f6 0x35c444b813285ab 0x1a0c06f81a501ee 0x1c3c38889491ede)) (q (w 0xb5452789dd203a 0x1c403b88bf1216 0x11cc700842900ce 0x37cc65184ef08d6) (w 0x76419d8a45132a 0x25c4f682830596 0x18c523805b15f2 0x35c2033c0091406))) (q (q (w 0x1dbc341835b1132 0x277c3a884290ed6 0x69624389dd1992 0x10fc16a843505a5) (w 0x19c0d28a4f0142 0x2be404b89ed0506 0x16c5228063148e 0x24501804b14a2)) (q (w 0x34ec4a440638a22 0x25a446b813b0f8e 0x195c22e874103f6 0x293419d852b142e) (w 0x167c1198b3e80cf 0x19e0338a471b96 0x291464586850741 0x464080848b1292))))))) (q (q (q (q (q (q (w 0x12c5288d93089e 0x3b0a04bc33b149a 0x195c22e8969023e 0x27b439f8097148e) (w 0x12c5288a1700ce 0xcec2408a4d0a56 0x9a411983be80cf 0x1f1c77182fb12d2)) (q (w 0x235c16b8a211042 0x322c260874113da 0xe346648433148a 0x265419d8067149e) (w 0x1204243804b14a2 0x25e031800900cf 0x28608084491a61 0x2844a485130299))) (q (q (w 0x291a050ca4d0ad6 0x25243598101089e 0x322c34283a11a46 0xcec0508565148a) (w 0x12c5288a49142e 0x1d423640a1949a 0x2a744f684c10c76 0x235c46588211556)) (q (w 0x294419d8c8b0e82 0x11b2080c0f70096 0x3cfc21985990326 0x167c26381010aca) (w 0x37ec75d853b12d2 0xf9452241018a22 0x288417d847104d2 0x252461280df006a)))) (q (q (q (w 0x98c3e3813b086a 0x1d044b488d70466 0x27b432b82d708ee 0x40439d873f148e) (w 0x3be46f98ca30676 0x293404b80a1149e 0x12c528899500c6 0x3e2004c2050012)) (q (w 0xa640fe825105d2 0x2240ea8235057a 0x24493403587d2 0x37cc6518f0e8013) (w 0x36740984063932a 0xc5a04bcaab1cb6 0x232c4108a8d1556 0x9b207cc8d7119a))) (q (q (w 0x18c21485830ea2 0x28ac1ad81d90992 0x293402d8a4515f2 0x294419e83af069a) (w 0x3be400481510096 0x18e44938549146a 0x32fc0bd835c829b 0x405c0a141938a22)) (q (w 0x18c27785830ea2 0xbbc3318dcf06b6 0x8cc07b8a4d12d2 0x21746c981050b3e) (w 0x294477c814d148e 0x27b4288833d0096 0x249c2a48a350326 0x107a0a1c00902a2))))) (q (q (q (q (w 0x15946738af90a0a 0x28ac358856b0ca2 0x1d141b78b61170e 0x25240a88143149e) (w 0x27b41d78c57067a 0x249c2a48a350326 0x50e004804b14a2 0x4142638dcf1499)) (q (w 0x1444004833d10ba 0x152451a819313da 0x4164938143084e 0xd3452681d900c5) (w 0x26245bd8105148e 0x64c4f6814301e2 0x18e4938549146a 0x26c4651823304c5))) (q (q (w 0x1fd45278ba91df2 0x265409680ed02a2 0x18c004804b14a2 0x159457c4105924e) (w 0x252446585990e82 0x3dc3bb832b102e 0x26546e583bf0a7a 0x12c52883af066e)) (q (w 0x41449380630012 0x1ac42828af88287 0x1e042b288bf0ca2 0x40742cc89b10e82) (w 0x20844a488cb11ee 0x3fc552832b1b7a 0x50c2cf823312d2 0x29441d783371df2)))) (q (q (q (w 0x249c03180090096 0xa9c5154143820a 0x50c52780a106d6 0x12c52883af020a) (w 0x249c0048063066e 0x7644588120820b 0x28415382870046 0x2403183370a22)) (q (w 0x293c08289ed124e 0x4842608cc88047 0x27b42888ef900b6 0x2d4429d4121820a) (w 0x53659d877c8287 0x3be465181011be5 0x2654011812100ce 0x27b439f8063124e))) (q (q (w 0x8e4938205020a 0x277a031c03906a1 0x28cc5278c8b018e 0x26544b480ed170e) (w 0x12c52883af0666 0x19e1ad856b0012 0x314403382330601 0x119c2168ce701d6)) (q (w 0x5ec25688bf08d2 0x37ba033c02318ae 0xb5c1d783410256 0x252480e8a4e818f) (w 0x6b4063836b06d2 0x8c01c88bf00ee 0x24199804b14a2 0x252201cc067124e)))))) (q (q (q (q (q (w 0xdac1b48a4f13ce 0x1dc0d641018012 0x19c01c8101018e 0xccc2888023124e) (w 0xe6004804b14a2 0x293c31d8ebb1575 0x16c2b280a100c6 0x64c39f85110046)) (q (w 0xe8c1914063924e 0xbac6c98af91456 0x1dc45f81ad0232 0x18c260810100ea) (w 0x27b439f81930672 0x144401180090072 0x1604004c02300e2 0x7b411082348047))) (q (q (w 0x18e16081ec8073 0xbe018802f15a9 0x892026c3630099 0x3fa2033c08907c2) (w 0x1df41ea8ae50aaa 0x2863a2860d18b6 0x40634881dd0c3d 0x4161b986911886)) (q (w 0x2be432b805b1499 0x1d423a4121948e 0xf4c23f412b83b2 0x7640d783f28327) (w 0x16c60441a580e2 0x7ee0ec8fb4835b 0x2d20e1c1c31245 0x3762102c90d04ee)))) (q (q (q (w 0x314c6268125135a 0xae418f872b05d6 0x1cd422c8089087a 0x107a092c3d3040a) (w 0x5e00b8021003a 0x7627d86a10e19 0x8617580f51bb1 0x81635685cb002d)) (q (w 0x181c301857d0361 0x17242df80168443 0x178a119cc670442 0xb445d8820509a6) (w 0xc1a131d0210c0e 0xcec030426983d2 0x23e1ca808e84db 0x24ca13bc33d00c1))) (q (q (w 0x1d7479240338066 0xf1a141c56d0ae6 0xa1e02682f9208e 0x8ba031c1f300c5) (w 0x6f2148c31d0522 0x10740ea41bd8592 0xb261648077037a 0x5c28085d3038d)) (q (w 0x2afc616870f192e 0x2e2c1eb86cd1d1a 0x39b43cd894313c6 0x28fa168c3870712) (w 0x45419442d39a6e 0x3f541c78aec822b 0xb5636287350f26 0x1f40f882c10039))))) (q (q (q (q (w 0x22432387270f0e 0x1e640bf86c50e6a 0x1cbc0ba8bb2803b 0x22421e864d1a2e) (w 0x5a03ec79707a6 0x1b143cd80d50706 0x1c403a83dc81ab 0xc0639a8dda82eb)) (q (w 0x1b140bf8c2d01a9 0x2f2a06ac2cb0f36 0x304c5648301085e 0x5fc36287350b9a) (w 0x181a18bc79918c2 0x60c63481b103e2 0xd8c6a8431d8f2a 0x3be40c6806c8657))) (q (q (w 0x11b2036c4590e6e 0xac458a855b00e2 0x315c290855d1a62 0x2d421684590a22) (w 0xd362c18016831b 0x1cdc4ae86cb10a6 0xd4e1c0894886a3 0x7c00a801b083d)) (q (w 0x3f940268282802b 0x234c45e88d70f8e 0xa641e686dc8037 0x27b200fc015057a) (w 0x2ccc05a42838a96 0x5466c84d10246 0x24442bb87d2816b 0x184c03d41239256)))) (q (q (q (w 0x6340bd8b150eaa 0x266c743407b98ae 0x35543a08743119a 0x1444499805506d6) (w 0xdac0b988cc831b 0x247448f87430e82 0x3814591903d1266 0x336428887370f5a)) (q (w 0x114004854b00da 0x14fc09d80b482e7 0x2d628887371dc2 0x248449981231239) (w 0x1b40b9802d016a 0x2d602280090a96 0x38140a480d91731 0x7b2091c7ad04da))) (q (q (w 0x5ce03a83e503de 0x74435881ff0f65 0xa7446e8b4b07aa 0x7c0b989290d0a) (w 0x24441ba85770246 0x24ac0c28435015e 0x18ec81e89311266 0x14ec21f853f016a)) (q (w 0x1b466c87370a22 0x1ec02280090a96 0x14ec0228cd900da 0x5428887371dc2) (w 0x262a58008803f 0x328a00fcdcb003d 0x6142688b151666 0x3392036c01519b2))))))))) (q (q (q (q (q (q (q (q (w 0x283c4ba89531202 0x4f426f407b93f2 0x24fc49b833906d6 0x33944b640b59282) (w 0x2d2c3b189d713e2 0x233446583a3151a 0xce409e87411456 0x1f52091c57706ea)) (q (w 0x20845468f1f1aa6 0x38c06e88d7119a 0xb5c1978a210e82 0x48c4f28a09140e) (w 0x34c05a83750aee 0x280c1a98968816b 0x1ee03d80b513da 0xafc1ef86f90f21))) (q (q (w 0xe408481e70eaa 0x2c5421a807508ea 0x10fc036807b022e 0x3064770853b01ee) (w 0xd44288873703b2 0x247201cc015003e 0x2c8c67e807b8506 0x328c3aa878b0746)) (q (w 0x30646b1853b01ee 0xb2c3cd8c4f03b2 0x7c28887370072 0x59a01ccdcb002a) (w 0x146c6d140b58206 0x21ec0368b2d05ce 0x3b8429d8613162a 0x144439b805b18ae)))) (q (q (q (w 0xe408bc01506a2 0x403201ccdcb003e 0xd440d6805b054e 0x45c00a8039003e) (w 0x152c8064039803e 0x45e090801f00b6 0x293a01ccdcb0071 0x1be43c541218a3a)) (q (w 0xce42a58055031a 0x1cdc770841f06a2 0x48e00a8e1b0a22 0x247a0c6c79b0825) (w 0x12c09181ad8a96 0x71c3aa8121031a 0x11d4280810909ba 0x107c036843500ea))) (q (q (w 0x3974770853b1c36 0xd44288873703b2 0x45c00a8039003e 0x21ec2a241099b96) (w 0x45e00a851112fe 0x46420f80f304d1 0x1a9c17181a3022e 0x7c39b80390212)) (q (w 0x2200fc045002a 0x182004c01f0b8a 0x2c8420f40399756 0x3b6429440618c76) (w 0x3be449941099a62 0x173c090c017022f 0x2472091c01f0baa 0xdac06c81a39442))))) (q (q (q (q (w 0x247c5bd89bf197e 0x173c00b85110b2e 0x79e00a801f0baa 0x22143e2843b032d) (w 0x2f243e18c0d0762 0x3b1a0cbc57706d6 0x36475f89290c36 0xdac2bb8993032e)) (q (w 0x24c4496891f1222 0x1244288812303ce 0x7c2ea85cf002e 0x2020cbc26d1242) (w 0x20681e8b35089e 0x1944091875b085a 0x17542e78017032e 0x7c2ec8913003e))) (q (q (w 0xe8c0108322832f 0x24441c08f3500f6 0x113c29b806d201a 0x13dc095805b08d6) (w 0x244c48f81d9085a 0x1cdc1368197022e 0x173c00b85d90b8a 0x11d2095c01f0baa)) (q (w 0x65e2b283e50562 0x10ec1798c6b0195 0x224c4438ab70c3e 0x23a447188e70fbe) (w 0x24a4342860d053a 0x15dc28b892b032e 0x2444012807506ea 0x64c1e9810900c2)))) (q (q (q (w 0x12442e287371646 0x244c496802d0eb6 0x4ac091842d0bb2 0x7c2ea85cf002e) (w 0x6c56f4025802a 0xfa426d88d51256 0x2c9c236874106e6 0x3b6448e80711442)) (q (w 0x2dec036844501b2 0xb42cf859701de 0x24840958123085a 0x7c2ea85cf002e) (w 0x3afc494401b804a 0x3be510850b01b2 0x1a143a088cf0539 0x18403a81971252))) (q (q (w 0x3bc03d819307a6 0x9400d891106ea 0x1d6c2e285110e6e 0x4ac091842d005a) (w 0x7c2ea85cf002e 0x6c32880808037 0x17542e78017085a 0x6e091875b003e)) (q (w 0x3640c683750345 0x1b429481c71222 0x22c4235897900ee 0xfec02d81fb069e) (w 0x24ac0ec842d09ee 0x6c3cd82cb01aa 0x171409581230eb6 0x17542e780170bb2)))))) (q (q (q (q (q (w 0x6644b0401b803e 0x11b2012c13d1282 0x244403b84f900da 0x6840cc842d11f2) (w 0x176400d80171226 0x6e00f85d50b9e 0x1ba458a82b104c1 0x3b542ae852101e2)) (q (w 0x6c62b8ef9085a 0x5c2e285110e6e 0x5400f85d50b9e 0x26fc66e40098012) (w 0x1a7c03a84a709ae 0x113c6c9847108d6 0x12a00dc015085a 0x2600f85c50012))) (q (q (w 0x5a00fc1e30951 0x3a0c25f404b8a9a 0x244a036c6790cea 0xa640d08295023e) (w 0x6f420688f9057a 0x64448e873f0082 0xfe40f6407b923e 0x35616c859a8103)) (q (w 0x1dc2028c0510225 0x3fc57e40ef8e56 0x42619b836905ae 0x159400b86130191) (w 0x337407a8ebb1df2 0x3fc37040c98a22 0x944174832281eb 0x5a089c0151e7a)))) (q (q (q (w 0x370c1fa41238ba2 0x4f661d8cb08257 0x2820c6c4310a45 0x5a0c9cb4b1556) (w 0x3f2c3c44197885a 0x68658f831f0e56 0x148474384430191 0x5439f8511163a)) (q (w 0x68e0da83d08193 0x5f20dec4d5205d 0x3bb42204135826a 0x33a43238455083e) (w 0x184404483fd042e 0x5415c417d8e7e 0xaf414c811283cf 0x68e39f81a3023e))) (q (q (w 0x4e424c819509d5 0xf0c0b081630926 0x2a3c5d087df1556 0x1d142d488e911ba) (w 0x32ba0b0c37516f2 0x161400b416396ea 0xdcc3fb41958b2e 0x11240f541ed86c6)) (q (w 0x61403a8435090e 0x7ae00a8250830b 0x29ca0fdc0150795 0x545c54251802a) (w 0x9a600a8b9a84c3 0x2382141c015173d 0x542424295802a 0xa9e00a8c40853b))))) (q (q (q (q (w 0x3d9a158c0151945 0x5479e42b9802a 0xba600a8f96857f 0x3e9a191c01507cd) (w 0x540e44337802a 0xd4600a901e8393 0x29aa1a9c01516ad 0x54369435d802a)) (q (w 0xdf600a8a1486f7 0x32f21c0c0150e35 0x545be4383802a 0x9c600a8270871b) (w 0x23210ac0150429 0x545c2408d802a 0xe4e00a83b6871f 0x274a058c0150161))) (q (q (w 0x541ab4395802a 0xec600a8b1486af 0xb52164c0150591 0x5416842d5802a) (w 0xa4600a829085a3 0xd21dbc0150a2d 0x5403e4035802a 0x70e00a81c280fb)) (q (w 0x7212dc01504b5 0x5418b401d802a 0xa2e0cc828a802b 0x3a040c3e50101) (w 0x3e16b80dd01c6 0x1ed218bc1fb0821 0x752083c10b020e 0x23642af410b8422)))) (q (q (q (w 0x7fc47b8fcd1042 0x113c39d8b971516 0xaf418b43bf8782 0xa720dac251036a) (w 0x162400b429d841e 0xe6e03b839a862f 0x30e464643c78852 0x150429f843f0b3e)) (q (w 0x21d44b643cb8d66 0x7121e8ca4713e2 0x2dc46a643d38736 0xa321eac3751572) (w 0xf3c14c8c7b02e6 0xfa4308897d1f26 0x32a146c73d0112 0x1e7409243cf8062))) (q (q (w 0x5d60ba8034824b 0x98a1ebc1b10d45 0x1e9427e805b0466 0x2ef47ed876084c7) (w 0x22417443d98e8a 0x29c35f8db885d3 0x1ac3da87bb0fee 0x35842d1841e80d7)) (q (w 0x276226809c87bb 0x9a2034c06900d5 0x1ae12881b50532 0x8ca0dac2bd03d5) (w 0x4e442742518f3a 0x1b447ee42698b5a 0x6a60d480e487bf 0xbde17b8c1105f5))))))) (q (q (q (q (q (q (w 0x24d448e892d01c9 0x3324037801681cb 0xf86278801680df 0x168c20f81af0939) (w 0x1d4038841e87cf 0xfe6428801687d7 0x6aa1fdcd0d002d 0x8fc15b820b03fa)) (q (w 0x40741c083eb083e 0x2e9211fc05b1362 0xade16b82f90ef6 0xe064898eb31265) (w 0x116a1fec05b1251 0x2d2208c46b2092 0xc3406987f702da 0xd1e1a3816c816b))) (q (q (w 0x1062209c2571c5d 0x349c5324419823e 0x109e0458952883b 0x1f1c026824d0655) (w 0x9364668a8d11ae 0x19020c7c18f1401 0xc82217c63f00a6 0x63c52044318412)) (q (w 0xa94373842e831f 0xa1e38c82871f36 0x6d20f3c73903cd 0x4a417c41b58532) (w 0xcc0eb89328253 0x1c64120842e8067 0x107a0ebc6b30e2e 0x20c52142418bfa)))) (q (q (q (w 0x27ac00489fa8107 0x85c39788888877 0xb2c1f98231006e 0x28e201bc08902fe) (w 0x29020bfca670012 0xa2210bca790012 0xa264238c7108f2 0xcae4d18fdb0655)) (q (w 0xfce4b3800912ed 0x10f650880091401 0x10fe51a800914a1 0x110651d800914e1) (w 0x110e50980091461 0x4a20a7c14f13f1 0x96212fc37304be 0x9547aa42598672))) (q (q (w 0x361212ac3670672 0x15b46c087dd0bd6 0x1d02222c7450926 0x412224c32f04ca) (w 0x16541a641058c1a 0xb641b082f8869b 0x1f7412788c685b3 0x11660c78a3488ab)) (q (w 0x22443438df10dd9 0x116e46988bd119a 0x1bbc40184e5055d 0xabe34a87f30dda) (w 0x2eba0bacce902e9 0x28da1a3c3af068e 0x107a22eca5d0012 0x99a22fc50d1662))))) (q (q (q (q (w 0x1bc40888f7f0a96 0x1aec15983b31b4a 0x1162088c2a51f12 0x99e2a58023008a) (w 0x6aa159c0450839 0x24241f4808900ee 0xa840ed804513d6 0xda4517898505fa)) (q (w 0x1f1c41c854b0046 0x118619d874111ae 0x2743978fb30dbd 0x25f4038811b0a0a) (w 0x27ac1f483dd0112 0x8c022894712ce 0x2740d38460813b 0x46e3ba854b0dc6))) (q (q (w 0x251c48483e90715 0xab4011858b008a 0xcec08d8da5073a 0x114520411b8a96) (w 0x9641a3811a855b 0x1d0446b87c71042 0xa5401143478676 0x4bc61787bb008e)) (q (w 0xd1c06c80e101b6 0x20e455588bd0222 0x1d0446b88cb11a6 0x290a088c54b0676) (w 0xfac23a40b98172 0x6c41f485151dca 0x5ac5b389e910d6 0x3a943ca81831352)))) (q (q (q (w 0x44405c80090e9e 0x8c13382b3055a 0x27aa088c6e30a96 0x29da1a3ca010076) (w 0x8a1c5ca3f0012 0x118e2a58461808a 0x8fc09e818d0a5d 0x5c3a88d0d0bf2)) (q (w 0x22439e8ddf00f2 0x5ac0278b050bfe 0x2a40ec879f0d3a 0x8c3ba8463147e) (w 0x13a09ec3ed0a96 0x2e41c58009003a 0x99c15982ad027a 0x446088854b0046))) (q (q (w 0x232c5558e8304cd 0x19d425f84410e82 0x44619d81110cf2 0x113c62583eb076d) (w 0x4f60698a1f1426 0x61480e829d002d 0xfaa11fcba91df2 0x5a156c03519d2)) (q (w 0x372c2eb85d10036 0x18444be845e8037 0xc2466082d28567 0x2e4c20f83eb08a6) (w 0xb4e2c986511ac2 0x5c0b78e7312cd 0x2b0c34e8ddf0b3e 0x28fc044873d0f3e)))))) (q (q (q (q (q (w 0x28dc063865913d6 0x24f41ca8369034e 0x28d40b582d30116 0x194419d854b08b2) (w 0x290451c813d0222 0x7247e3408b88c6 0xd4432c8abb08ba 0x10f404183370f2e)) (q (w 0x72652187350ca2 0x25f419bc8df083d 0x196422e86110a1a 0x1cd432882d5147e) (w 0x139a16aca430e9e 0x6441ad83f3127a 0xc745a9835305a6 0xb5421d854b0046))) (q (q (w 0x29040458a430392 0x4f408884631472 0xacc7558d308117 0x4461f4805b0c22) (w 0x22a0e4cbf307ad 0xae4190408b8a92 0x31c0978adc8567 0x3d41f940c78676)) (q (w 0x290c18e83530322 0xd9c51f82a9018e 0x152c0118267009e 0x22c19d830d05ae) (w 0x31e231841d007e 0xa3417583eb0069 0x28041a382b30dc6 0x4be4f5873d0112)))) (q (q (q (w 0x377c054879f07f5 0x2a62a580230d3a 0x54c32c8395146d 0x2a451f809d0236) (w 0x1cf404483e912ce 0x8c3ba803f13d6 0x28da04ec54b02d6 0xb4c59583950cfe)) (q (w 0x6740a38a331066 0xd9c1f4833b013a 0x94c01f8775025e 0x2762a5816b0046) (w 0x24f459284010529 0x152c011809d01b2 0x27601f89eb07d2 0xd4c1ca8ee507a5))) (q (q (w 0x8c1bd8ea5063a 0xf7c0e5834d0a96 0x27452186d500fa 0xfc06389eb0112) (w 0x10741f4808b04a6 0x1f6231842308c6 0xe52045c4f907c1 0x407420f409d8cbe)) (q (w 0x2a62888ee9197e 0x1162063ca6d1475 0x4be230811b807a 0x1de403480510265) (w 0x29c1bf842f0f7a 0x1c6416d81d704fe 0xb6451783f50e2e 0x2f4340831b073a))))) (q (q (q (q (w 0x20e406f8369034e 0x2d2c46b87c70fb6 0x1d044658aab00da 0x1c4c68740518676) (w 0x1b474182c30f02 0x1af42234069875e 0x21242178f0d00db 0x29e3f987ed0ff6)) (q (w 0x21f205ec4ed1489 0x12f470e85b91076 0x3694389874b0c7e 0x9fc1d9877d0f02) (w 0x232c5558b4b0d7e 0x29a0e5c33b0e82 0x13c26c41d78cfe 0xc34822825500d2))) (q (q (w 0x235c3e388211072 0x1d044658aab1696 0xf9418440698676 0x1f1c12c81d684ab) (w 0x1d044658b4b11ae 0x2fa47a441d78c1a 0x2dec3f6884500f2 0x75c06c84c511a2)) (q (w 0x107c0238255146e 0x162c80e8d6107d6 0x232c5a58051128e 0x1a4063833b0e82) (w 0x1462a4812f00e6 0x4bc028803d0395 0x14603e854b08c6 0x7e42a48155147d)))) (q (q (q (w 0x195432b846300e6 0x14603e854b00a2 0x285c034c0451425 0x1462a5805101fa) (w 0xc52042c0090109 0x3c6c0b487231962 0x17fc0f8895d1cfa 0x1e5418e82730362)) (q (w 0x290c7518ac50306 0x214039803d02d6 0x14431c812f07da 0x812028c07d0a96) (w 0x108a039c22118ce 0x1442a58a4f008a 0x1f61f4801a80a3 0x31e49b894d128e))) (q (q (w 0x108207ec5d70245 0x244a34123809a 0x2b640ba412f92aa 0xf9474841558112) (w 0x4640a082b082d3 0x15cc71241419896 0x235c3e3825e82eb 0x1ca0c1c8cd151a)) (q (w 0x290c3ce81cb8376 0xfcc0ebc085146a 0x2c3c50041f9887a 0xc00380b4840b) (w 0x2c42b88470443 0xcb482187fd0fee 0x1b942b888171556 0x58c40587c70d1a)))))))) (q (q (q (q (q (q (w 0x34ec4db83d51442 0xb5c3a2833b06ea 0x28e42e3813a84ab 0x36da12fc94d12da) (w 0x9ce1f48267808a 0x40c0b380490265 0x20843ed87f7016a 0x1d0469188d70d76)) (q (w 0x9cc3428659134a 0x3f9456a837303b6 0xb5c09e833b009a 0x126371825504be) (w 0x10cc22f84f52091 0x1142c68a371a6a 0x1d6c32c8651018e 0x8c371825f00a2))) (q (q (w 0x3a5412040b58a96 0x1784227894712ce 0x348c2b586b107d2 0x1a1466181ff008e) (w 0x4b41398167134e 0x1243f781db0322 0x2a3419687f715aa 0xd6c1b188210f8e)) (q (w 0x112446b88cd1196 0x97c05a87411442 0x4f419d82d704aa 0x152c01180510e8a) (w 0xf4451c40498dc6 0x27ac1468a36816b 0x4b62318a010207 0x1ff453f88810149)))) (q (q (q (w 0x1aec1b18aab043e 0x3a3c4a288cb0306 0x19643a0883f1a46 0x12405a812d0d0a) (w 0x1dd409e833b0dc6 0x152c02881f90e8a 0x143c00380fa8093 0x21340c487eb10ae)) (q (w 0x1e32d88a9114e 0x215c45a82210511 0x185c3fe87f7047a 0x2b041dc80070d22) (w 0x15c440b8aab065a 0x58c40587c70942 0xdd469d89b71442 0xb5c3a2813d0676))) (q (q (w 0x11410280c6800f 0x27aa052c54b0046 0x31e2318a010302 0x1241a480a5000e) (w 0x152c0fc80510046 0x25a403e8a34800f 0x4fc00b4049948e 0x39f45d18a9f00f2)) (q (w 0x259c70f80a58b1a 0x37c0248045128e 0x1e2a5800701b2 0x76c0228169146d) (w 0x235c3e38ad50093 0x1acc69186850d06 0x1d044658b4b0836 0x12417d40fb8cae))))) (q (q (q (q (w 0x3ec09185550e32 0x348c34186850046 0x1f1c35982ff0836 0x2d2c4668a8d11ae) (w 0xcec32b87411196 0x6ec131404983f2 0x114500896703b2 0x12407dc3490046)) (q (w 0x383c69940498eb6 0x235c410833b05ae 0x2f2091c8cb1556 0x35841f340bd808a) (w 0x28044b389eb127a 0x1a1409180bd146a 0x1acc20d8c1b1a46 0x12406d80e10e8a))) (q (q (w 0x233454680510a96 0x195c3a088cb1696 0x7e407d80070676 0x1e2a580510eb6) (w 0x1265f0868f1ae1 0x28ea003c549000d 0x29242a480bd808a 0x7a003c54b000e)) (q (w 0x1f9c42a88470006 0x19643fe87f70016 0x306c3a086710656 0x2cac54688cb11ee) (w 0x205c41085af0b6e 0x3b8c5798ad11032 0x1d1419d82d70782 0x22411282ac8007)))) (q (q (q (w 0x28d44f683e9089e 0xe82005ca471406 0x28e200fc6850cb2 0x36e0228a010206) (w 0x251c1f485050575 0x1ac42b580451472 0x196400f8d23107e 0x1b8c3ba80db0d0a)) (q (w 0x14419d80030016 0xe09e80070a96 0x280206dc2cb16bd 0x3ee06d80e1808a) (w 0x8c32886b109fa 0x232c47b874115d6 0xf0477188171042 0x31c00541038676))) (q (q (w 0x14400183490206 0x30d2001c0070a96 0x2aac60d810d0f6e 0x232c1138a8d1696) (w 0x195c17f8741119a 0x2e3a286e30d66 0x23dc57586b101f5 0x7641e08ee31042)) (q (w 0x60407040c789fa 0x8c06380e18526 0xcec001800b0692 0xe003854b00a2) (w 0x196469a842508b9 0x251c49e83751442 0x21452182510382 0x152c028843f0eb6)))))) (w 0xf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,4685950423566022778905),(2,419245490366227134823456305071734728589318),(3,58335319884866473070862361),(4,2089175),(5,314474553079791145833554419743),(7,3456732573873856003056359173620433225001377798),(8,100609676443681),(10,1148550411634614431),(11,14631420108),(13,1044962121572671541),(14,9408924972110761615446),(15,38388006967745190673424413),(16,7563989327369485713461),(17,1835104),(18,864778000343506977),(19,178125984538633),(20,1315106069726666765),(22,16107708528),(23,1387146622072692741),(25,123708011151384),(26,8523422688884007436341),(27,1085494518219284663),(28,12886392889),(29,1144053406526529648),(30,2072663),(31,139103723774005),(32,106115691372568),(33,120960373202996),(34,1843415),(36,940942028867070225683328049229),(37,13826097243),(38,11363757331797856657428),(39,9335137992516650319958),(40,8321933337),(41,32039153918684608174850087),(42,105015642398744),(44,104465886863495),(45,1974501),(48,74357793311833460600520836),(49,1085495065156059188),(51,127008962560183),(52,15100198979),(53,140750441668765),(54,98532140271543189223563270),(55,1139522869065293959),(56,1122439),(57,140752589160607),(58,1122437),(59,1187977),(60,14161658060),(61,532371042198949929274484989976),(62,127008022716469),(64,125905893957768),(65,963839597006733376),(66,14429438048),(68,15503646887),(69,14631444625),(70,139102650818719),(71,139100503253044),(73,370272078236985594391291418254612587675654),(75,1022603457747123634779745738814),(76,628946084066479765023641755858),(78,8523427210078304043061),(79,1139516820543406132),(80,34897343597550057887119129673395410492580658888748),(82,1013397887760179348),(83,3992006271593757948868518003274280301001801734),(84,139102650818717),(85,11806208971939372064785),(86,963870386418819095),(87,860288142531239960),(88,1085491218207727668),(89,13134550210374361554989),(90,8485961693850715471902),(91,567611759503734256304188192348828246310941),(92,139646433148953),(94,15100371030),(96,4685909879624235917343),(100,9335043411424836812853),(101,3911115110478942609412),(104,386275075026117138326220955672),(105,1491011),(106,19647332230746031970844692),(107,968374535534575763),(109,8892402627797768077505),(112,1013371494581403702),(114,628928550693744426818577080344),(115,86871888109601),(117,10000425012),(118,123155906043937),(119,1139540462862303411),(120,10537312308),(121,10000310324),(122,160950341060676716899420332057),(124,62642445476902687780620717695296790550),(126,122609976574111),(128,107599010100150317097590829),(130,37783433336942139713953837),(131,14647012062339440762884),(132,2398324456700885835801),(133,1044962118955237511),(135,77380587633773209278914584),(136,1148544913941913757),(137,9076622338665963839638),(138,74355948493304303359090835),(139,118211258318872),(141,1139528361791193152),(144,981902930092195864),(146,77077876478043212406513717),(147,117659959279767),(148,940927521757171775546038067220),(149,314473645684265489936268328992),(151,85770363387932),(152,124826276857169123924820030),(154,86443915016464795191918606),(157,1080985970789310621),(158,6845808707),(160,7933018786634942021779),(161,74356870952121123842064520),(162,8080642276071874658451),(163,96718751334932021088870425),(164,37782769200088648121753620),(166,314473646274561300294705479712),(167,117659959001142),(168,123155771826209),(170,8523364142088851537973),(172,2576175538829464527169595507990557),(175,1711436585126035507),(176,11602063195353064818041053460457814066566470541332),(178,63473212974265539158703144723340951583),(180,15839568036),(181,139103053725792),(182,32040297616812779986280454),(183,314465182133594508309005803540),(185,15369371781),(186,123315045764145496264917058),(189,125908510883892),(190,76775645027646455691272375),(191,126452293746774),(192,123708011634800),(193,13909408012320305946644),(194,132505580839045),(195,15034138710),(197,11806208974138932191257),(198,990907377212645429),(199,1013427572224737344),(201,4605276767710307142546524546651228236683886636),(202,14832746653),(203,14631420101),(205,135254359744647),(208,5192928282312656551866946456838294),(209,968380035038961821),(210,132504104657031),(212,314474552821352054828417916945),(213,1044931881714614408),(214,12885696576),(215,12282290311),(216,15101280465),(217,130857387729079),(218,12953534641),(222,8228180198765087563912),(225,9445881507352281227316),(228,140202833338525),(229,140752589430943),(230,1139543210634780829),(231,1148550411231920335),(232,1612345298226036774),(233,314473645684251962642765398038),(234,127555161342088),(235,869282147713417302),(236,1974505),(239,4638727885508245064030480805139944912011493407),(240,1315079681447600132),(241,1315106069726666756),(242,1139543212245393596),(243,9408920465210451878045),(244,11074052148),(245,12483674284),(246,14610384314609596538926),(247,15369281669),(248,1148541615004549206),(249,11611185204),(250,106115154288692),(251,1062190337140148175408543801370),(253,106115691282591),(254,1026915284114505781),(259,1720444883153936415),(260,12282355879),(261,11745419399),(262,15503581351),(263,118211392823431),(264,15503515783),(265,124807187431476),(266,1139543209829204020),(267,138546921832534),(268,1040435979809603719),(269,279808000370424893023302664236),(270,1711437685778645052),(273,11879637157),(274,8560329707622524969126),(275,113945870734198511432958029),(276,8228216244057733849112),(277,824246153117728854),(278,15637815461),(279,96768164659336),(280,127555161342116),(281,140754602959008),(282,127554490237064),(283,5152326318254455299283060167671944),(284,4259615217133407014784872632749628052252082220),(285,15385052988466639962148),(287,1139543211305590941),(289,13208377720165559361615),(290,1711473419906539573),(291,126035128867289459990233148),(292,76776087835077566113988807),(293,37782916828106974120345656),(294,13909727805827403153461),(295,279807395833728110513388732462),(296,140202833617056),(300,1387144423317872660),(301,1107991623890296884),(302,124826276857169123924754470),(304,106115557081140),(305,76171219011323988981325984),(306,13909417057452846129197),(307,8560302650284189712470),(308,1032479775090480891390486372381),(309,9372026980363983839438),(310,12885368885),(311,309519165960538665034744758289),(312,9076667379610039926836),(314,126035128867268016493469716),(315,12885434425),(321,139100905914420),(323,80972835169738361797122696190874304930436243952514623216092990039354155188244),(325,38388006895676051561898013),(327,13577600837514064363600),(328,7047507517102942773384),(329,123707272642614),(330,139103321620614),(331,314474552895139031673011953689),(332,12953460911),(333,1416241615782932048582867976830120821545877548),(334,968387730009636996),(337,314473645684265488836488069151),(339,97868213100596),(343,33615920458638984900718694187678088617114525351980),(344,119861197504711),(346,8781519478279179124878),(347,6247130727656419591367832811749382),(349,120956816244849),(350,12953460909),(351,105015642783903),(352,16174686381),(353,4259929638372505564529667108835480893705797676),(354,1040449725516734599),(355,15089999660526313381934),(356,8560158549395201302673),(357,16174817457),(358,16174686353),(359,15369773275),(360,77077913376017366998450228),(367,9445881518900173848699),(368,14646976032994075500562),(369,12282388532),(370,12550823988),(371,12013690932),(372,72846340961463739788550294),(374,4685968447859532750873),(375,314465182133594509408584589334),(378,881445952805698018997334089749),(379,51177427936562260286586388410324459526),(383,4686036006804967112760),(384,77380661366798129219485894),(385,103366039732276),(386,103366039601204),(387,97867541938228),(389,103365100077108),(392,113945944395045975534002214),(395,123709890969806),(399,104465886920854),(401,76473819441645366543835308),(403,38387896246749454301323311),(411,9224480046620204908676),(416,38385793119740276307656724),(417,1720444884026368059),(418,11437256077716543168534),(420,16107044928),(421,132504104517768),(422,16980353230),(423,132498198421528),(426,1612349146651205670),(427,8855482116402176360500),(430,9408979015306290364575),(444,881489780646695517812570234948),(446,1139543211641413806),(448,76168156378859413577310232),(449,9445746381768991645748),(450,1040432131183263807),(451,106115557072948),(452,106115556941876),(453,131949851967574),(454,9445818460806795747517),(455,1148550411634614465),(456,1153060607526183069),(457,9224371956933029175430),(458,8560320698225723146293),(459,16979828788),(460,15033098264),(461,127558449922193),(462,38387231988296573545340957),(463,945882908765635680770709717039),(469,14905446628856175190060),(472,118210855846020),(475,127008022913160),(479,23204026046882636546510461883552507907625783279647),(482,1040437629077045423),(483,127558449504325),(484,33854018585813373099032620),(485,40878122108431104105064486619365302370),(486,140200686117036),(487,3911115110478942609445),(492,63140905975320217622819762066220875804),(493,886463600268612827217258004558),(494,1013410532143898758),(495,1148545463832141990),(498,1908965),(499,869295344068042884),(500,1908967),(501,1196169),(504,7646725943238417499071848217174048),(505,86869875015710),(508,8301971695155180470431),(510,16174055448),(511,38388006967746290789105719),(515,38387564205356127059689528),(517,124826276897701520571383855),(520,8560325195777231667396),(521,13577312605488242204717),(522,8892371075658247446664),(523,127006345191574),(524,1040449724376080543),(526,126458199507046),(527,9798992004),(531,117658214170652),(533,178125984538628),(535,59485184138906111196473262619454980140),(536,1107989974220161199),(540,8322211864),(541,100064014549046),(542,105561572687936),(543,123153758814294),(544,8456593494),(545,8456421443),(546,285875567684741413316828879265675010294961960355479596),(554,33615797800456339924670011851176018378201472794641),(555,123709890871320),(556,963838496421363776),(557,113945427958292598468919373),(558,125352782102614),(559,1040457422769201286),(567,633902074024950218950148726942),(571,4361032535711079418520640812392479),(573,15053020595190753755202),(575,118210252169351),(577,100066162565253),(580,96718234826099056733233197),(582,15385134050510213914643),(583,314474552489432272435614572573),(585,14093884496543895789647),(586,124826276857169123925016614),(591,703177750449056501326776868884),(593,126941195970631135958433804),(597,126035128889807458127020068),(601,126035202730826948493983789),(603,13577312604388730724423),(604,4169432570757894053905),(605,13208337187768711651407),(607,7181353014),(613,72543961455162702881554456),(627,19647258425753687946420244),(641,127556637982855),(642,130857454854279),(645,37783101295547710678949941),(646,15504023685),(662,7261417112660377793911753280249916),(670,122060220711062),(680,206715770167352),(682,13208337187768711503919),(683,129661795582611912733114394),(686,13154541620),(703,9335065932723589333078),(711,64681368659495298676523040),(720,21104030014092485154350856367713730626),(722,1720444884026400827),(725,2576128491667288936085707345477676),(749,106113879220276),(752,1071984270166769830),(777,15436906723),(781,126035977494082992298827836),(785,93091900048575592447320089),(787,107599010140684363212816420),(788,59544208811002853518180408),(789,940927521831035310835316924436),(790,14020088513049668362285),(827,1603340298196131876),(829,1711436585125773371),(830,6752310062980900307046),(836,111234310058345647269781549),(853,1080994217999302828),(855,1135037413527748780),(859,108203030288100962167349295),(860,14020088508101261893661),(871,9445818460806728515759),(874,140200551833772),(875,1148541613930717359),(884,81922609283096),(906,14093884491596093415511),(910,15369732244),(934,15385156547615750807578),(939,9408969986661927780404),(962,131957436178623),(966,1153061708313116862),(984,93696436745360301518741529),(986,1787965337157812228),(988,1751958533056086060),(995,3547445),(996,1860053722890649650),(998,3318031),(1000,3547409),(1001,309519165776192828636427362333),(1003,2576145825244878819315182056243225),(1006,262470492037476332793191841836),(1007,3547421),(1008,206715165876279),(1009,3547423),(1017,1769972931565568044),(1019,1783483730447679532),(1021,1819512527466643500),(1022,1842030525603495980),(1023,14499618272979467206722),(1033,138003609215111),(1035,3383607),(1037,3137847),(1040,3547447),(1042,14942340130748496445506),(1043,126034501605920164077404172),(1052,3547457),(1053,3252551),(1055,4686036004056255397944),(1056,3318085),(1064,1013430326641557663),(1069,11437274089915626545177),(1073,7647042893973143025875772632375316),(1075,933445177628144475216412164125),(1076,3514711),(1080,4237314471934693842528054887920280583996391470),(1081,77078319244940828349309135),(1095,125356540198969),(1096,3416421),(1097,3449189),(1098,3481957),(1101,3121511),(1104,3481959),(1112,132506722082952),(1117,38388006967746293204910118),(1118,3481969),(1120,77078356079878331919204404),(1124,38387231988296573209804831),(1133,3837215534296473141280),(1135,1126035161940942995),(1142,14130674390354677497892),(1162,37783433305396048984211485),(1182,963856087936049173),(1186,4686036004056255135800),(1195,37783433336941040001228877),(1208,1148522920622260288),(1212,1135037413527888044),(1214,1044962122311065735),(1215,9076662876008936013876),(1220,14698127508),(1223,114861087508177387602190381),(1238,85771907293237),(1244,4686035992508094652447),(1250,16913186940),(1255,172884213855163229083058753705734876659768),(1256,1148541615004549255),(1296,468407350286786580),(1298,1144036915261579422),(1300,14765039668),(1301,3837215535396253270048),(1302,7896071240446439505981),(1305,38387231988298772769931295),(1323,314474553079768621790184005663),(1335,9076622330418150146100),(1341,96716463916146683877253149),(1343,1720444885033271358),(1345,1044962121035686024),(1346,15369142419),(1349,14093884498192760234015),(1350,3416445),(1352,14020088513049400139836),(1353,74357719601440899886145702),(1354,14093884496544566927422),(1355,1153061708313116883),(1357,113945944467105218839371798),(1361,1396149973036736534),(1365,3383679),(1371,13134644792563942072388),(1377,1153054010859307228),(1381,70622499146272974635121726990330511407),(1383,7932847631706153353351),(1386,1387138925356941332),(1388,127008962699430),(1389,1017869596650553368),(1392,968380035039117471),(1393,127008023134358),(1394,1720444885033402462),(1396,14765670605),(1399,76171182117838041390874820),(1400,122060220391559),(1405,309521886228302928163606331430),(1407,135802303709236),(1412,314473646385435442613838397520),(1416,12617670708),(1420,9445872513898734166068),(1422,14765711508),(1425,12214280245),(1427,127557107761288),(1429,3416373),(1433,13758603411),(1434,131956697014296),(1440,3449209),(1445,3383655),(1448,1004416529646256264),(1449,140204712927420),(1452,38388006967746293205024816),(1457,7708078258839841491549495354630173),(1458,96716463925156082155233305),(1463,4686036001854748819506),(1465,4686036001856426573880),(1467,309521885453314471244691963924),(1468,14020097521897922011165),(1469,13758603412),(1472,93696436785893249061896230),(1473,9076622340864584368191),(1480,33854018585804027250196524),(1481,15100780691),(1482,103366039478324),(1488,38388006895683748747452445),(1489,1013430876330262687),(1490,11363464596172743024676),(1494,11437260579666835972134),(1498,869283245211238424),(1500,9408884439712303276198),(1502,1711437685778513980),(1503,72544109479557728331432071),(1504,8855464076159572877366),(1505,8855400994427634491478),(1507,440751388853116100960460701748),(1517,999917328065093779),(1518,1148550411634614448),(1520,1711436586065436741),(1521,11806713380046446723104),(1522,103366375276596),(1528,314474553079777631738687561757),(1530,97868145918004),(1532,869299192425062449),(1543,76169411045731338307141684),(1547,14020088513050473963612),(1549,14020088513050473570349),(1555,96718677547953526690521113),(1560,968361341596360756),(1570,1040455223410835663),(1573,118210789040275),(1579,14429495348),(1582,14093884498192089145375),(1583,93091014604860055328366597),(1584,1148550411634614491),(1586,1148524020133584948),(1593,14020088513050473963580),(1594,117653516066873),(1595,486445391383396408),(1599,38387231988298772770119712),(1600,135802303840308),(1606,14093884498193834369118),(1609,7261894951168312449307894360694816),(1626,13577375657532561612848),(1631,118211594346631),(1636,16980336836),(1638,1085494518889906311),(1639,14093884498192089227295),(1640,9297978754048064987190),(1643,6288180879510229744508012237086742),(1645,138003139313814),(1646,702644564997996597),(1650,3837215534296405893149),(1651,14765154356),(1655,1080989267109158966),(1658,38388006927208945736409119),(1660,38388006927208945669283871),(1661,4686036001856560807992),(1662,3837202021298500706326),(1664,40047212550011432053880776452055957536),(1665,127008694296791),(1673,7748761920290362835610211705143332),(1681,2576175538829796663166556833333304),(1682,14093884489946423025695),(1688,131956228079773),(1690,9298122895627641495638),(1695,21104029996757999467943174895263260718),(1701,108505778278839387553194006),(1702,14020097521898996146236),(1705,1711436584052023325),(1708,1720444884831576111),(1712,15100780677),(1719,93696436745360302324047897),(1720,13134568226422474448964),(1723,13134550210374026240036),(1724,86867257516055),(1726,130857387729111),(1727,13208337187768912502791),(1730,96718751605150747711701024),(1734,96718677547955176494858271),(1737,15503909014),(1740,1148550411231936732),(1743,1720444884026376251),(1745,9298167939327006572692),(1746,4685941404820822024217),(1748,127556637491281),(1749,5152341173534926836467689682354326),(1758,124826276771579287373799446),(1763,16107044951),(1764,17614319630945720700304928369056727044),(1765,15503966423),(1766,1044962121573073032),(1771,74357129229057802106028178),(1775,9076883579334148350118),(1776,1085495068646211720),(1788,96718677764131257143500817),(1789,1108003719927685279),(1791,1085495066833854599),(1797,15828247720897538654240),(1803,76775645059172200757969032),(1805,122060220588179),(1806,886463599641382996314285588558),(1808,7261870192367526728186649626689543),(1814,14020088513050138124341),(1816,122060220711091),(1830,1148541614736023735),(1832,14429905031),(1835,1153045214564942031),(1836,111225344855152483302244369),(1837,14093884491596093440062),(1842,135254360244374),(1843,13134590746619634556964),(1846,139101174472756),(1853,9445818463007429894320),(1854,15101173908),(1860,2576175532481275687022846613364761),(1863,113945944521174806136946767),(1865,4685909879623765975069),(1871,508966138299310136),(1872,1013431976714281105),(1876,1108018014988288207),(1885,1108003719927685270),(1886,14020097521897586565149),(1889,1108005919286091926),(1900,131951932645510),(1902,14093884498192558989367),(1904,1108007568553951367),(1909,96717644530285399425548319),(1916,16980304077),(1920,1040435979809603750),(1921,8818588628804915822788),(1933,15101214925),(1934,15235555533),(1939,14093884498193834369086),(1944,12214345785),(1945,623994323909329235075456016580),(1946,37782769078492557694197789),(1948,963857191810539654),(1949,314474552304843223513530892319),(1951,15369691284),(1954,314474553079768622890031177759),(1991,1130507972356915350),(1992,119688342092259209330933804),(1999,12885614656),(2001,945897415875457571913424764975),(2005,1044962120431878255),(2008,881445952805698035489740070933),(2014,115457101755155197461012511),(2022,132506654990502),(2027,1153054011261837488),(2028,4686036005155766779960),(2031,1711489362825150524),(2041,1139540462795194525),(2050,124807321936022),(2054,126459138875416),(2062,16979828883),(2078,131956831232024),(2084,127557309071495),(2086,124829818695060227310936086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719865 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec0aa81251485 0x152c21f86e3000e 0x31c0228082818f 0x31e2a5843f087a) (w 0x1a0c342816908b9 0xdd4311812903b6 0x290c0f38947127a 0x10fc028833b010a)) (q (w 0x1c21d86e30a96 0x235c46687c7151a 0x1e19d86570e82 0x20c07dc0090171) (w 0x10f4063817f000e 0x2f452440038006 0x942001c54b0006 0x10a417a40078382))) (q (q (w 0x224406c85290c36 0x16fc0cb40bd8d0a 0x152400140c78822 0x60c14382f88007) (w 0x20e41b5827504b2 0x232c5a588d70f8e 0xfb44668a8d048a 0x6dc05241038cae)) (q (w 0x1b94375814c814b 0x67414b83b51466 0x4363a2836b0676 0x1144b380a51279) (w 0x144086812381b2 0x1172086c5490006 0x1c742948d350c52 0x4bc042858d1cfa)))) (q (q (q (w 0x152c3ad833b021a 0x1524028800306d6 0xf62086c0df01b2 0x4ac54685af0b6e) (w 0xa5c1da88330ce6 0xdac19d819d028e 0x3662096c74501be 0x16345218e7d03e2)) (q (w 0x4b409780850716 0x14409e810d0246 0x3642a480030a96 0x4b4091410d81be) (w 0x152c001854900d2 0x2f0c125412380a2 0x11742148d990caa 0x39f438e852903e2))) (q (q (w 0x4bc042858d1486 0x152c19d810d0246 0x1524028800306d6 0x152c01180df01b2) (w 0x2a3403483d8810b 0x20cc33985af0b6e 0xcec0a3829702de 0x22c41fc40df86d6)) (q (w 0xfac3d481d909fa 0x6dc07480731746 0x251c4b3858d014a 0x1dd41f6875b008a) (w 0x8e206fc0df00e7 0x2a3417e862b0c32 0x3542d78aab1656 0x3cec41888330942))))) (q (q (q (q (w 0xa5c1da816f073a 0x1d141b5833b028e 0x15ac5bb40d5834e 0x99c51b81db013a) (w 0x144001836b0676 0xfa402280850a92 0x39f403c8522821b 0x4b67c783928247)) (q (w 0x4b416083a31a01 0x5c03c818d05d2 0x54c4d680890676 0x21406f836b034e) (w 0x1442a580030a92 0x845c18d00825b 0x191c03a86fb0456 0x17fc0968f1d1162))) (q (q (w 0x13f47e6812307d2 0x54c086801f147e 0x22439e833b0e8a 0x3540228967016a) (w 0xdac0d383410526 0xc04280df00d2 0x48e2a480510a96 0x1d411580210651)) (q (w 0x4ac00b83a31162 0xc5a010c59f0b82 0x84091812d8afa 0x43400f8a3f1f9a) (w 0x2d41f480890e7a 0xa4c0a987450676 0x259c1b581a70682 0x152c06f80d5008a)))) (q (q (q (w 0xc042854900d2 0xea40c9402180a2 0x4142b885791196 0x19545b987410b1e) (w 0x154205ac74506d6 0x16c2198a3f10c6 0x8405a8a3707ca 0x12fc034833b008a)) (q (w 0x152c06f81a70682 0x144001836b010a 0x862a580230a92 0x16c6cc88730259) (w 0xf1c484406983b2 0x1a1432c826f0496 0x2d6022836b0676 0x184404e84331e65))) (q (q (w 0x1d6c1f480b508ba 0x28fc042800300a2 0x842a5843f008a 0x2884081409d8a92) (w 0x2740bf86570e82 0xfcc2e68069147e 0xc1b5875b0676 0x114521808500a2)) (q (w 0x1524010854b087e 0x104421681f081ab 0x16c4398069003a 0x7602281d909fa) (w 0xbe406fc719085d 0xe9c3e38b4b0436 0x60c2b8857904fa 0x3cd446d88d71196)))))) (q (q (q (q (q (w 0x5fc32b87410292 0x10ec00e8a3f013a 0x11452180d50212 0x1441b5875b0676) (w 0x10fc2218441010a 0x54c2a585490042 0x117204ec003034e 0x28fc1f48111016a)) (q (w 0x674273843b003a 0x290c1b581c912ce 0x37a05ac0450eb6 0x9d45a582f90dce) (w 0x60c15283a70f8e 0x163c46b88cd1196 0x5fc32b874111b6 0x10ec00e8a3f016a))) (q (q (w 0x7244b3819d09ce 0x1d6c19d80451486 0x274097844106d6 0x15240428021087e) (w 0xe028854b0006 0x111200ec54b0045 0x232c41c8aab0816 0x1d04082857311ae)) (q (w 0x24ac806860d16e6 0xe041fe805b0036 0x76449689210672 0x24d43a2875b1262) (w 0xc02289270012 0xfac45882b08043 0x1cfc1758e651d86 0x1d045918ae1023e)))) (q (q (q (w 0x76402d801b201a 0x238c5a080518006 0x2449a891116f2 0x30c15b40858006) (w 0x1f1c5a58e210f92 0x232c3068a211042 0x144495900d11ae 0xb5c1fe805b0036)) (q (w 0x54c0d1891d1646 0x1d1449881d9010a 0x1144938009126a 0x2160018021123e) (w 0x5843a086831f61 0x24ac806870b0c1a 0x247457280370d62 0xf045558b411126))) (q (q (w 0x2e8446e88e309b6 0x2de42bb828b0332 0xb2c0ec892d1242 0x244c2d48021123e) (w 0x24d40228927010a 0x24c402d83fd0012 0xb5c1df409d8006 0x2449a8037123a)) (q (w 0xde0018913124e 0x2d2c5558a910141 0x232c34783bb151a 0x4144a28cfb119a) (w 0xdc495900d0e82 0x16a43a2892d1242 0x2449a89271226 0x2d6001805b07fa))))) (q (q (q (q (w 0x107c0748b330281 0x2d45918cbf0187 0x144404e8911030a 0x8448f80451262) (w 0x12a010c0850006 0x1c2c05084f709de 0x1d7c35886830d1e 0x124c41d81751c3a)) (q (w 0x2d2c55581ed0ffa 0x232c193860d151a 0x2474495900d119a 0x24840d1801b00a2) (w 0x24d43a281d9125a 0xd8c1b989250012 0x247c16583751222 0xc02d83fd06d6))) (q (q (w 0x3a409a80d68097 0x107c47c8d7f0122 0x2d2c0d282c9014e 0x1ec1d183c30fc6) (w 0x33ec46b88cb123a 0x4034306874119f2 0x76449680371256 0x61402d83fd123e)) (q (w 0x24d449389130b52 0xde00189250012 0xdc59181a50185 0x249c49281850096) (w 0x247c1b1837306b6 0xc1ba891106d6 0x24c449280450042 0x403463f40218006)))) (q (q (q (w 0x16c046801b123a 0xc0ec8009126a 0x30448981510672 0xc4938009126a) (w 0x24d40608913047e 0x11449389330012 0xc49289310042 0x3c0ee8f90806f)) (q (w 0x38845d28acb0f6a 0x1f1c5a580e301ba 0x234c3068a211042 0x24ac80688d71196) (w 0xff402d801b00a2 0x2449a892d1242 0xb5c00181d9124a 0x2474498891102ee))) (q (q (w 0xdc48f803b1646 0x249400480211266 0x247c3d0806b0006 0x24c40108933006e) (w 0xd340c6400f8006 0x12e2888d931fae 0x80c5d282071b91 0x3743e38aab0402)) (q (w 0x235c465831101c6 0x24ac80687411442 0x24441fe805b0096 0xf042d4892d1242) (w 0x1ae0018009126a 0xe441be86cf002d 0x1ee0e687a10b32 0x2c8c007891300d6))))))) (q (q (q (q (q (q (w 0xb2c01d87a1123a 0x7640048037123e 0x8402289271266 0x3e00189251262) (w 0x7fc1aa806d03a1 0x1ed405f83eb0356 0x1fcc3fb81db108a 0x388462f8acb05ee)) (q (w 0x183441087c71696 0x403446b88cb11a6 0x248400d80511256 0x24940048935125a) (w 0xc49482cb03b2 0x7941b8836105ae 0x2c8c48e835b1262 0x24441b4891f0076))) (q (q (w 0x240108933001e 0x1fda01bc003124a 0x8045518c5f020e 0x235c18888210f8e) (w 0x12c495900d0e82 0xdc48985a90782 0x2474591892905ae 0xb2c01d87a103ca)) (q (w 0xd841b48371123e 0x24d449689211222 0x11449389330012 0xc49289310042) (w 0x43a01bc00f06b6 0x5c3a88ff30dfe 0xfac1d8847309de 0x76408b8185203a)))) (q (q (q (w 0xee1ad80031266 0xec48f82cb00f5 0x84499800f006e 0xc492893103b2) (w 0x6e00d903c801f 0x24a45a083e50e82 0x24d45bc801f11c6 0x1b8c00189250012)) (q (w 0x2f6c20f4021801e 0x10d415885d7041e 0x2c742928583069a 0x194400d40378a22) (w 0xdc06c8a210037 0x24cc08b808d123a 0x249402289270042 0xc488800f0dc6))) (q (q (w 0xc00d89248043 0xde200dc00f0dc6 0x10ac25a8493069a 0x317c306845b07b6) (w 0x233444888d70f8e 0x1d044658aab1696 0x1a0c413403b8d66 0x5a42708575005e)) (q (w 0x24a415781e30052 0x1f9441e88450076 0x1acc56587b90fe6 0x2b540ed807d1256) (w 0x20843e38b4b117a 0x235c46688cb11a6 0x36416b801b0e82 0x45c0468037123a))))) (q (q (q (q (w 0x24940048935125a 0xcc4938933001e 0xda41b88003123e 0x841ad837506c2) (w 0x48200dc0031222 0x18347618dfb0796 0x44c15e80811252 0x24ac81e83eb0412)) (q (w 0x106439882eb063e 0x2b8408f873f0082 0x24d400d826d1646 0x1b8c00189250012) (w 0x114492401b801e 0x262014c0030043 0x24a449583e50c22 0x1b8c496801f0016))) (q (q (w 0x6c4898511001e 0x24944888009126a 0x22c11b401f8006 0xac475d846d0a76) (w 0x160c1a68075086a 0x1040648cbf00c2 0x247c00786e30e7e 0x45c49985111d26)) (q (w 0x244c0148927003e 0x244400489350036 0x1d0200fc003124a 0x205c79f88cb166a) (w 0x3dc2418aa319ba 0x2449a891d0782 0x11da017c0031226 0xbc6c9892b207a)))) (q (q (q (w 0x3c371801f123a 0x2449a801b1226 0x50a00fc003124a 0x324664834d0562) (w 0x24ac5f88933022e 0x16a42888435076e 0x1b8c39f806100ea 0x247c020847f001e)) (q (w 0x244401489271d26 0x2449a801b1226 0xc00f8b23124a 0x34c457480168037) (w 0x144409d85d70ba2 0x249400786e30036 0x2cd467e401f8006 0x247407b826b0782))) (q (q (w 0x14646258ae3188a 0x113c0d88dcd07d6 0x2449a83e91a06 0x7c489800f0dc6) (w 0x23e2017c003124a 0x167c0298ea10156 0x12247de813104ba 0x20e455583b50b4a)) (q (w 0x235c4658593123e 0x11dc3a089330066 0x24ac81e86b30016 0x2449a892d005e) (w 0x6c00786e3124a 0xbe001801f1226 0x232c55583850f01 0x178459a86b10e82)))))) (q (q (q (q (q (w 0x2b6c04482250e5e 0x16a400786e3123a 0x7c489802f124e 0xfa431c8009126a) (w 0xce0018925089e 0x7fc692881b1759 0xf046be8ad90d62 0x7fc7d58d248077)) (q (w 0x1d0446583111556 0xcc1e0803b166a 0x3c37183e9089e 0x244c01789270b52) (w 0x24940048935003e 0x2a448e40338006 0x2c20389330782 0x16a4019892b207a))) (q (q (w 0x24d4496802f124e 0x3c37189250012 0xc00f89130036 0xfa40be80348017) (w 0x17bc584402f8012 0xce3a286850b42 0x248401980a91265 0x24940048935125a)) (q (w 0x32d424a88b68077 0x8d4150868303fe 0x10dc0f781730c6e 0x40f401d892907ca) (w 0x249c2d4802f1256 0x11fc03080750052 0x9b459180410e7e 0x6c00f89130016)))) (q (q (q (w 0x2449a800f0dc6 0x452005c003124a 0x10d420f400f85d6 0x7641f58de1199a) (w 0x22402a800e8037 0x22c400b400f8e7a 0x23e442880771506 0x24b407281a90322)) (q (w 0x247427e877503b2 0xfc499801b001e 0x98a00fc0030016 0x3a40524029976a) (w 0xa448f801f1222 0x6c01f81d902ee 0xc493800b0a56 0x1dc0fe8414803f))) (q (q (w 0x39c0b888f9010e 0x3ce40668191033e 0xed41b5812b08ae 0xbac48f8fcd0652) (w 0x60439e808900aa 0x244c2da89b9123a 0x6c0098019003e 0x1b8c295892700b6)) (q (w 0x2c01f89330e8a 0x4e00585470006 0x8cc1668b330389 0x2f7400d8873002e) (w 0x31843cc8015071e 0xe6400ac05b03b2 0x2c01f8013126a 0x56c6c240138006))))) (q (q (q (q (w 0x24842b880a1009a 0x1200cc003125a 0xf74052804701b2 0x244c34780191222) (w 0xdac1cf8bbd1c5a 0x24840c0891f199e 0x235c3e38839125a 0x232c5558b4b151a)) (q (w 0x1d0446688910202 0xc21c87450c1a 0xdac5b182b6800b 0x31747108029123e) (w 0x1234002891d05ae 0xf4371892d0e8a 0x20841fe860d0872 0x233454688d70f8e))) (q (q (w 0x1d044658aab1696 0xc2958927069e 0x1a443980c6800b 0xf402d8005126a) (w 0x2c295892709fa 0xc009892b03b2 0xcda002c00b0a8e 0x1434167897d0492)) (q (w 0xfa430881b300ce 0x1ac454940138e7a 0x24a459a86851a46 0x24b449087750026) (w 0x2c21c80af007a 0xc1f480051262 0xe52009c0890e7a 0xfa41ef84570222)))) (q (q (q (w 0x9d200cc0030112 0x1a143a088cd017a 0x115c00c8929166a 0x24d409283df123e) (w 0x24c41f480890026 0x2c0018439000a 0x182c2aa842e8027 0xf94219862f049a)) (q (w 0x348c34186851252 0xbfc3a286b31836 0x10e4498892d1242 0x2334546892b061a) (w 0x40f43a088cb1696 0x2c00180050026 0x186c06c82748033 0xfaa00fc36b0d0a))) (q (q (w 0x6c406c8475150a 0x24a421982cf10c6 0x10e40028931003e 0x2c3a088cd0006) (w 0x186c06c81288053 0x1e32017ca8d0d0a 0x10cc1ca8f030bee 0x24441ba802f1252)) (q (w 0x393412881e70362 0x14ac014891f0f3a 0x23344988439015e 0x40f43a088d70f8e) (w 0x24d400580050026 0x244201dc0030032 0xbc48f837503ce 0xec1f28929003e)))))))) (q (q (q (q (q (q (q (w 0x23343e38019126a 0x4c81e874111ae 0xc21c80051262 0x117c1ca40138016) (w 0x2bbc0d885892092 0xf43088433059e 0x3b6200cc3e90016 0x244c35880a50a0a)) (q (w 0x94449a8c5d1a46 0x247c4888aab0382 0x1d0401483751196 0x24a459a86850a16) (w 0x24b449083e90032 0x2c21c80051262 0xbe0018013123a 0x99456582270535))) (q (q (w 0x1d143598c8d0e2a 0x10e4496892105fe 0x208446982d70006 0x232c5558b4b11ae) (w 0xe54494403b8e82 0xdd43e9850b0ad6 0x247c12881c11222 0x24d421c89210052)) (q (w 0xbc495903d0076 0x24c44938013123a 0xa6001800b000a 0xdd448f80071221) (w 0xf94494850b003e 0x233401d89350052 0xbc495903d0e82 0x249c21c8013123a)))) (q (q (q (w 0xc00289310016 0x2cd2002c00b0a8e 0x604371903d0032 0xc002826d1646) (w 0xfac06783208027 0xd420b873d0112 0x60437180550032 0x10e4002826d1646)) (q (w 0x14b200cc0030016 0x7e342821d1136 0x172472b88e51fbd 0x10b46b88017112a) (w 0x3ce40d040298852 0x1e2c29485c9135a 0x31cc3b287430ad6 0x1b8c0f3873900aa))) (q (q (w 0x1e7401482510376 0x2c8c0c086851c9a 0x64495800504da 0x2c21c852b0026) (w 0x15e424f40298006 0x1d1c09c81f6805f 0xbc06585090b5a 0x2adc30f803105e6)) (q (w 0x1f7c5a588930486 0x23a446e88e311ce 0x24440c88bb50052 0x7c49a81e704a2) (w 0x183400986e3125a 0x60434280191256 0x141368b23124e 0xa6001800b0872))))) (q (q (q (q (w 0xf9c49a81df1225 0x187c6b081e71122 0xdd417883731222 0x4c371832f125a) (w 0x1a1400c892b0c1a 0x141368b230302 0xa4001800b0872 0x4012009c003124e)) (q (w 0xfac5778a85018a 0x6c4208847508fa 0x24a41f28433059e 0x60437180190026) (w 0x9b43ad852b124e 0x10e40028b2300aa 0x2c2a380030016 0x1677c80368007))) (q (q (w 0x5ec1f284510a05 0x25a005c0030866 0xebc4658a9b01ee 0x2c49240138d66) (w 0xb3c0d883568017 0x16c001843307ca 0x2c2a380230033 0x14242b882688017)) (q (w 0xb9c07583068053 0xd600185da805f 0x28fa005c01d0015 0x640054037808a) (w 0x66001802e8017 0xbe001879d0385 0x65201dc5a90545 0x14440218c31053a)))) (q (q (q (w 0x1634021403f8006 0x15dc247404b8006 0x1461d88472809b 0xc1a029c0030605) (w 0xc182405b8006 0x19e001838680c3 0x3c2035c0030615 0xc075406d8006)) (q (w 0x1ee00180f280eb 0x78203ec00305cd 0xc19f40818006 0x21e00182e2810b) (w 0x39b2045c00305c9 0xc5f2408d8006 0x25e0018a6e8123 0x2fd204cc00304c1))) (q (q (w 0xc607409d8006 0x2a60018282814f 0xb82055c0030ead 0xc15340af8006) (w 0x2f60018b94816b 0x315a05fc0031631 0xc64040c18006 0x3160018afe8187)) (q (w 0x339a063c0030705 0xc2ae40c98006 0x33e0018b10819b 0x25fa06ac00318c9) (w 0xc37440d78006 0x376001827081b3 0x85206fc003178d 0xc0fa40e38006)))))) (q (q (q (q (q (w 0x10e001804281cb 0x2302073c003072d 0xc51440e98006 0x3c6001838881d7) (w 0x2da058c0030161 0xc04f40b78006 0x3ce0018212813f 0x42080c00303d1)) (q (w 0xc0f940118006 0x41600182d08207 0x18a047c003011d 0xc12d40638006) (w 0xd7c1b683c88007 0x41e4e78cfb1fb2 0xffa084c0f100c1 0x22f4209410d875e))) (q (q (w 0x3d43eb82c3103a 0x396c38b85b710b6 0x352c0ce83af152a 0x3d619886b301fe) (w 0x3600680af16dd 0x752057c3bb1b3d 0x7640ff80cf07d6 0x3394150831106b6)) (q (w 0xccc46487e10b52 0x40344898911075e 0x18e40738025123a 0x3aa2012c91f0016) (w 0x1b4021819501e6 0x4034488835b0e76 0x1d1467d89150076 0xee00585a90a22)))) (q (q (q (w 0x107c15080710215 0xd6c41880cf1dd6 0x198c07b82ef1b7a 0x24cc012892b15c6) (w 0xccc2d480c10076 0x247c48983af01da 0x24944988511123a 0x96011854b0046)) (q (w 0xee0608af1083d 0x36401d820f0451 0x3b60028ef900ea 0x245448880c1007d) (w 0xccc07689330e8a 0x247c492891d075e 0x1d407e803a81db 0x3b2002c0051df2))) (q (q (w 0x960118025003a 0x148c08c8dab1c35 0x30465f80d9083e 0x3b628887750e7e) (w 0x2f606780bd083d 0x107a076c01d01d9 0x35c079c07500f6 0x3b408f873f1ca2)) (q (w 0x1ec080805a81db 0x61c076802481fb 0x1d408c80d6804b 0x21c72880fd083e) (w 0x3dc82640d78e7e 0x4c4958d931b96 0x1b8c59a87e11196 0x9448e8f310016))))) (q (q (q (q (w 0x280a009c187003a 0x61c06b8013035a 0x9608181ea8027 0x3d14076c1d91261) (w 0x15ac48981d50b3e 0x10c01f819b1dc2 0x82c07389330a22 0x107c04581eb0532)) (q (w 0x4040678061018a 0xd4078891d0206 0x2c49480e500da 0x37fc0e380e2806b) (w 0xfe0058651166a 0x2fc3b887a10d55 0xd32021c00b011a 0x40c021851f16a2))) (q (q (w 0x14f466d80c50186 0x33c1d883eb1cca 0xad205fc0c1011a 0x204c2ef81eb09a6) (w 0x30e02187510ea6 0x38e15e8103045d 0x93c3ee82ab1cb1 0x12d413c88f9117a)) (q (w 0x7ac0de88f3026e 0x100c3bf81d30bbe 0x1d4c4098773080a 0x10c06187430ea2) (w 0x1dd42b5856f0aea 0x23449689291242 0x38c48981990b52 0x71c20640e78016)))) (q (q (q (w 0x147c0f5806f0532 0x38c440980c506b2 0x38c1d885111bae 0x30420f80bf00be) (w 0x33c2c1814b07d6 0x7aa037c005011a 0x1ac045822d053e 0x11cc236851f013e)) (q (w 0xd3403784c709a6 0x1741d880050186 0x107c05f805f01c6 0x23406783eb0182) (w 0x23d4705846c80df 0x3143b88e5b0a3e 0x372c6eb88131256 0x30420f83b10a22))) (q (q (w 0x1448985a9019e 0x24ac11d88ee813f 0x14c327877f03b6 0x3bc21487270e86) (w 0x23449485210086 0x76c47640438016 0x24ac035860d1cb6 0x11b41f484290a3e)) (q (w 0x10c1a684c708e6 0x1bc04f85390f0a 0xb407186ab01ce 0x3dc02f805d0696) (w 0xf040cc803f017e 0xec420f89130b52 0x45c060800507d6 0x244449485110eea))))))) (q (q (q (q (q (q (w 0x24cc04680cf006a 0x1aa002c00b123a 0x36420f802d8202 0x3944002403f819e) (w 0x16499808d007e 0xd6c06783eb00a1 0x24c454681d90ec6 0x1347a288ef09b6)) (q (w 0x15dc3a285a91516 0x3b459340438182 0x24ac80680170066 0xb14107859f0ba2) (w 0xfc1f583b10076 0x14444968921019e 0x512019c00b0182 0x36420f8da300fa))) (q (q (w 0x26c567403b8a22 0xec038811d0416 0xd449480330132 0x2c06080050eb6) (w 0x394400180bc8067 0x244a01dc0870e7e 0x244449480330086 0xec48e8005006a)) (q (w 0x1ec01640058016 0x74002402d883e 0x1b408440058026 0xb6067802c8027) (w 0xd2a002c0050045 0x752019c0710422 0x141410886b1051e 0x61a01ac07107d2)))) (q (q (q (w 0xd943fe4005800a 0x6bc079403b86ee 0x3f41158097064a 0x151c0024043810e) (w 0x6bc054802c800b 0x3af4488404d8412 0x16002802280a3 0x2c51b805d808a)) (q (w 0x1be005892880bf 0x1ba03dc06d0149 0x17e02f806f8a92 0x182024c6550091) (w 0x84002408d80da 0x25e02487dc8043 0x356426185af020e 0xed44648fd919f6))) (q (q (w 0x36144658aab1122 0x2a3431688d71072 0x17c3a28741119a 0x12416e81648137) (w 0x26c0bc80f90626 0x18b444888d71042 0xebc3a288cd151a 0x1d044658aab1dba)) (q (w 0x19c237409f80be 0x2f60c0891c8153 0x26c6ac800d0fed 0x20e40ce8da51b1a) (w 0x18b44658aab11ae 0x1d143a088cd151a 0x25c5c8400d80be 0xa1438c82dd0966))))) (q (q (q (q (w 0x35bc33a85b70b5e 0x34c1768cf50f62 0x224446b8821061a 0x17c3a088cd151a) (w 0xc3402740978e8a 0x26e02e8a41000a 0x1ec4a38a2d16c9 0x27c46b89671072)) (q (w 0x284c01080050e82 0x27e50083af1476 0x251c516856b1d11 0x28e400d8b930192) (w 0x84002809f0caa 0x174500809b00be 0xcc04c802c8137 0x195406d8a390d92))) (q (q (w 0x72c4b380970ca2 0x1e94010805f09fa 0x179404d83ed08b2 0x344a019c05d000a) (w 0x24434186b103b6 0xa841ad8e7b0e1e 0x1e7c1da8da5028e 0x235c41c800509fa)) (q (w 0x232c55588cd1122 0xa5204bc1d90e82 0xafc02c809b81e6 0x14047809712ce) (w 0x1dba04bca4113d6 0x3c046ef838d0afe 0x23c39e80890646 0x25c3288655083a)))) (q (q (q (w 0x1e7c4f5808709fa 0x8401980051482 0x1204bc05f00ba 0x16420f407380e6) (w 0x3f41d1856b0192 0x1cc1b78a2b16e6 0x259c4f58011010e 0xcc51d8021001a)) (q (w 0x3602e8a01012e 0x29a039cb930035 0xc8400d807300ea 0x195451c873d0112) (w 0x21c02f8005001a 0x25c3ad803313d6 0x27ac0c0805d1402 0x36002805d0066))) (q (q (w 0x3600680370009 0x31d4492833501c1 0x36002800d00ba 0x1d32019c07b0009) (w 0x333c0a7403782ae 0x244a04bc52b12be 0x2aac21c8ccf0066 0x16aa019c7411196)) (q (w 0xebc76e8a2b006e 0xdbc1cf8579119a 0x232c55588d71072 0x3c49540378e82) (w 0x361402c841f0142 0x21c008805501fa 0x15e42b88037123a 0x244c019891100a2)))))) (q (q (q (q (q (w 0x24b43a28ccf0c5a 0x235c41c89210872 0x2aac5a588cd151a 0x3402f87411196) (w 0x244c62e80bc801f 0x3c21c891f0162 0x143a088cb1556 0x88c385400f801a)) (q (w 0x115c4bc86c71f9a 0x1d40648019013a 0x1d6c27e801b00fa 0x2c3288439201a) (w 0x3e0068005001e 0x3c00dc5490019 0x179408d89c4801f 0x289456140338a56))) (q (q (w 0x76438889790d5e 0x2c002877509fa 0xb2028c0a9006f 0x1e940d2803700ce) (w 0xde16580050162 0x3c033c3ed04ed 0x2c4165805080eb 0xe400287750f4a)) (q (w 0x152429584390eb6 0x247a007c00d001e 0x1d6c007852b006e 0x1400680750066) (w 0x371c006400f8036 0x1694217400d801e 0x1acc3068c930d12 0x2aac5a588cd1122)))) (q (q (q (w 0x1d0446988bd1196 0x11c04d400f801a 0xa94154834502da 0x232407f87b101ea) (w 0x28ec010819d1466 0x235c41080051482 0x19643a088cb1556 0x2c006805d146e)) (q (w 0x69c5f180ba8037 0x26c03d8427012a 0x6c4b381b909fe 0x242446b80771072) (w 0x290432c84b90e82 0x28dc010800d000a 0x6e00583af00ba 0x15ac51681bf0c05))) (q (q (w 0x20fc4a2859f1212 0x1ea432c8cfb0972 0xfb437180050eea 0x1a143ad83af0042) (w 0x17451b800d0036 0x6e02e89eb0016 0x3ce402b83e903a9 0xfdc1ad82a100c2)) (q (w 0xc941d182bf1456 0x28e439e80891e02 0x1d0446b8839001e 0x34520808f0cb2) (w 0xc3402e8a3b146e 0x2c00d8011010e 0xd6c0468a2c801f 0x21c1f68659128a))))) (q (q (q (q (w 0x3400786850036 0xcf4005805d146e 0x1140c7400f8042 0x20200dc005001e) (w 0xd52010c7b90fca 0x141201bc00d0d66 0x1acc51c802d07d2 0x2514691835b0d62)) (q (w 0x1a1451d8a130cb2 0x6c006805d146e 0xc4010401b8016 0x11e005888e8073) (w 0x2bec45d8bb517f1 0x17941d1830f0782 0x343598745000a 0x3e8c1a1803880a3))) (q (q (w 0x22dc4798ab71cce 0x2d2c45082571122 0x2bec01b88bb113a 0x3434287450d66) (w 0x2a340248870806f 0xa043a28a131122 0x16bc2db86b3015e 0xe8c18f822b12ce)) (q (w 0x28ec01b81ff1e4e 0x21c07e8a370cb2 0x249400d833513d6 0x179402e8459191a) (w 0x2c006800f000a 0x21144ab87fe8093 0x227445c83db0dda 0x259c2db85af0092)))) (q (q (q (w 0x32341d1831f0456 0x3f43a286851e4e 0x284c19a89eb010e 0x7fc30686b3124a) (w 0x3432c8a3b006e 0x179402e8459146e 0x2c002801b001e 0x76c1ad80528093)) (q (w 0x22445468e671a9a 0x28dc342804911de 0x142f28459001a 0x6c19a89eb010e) (w 0x2c02e800f124a 0x37408180908093 0xf14044873d0132 0x27ac04380491472))) (q (q (w 0x2804492801b066a 0x10e4007c00f00ba 0x2e0200dc00f0a92 0x8438c800102da) (w 0x2a345f08d770c3a 0x1aec2d588211122 0xdb446b88cd0cea 0x1d047ec8cfb06be)) (q (w 0x1a1432c883f128a 0x340868745001e 0x3c03783af0036 0x1b405280968043) (w 0x25144658cd11556 0x846778bc10e82 0x1b8c007800501a6 0x2c00d875b001a))))))))) (q (q (q (q (q (q (q (w 0x401580928043 0x1bcc274842b004e 0x21843e68a7f07de 0xb1c3fd8d3f1086) (w 0x179431386771aee 0x333c1b6835f000a 0x6c34287451f46 0x60068659001e)) (q (w 0x22f400081db0121 0xd6c3e888911556 0x233446588d31d1e 0x3a7c3a0894511ae) (w 0x17c3428659107e 0x4400d8745001a 0x1ec48840018042 0x24744338c5d1226))) (q (q (w 0x6c0078005125a 0x232c555800d01a6 0x862a4800e8023 0x17c32c87410022) (w 0x3944884011801a 0x44968867123e 0x1d043428e9f0022 0x6c006805f0cb2)) (q (w 0x19c000c00f0a92 0x9e0448f008023 0x12a015c011123d 0x295a009c0130e62) (w 0x3c006815902ba 0x340288b588093 0x1412028c0010036 0x14449584531c2e)))) (q (q (q (w 0x10341508299045a 0x1b8c3ba810303f6 0x24aa028c071001a 0x8bc0ff8211006e) (w 0x144029808b036a 0x24440248913176a 0x247401580710026 0x11c32c801b0bca)) (q (w 0x141ad802d001a 0x14411a40138002 0x247c01680710422 0x332015c3e90022) (w 0x76c1f586270852 0x1024106823103aa 0x31c1f4802b0132 0x244c48f892b176a))) (q (q (w 0x238c555889318ba 0x4c6a6801f11ba 0x3c2f28021123a 0x11c32c80050036) (w 0x1600680110002 0x144f983351259 0x9ec5ac40058002 0x244c49583c3006e)) (q (w 0xb43f980590432 0x21c1ad836506ee 0x24b4006805f0cb2 0x10418680851046) (w 0x448f80e51222 0x600880050036 0x400f80271255 0x6c007891f0082))))) (q (q (q (q (w 0x196400280870022 0x3c2a4800d00be 0xe001802c8003 0x4005806f08b9) (w 0x360008934800b 0x3e00680091249 0x2e2008c933007a 0x62c1ad801d16a6)) (q (w 0x410b843b07e6 0x3ea00dc5490027 0x162c074401f8002 0x7c521801d0b9a) (w 0x1524000800b042e 0x1d0446b88390036 0x440028655067a 0x762a5800e8037))) (q (q (w 0x10a40e78ab70715 0x12c2948e7d00f2 0x114521858d00da 0xc4215401f8002) (w 0x2adc73380b70936 0x2104034838b0d0a 0x2cc1f983ab0b9a 0x309c53d8b6507e2)) (q (w 0x7c0978a2d034e 0x18341f680451486 0x235c41c84410eb6 0x19543a088cd1122) (w 0x3c19e801b0002 0x7421f843b000a 0xe941fa401f8002 0x2adc498402186be)))) (q (q (q (w 0x14a449a8429039e 0x2dec01180170b1a 0x403685471312 0x1d0446688910036) (w 0x9e00f80050caa 0x32a015c3ad01a1 0xc43a38579125a 0x90c7338c730eca)) (q (w 0x1a426589310d0a 0x244c48885cd06de 0x22443ad802b126a 0x232c5a588cd151a) (w 0x400586550e82 0x6c01385470046 0x9dc48e8005003e 0x1600f854907da))) (q (q (w 0x6e20f80ab11bd 0x8240d780b501b2 0x15449a87390642 0x44000808701fa) (w 0x1431c861307da 0x1b5419040118016 0x290c047804d0e72 0x15240008087042e)) (q (w 0x141f680d70022 0x21c1f18430803f 0x3cc00d40278e72 0xe8c19081af0037) (w 0x9c05a812f1e6a 0x195439c804307e6 0x18e4309845d1486 0x21c07e83ed01ae)))))) (q (q (q (q (q (w 0x6a015c00b0002 0x1524015401b8e72 0x4419e8005003e 0x40c1488090800b) (w 0xc9419080570daa 0x3f405a801b035e 0x460138739010e 0x6e00080b9001d)) (q (w 0x3600d85490019 0x35841f58bbf083d 0x1b45c9898916f6 0x24ac00a891107d2) (w 0xf400285470046 0x20e46fc88f88037 0x1d0421488d70736 0x544988b350996))) (q (q (w 0xdbc19985470046 0xfa401e89330036 0x247400580051256 0xaea00dc00d001e) (w 0x2dec1c583eb177e 0x1cc5c9858d1312 0x7e00083e900da 0x56004804f0029)) (q (w 0xa942558039048d 0x84342836f131e 0x2a3444881a7184e 0x4c0b5835c8043) (w 0x233441c8021042e 0xe2c32c874111ae 0x10fc00f812f002a 0x27ac00d833d0a96)))) (q (q (q (w 0x5fc220800d0012 0x2c000845d000a 0x305a009c01b0a92 0x44533401599ae) (w 0x6e00580010c26 0x16c148805701e5 0x3436a810300a6 0x6c044867d1e02)) (q (w 0x4c043800507da 0x15c14840058002 0x21c00c8053083e 0x90c1e78e668027) (w 0xf3200cc685156e 0xb4207807100c6 0xb2c3cd81d9020a 0x762a3801c8037))) (q (q (w 0x5c06483eb1161 0x8cc2e485bf0bee 0x280c3cc806903b2 0x741a4801b000a) (w 0x340048083007a 0x2da00bc001000a 0x280200dca8d0d72 0x3400480051f3e)) (q (w 0x340038022803f 0x8600e8022800f 0x1bb2011c03308b1 0x15e406584bb0d6a) (w 0x1adc018801b0ae2 0x1a143068c771cce 0x232c5a588cd1122 0x19643a088d3117a))))) (q (q (q (q (w 0x114c6d48034804f 0x3ac064841f07d6 0x17dc00a402b87d2 0x28e439a802b0ad6) (w 0x208454688bd004e 0x1d0446b88cd11a6 0x196419a80ad04a2 0x110400781d7025e)) (q (w 0x1e74004845d0876 0x128a000c00b0002 0x1a2c2bc807f09c6 0x1adc2bc801a801f) (w 0x5630688910032 0x141c2d984b70a69 0x15ac2bc85210196 0xef418c40278852))) (q (q (w 0x9c00d815f0402 0x2d2c4108869116e 0xc400a88a51146 0x22443428ab71cce) (w 0xb7a00ac029151a 0x115c2fb8c170da2 0x28a00dc7350ad6 0x114c1ef80651772)) (q (w 0x3241f5841f0422 0x24ac1f4801b01d6 0x35e44968a8d002a 0x27443918f1a802b) (w 0x1bbc358878d0f12 0x1fec12982ab079a 0x2394639867b0e86 0x209420f88950076)))) (q (q (q (w 0x3ac064801908f6 0x1e742b585710af2 0x6e12186850cb2 0x14844e88e5700f1) (w 0x2adc00c84290922 0x10a454b85208033 0x1ac4248800f13a2 0x1ae46a984550fba)) (q (w 0x6444a889311ca 0x155c473400f8486 0x1d1c09c85ad182e 0x3c20f40198a12) (w 0x92007c0eb0192 0x147c06f806b0116 0xfc038844d08da 0x17ec22b86d70132))) (q (q (w 0x1adc00d8019001e 0x24b432c879d0c1a 0x3e128802f11f2 0x17dc368844b0601) (w 0x24ac1f4802b08ae 0x5444e88b9001e 0x9440e58bb5024e 0x1e7400480d31222)) (q (w 0xbc000806f0cb2 0x2472007c0010a92 0x8c000800f0a92 0x1400f80070042) (w 0x340048017003a 0x25c408180128003 0x140448f01064a 0x1604380fd0e72))))))) (w 0x184c00880d50005 0x340008739000a 0x16 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h20 h44 h58 h59 h60 h64 h76 h92 h100 h106 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,Z4069,Z954,Z954⟩,Z1640,(R Z2483 u108 108)⟩,⟨⟨Z265,Z3757,Z265,Z265⟩,(R u21 Z1140 21),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z519,Z3899,Z519,Z519⟩,Z1331,(R u100 Z2056 100),Z2901⟩,⟨⟨Z749,Z3985,Z749,Z749⟩,Z1532,Z2359,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z4090,Z988,Z988⟩,(R u101 (R u65 Z1692 65) 101),Z2564⟩,⟨⟨(R Z348 u69 69),Z3789,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1182,(R u37 Z1913 37),Z2795⟩,⟨⟨Z558,(R Z3926 u76 76),Z558,Z558⟩,(R Z1389 u92 92),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z786,Z4007,Z786,Z786⟩,Z1551,Z2385,Z3305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1061 85),Z4131,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1782,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z408 1),Z3833,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1221,(R u37 Z1971 37),Z2826⟩,⟨⟨Z651,Z3946,Z651,Z651⟩,Z1447,(R Z2220 u108 108),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z819,(R Z4027 u20 20),Z819,Z819⟩,Z1572,Z2412,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1085 21),Z4149,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u100 Z1850 100),Z2677⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,Z1256,Z2025,Z2858⟩,⟨⟨Z694,Z3966,Z694,Z694⟩,Z1506,(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z904 u20 20),Z4048,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1596,Z2433,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3557,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z967,Z4073,Z967,Z967⟩,Z1647,(R Z2487 u108 108)⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,(R u21 Z1144 21),(R u101 Z1896 101),Z2766⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,(R Z1339 u122 122),(R u57 Z2076 57),Z2907⟩,⟨⟨Z762,Z3990,Z762,Z762⟩,Z1538,(R u106 Z2366 106),Z3259⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,Z4095,Z1022,Z1022⟩,Z1712,Z2579⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,Z1197,(R u101 Z1934 101),Z2799⟩,⟨⟨(R Z563 u76 76),(R Z3932 u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1393,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z791,Z4013,Z791,Z791⟩,Z1557,Z2392,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1066 85),Z4135,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u100 Z1796 100),Z2643⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1225,(R u101 Z1987 101),Z2839⟩,⟨⟨(R Z665 u69 69),Z3952,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1462 21),(R u60 (R u44 Z2233 44) 60),(R u57 Z3112 57)⟩,⟨⟨Z830,(R Z4033 u20 20),Z830,Z830⟩,Z1580,Z2416,Z3341⟩⟩,⟨⟨⟨Z146,Z3722,Z146,Z146⟩,⟨(R u85 Z1106 85),Z4154,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u100 Z1860 100),(R u100 Z2685 100)⟩,⟨⟨(R u106 Z492 106),Z3879,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1274 121),(R Z2033 u36 36),Z2866⟩,⟨⟨Z709,Z3972,Z709,Z709⟩,Z1512,Z2325,Z3204⟩,⟨⟨Z922,Z4052,Z922,Z922⟩,Z1603,Z2437,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4078,Z971,Z971⟩,(R Z1655 u92 92),(R u121 Z2516 121)⟩,⟨⟨Z305,Z3776,Z305,Z305⟩,(R u85 Z1157 85),Z1905,Z2771⟩,⟨⟨Z534,(R Z3918 u76 76),Z534,Z534⟩,(R Z1363 u59 59),(R u121 (R u106 Z2093 106) 121),Z2911⟩,⟨⟨Z777,Z3998,Z777,Z777⟩,Z1542,Z2370,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),Z4101,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u100 Z1751 100),(R Z2589 u122 122)⟩,⟨⟨Z378,Z3820,Z378,Z378⟩,(R Z1204 u20 20),(R u101 Z1939 101),Z2806⟩,⟨⟨(R u44 Z584 44),(R Z3936 u76 76),(R u44 Z584 44),(R u44 Z584 44)⟩,Z1400,(R u44 Z2179 44),(R u121 Z2944 121)⟩,⟨⟨Z797,(R Z4017 u20 20),Z797,Z797⟩,Z1561,Z2399,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4140,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1800 100),Z2647⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,(R u101 Z1997 101),Z2849⟩,⟨⟨(R Z670 u69 69),Z3957,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4037,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1585,Z2421,Z3399⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3742,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1110 85),Z4160,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R (R u100 Z1868 100) u108 108),Z2700⟩,⟨⟨(R u106 Z504 106),Z3883,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1299,(R u100 Z2044 100),(R Z2884 u64 64)⟩,⟨⟨Z719,Z3976,Z719,Z719⟩,Z1517,Z2339,(R Z3209 u122 122)⟩,⟨⟨Z926,Z4058,Z926,Z926⟩,Z1627,(R u44 Z2448 44),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4086,Z982,Z982⟩,(R u37 (R u1 Z1666 1) 37),Z2554⟩,⟨⟨Z335,Z3783,Z335,Z335⟩,(R u85 Z1168 85),(R u37 Z1909 37),Z2791⟩,⟨⟨Z554,(R (R Z3922 u20 20) u76 76),Z554,Z554⟩,(R Z1367 u59 59),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z781,Z4002,Z781,Z781⟩,Z1546,(R u106 Z2374 106),Z3298⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u92 92),Z4126,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u106 Z1755 106),Z2594⟩,⟨⟨Z403,Z3827,Z403,Z403⟩,Z1216,(R u37 Z1960 37),Z2814⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,(R u60 Z1407 60),Z2215,(R u121 Z3038 121)⟩,⟨⟨Z812,(R Z4021 u20 20),Z812,Z812⟩,Z1566,Z2404,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1079 21),Z4144,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1811,(R u60 Z2658 60)⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R u57 Z1242 57),Z2009,Z2853⟩,⟨⟨Z681,Z3962,Z681,Z681⟩,Z1496,(R u101 Z2304 101),Z3155⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4043,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1589,Z2427,Z3437⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3749,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z4167,Z1129,Z1129⟩,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z513,(R Z3895 u76 76),Z513,Z513⟩,(R Z1311 u58 58),(R u100 Z2050 100),Z2893⟩,⟨⟨Z731,(R Z3981 u20 20),Z731,Z731⟩,Z1524,Z2349,Z3231⟩,⟨⟨Z932,Z4063,Z932,Z932⟩,(R Z1632 u64 64),Z2471,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z4070,Z956,Z956⟩,Z1641,(R Z2484 u108 108)⟩,⟨⟨(R Z272 u5 5),Z3758,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1141 21),(R u101 Z1892 101),Z2753⟩,⟨⟨Z520,Z3902,Z520,Z520⟩,(R (R Z1336 u92 92) u122 122),Z2057,Z2903⟩,⟨⟨Z751,Z3986,Z751,Z751⟩,Z1533,(R u106 Z2361 106),Z3245⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3582,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1016,Z4092,Z1016,Z1016⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58)⟩,⟨⟨(R Z350 u69 69),Z3791,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1190,Z1931,Z2796⟩,⟨⟨(R Z559 u76 76),(R Z3927 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1390 u92 92),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2937 121)⟩,⟨⟨Z787,Z4008,Z787,Z787⟩,Z1553,Z2388,Z3306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1062 85),Z4132,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1783,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z415 1),Z3835,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R u37 Z1972 37),Z2829⟩,⟨⟨Z656,Z3947,Z656,Z656⟩,(R u21 Z1449 21),(R Z2221 u108 108),Z3105⟩,⟨⟨Z823,(R Z4029 u20 20),Z823,Z823⟩,Z1573,Z2413,Z3331⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1103 85),Z4150,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u100 Z1851 100),(R u100 Z2679 100)⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,(R u121 Z1265 121),Z2027,Z2859⟩,⟨⟨Z697,Z3967,Z697,Z697⟩,Z1507,(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z906 u20 20),Z4049,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1597,Z2434,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z968,Z4074,Z968,Z968⟩,Z1648,Z2488⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,(R u21 Z1145 21),(R u101 Z1898 101),Z2767⟩,⟨⟨Z529,Z3909,Z529,Z529⟩,(R (R Z1340 u92 92) u122 122),(R u57 Z2080 57),Z2908⟩,⟨⟨Z763,Z3991,Z763,Z763⟩,Z1539,(R u106 Z2367 106),Z3260⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z4096,Z1027,Z1027⟩,(R (R Z1734 u36 36) u42 42),Z2580⟩,⟨⟨Z374,Z3797,Z374,Z374⟩,Z1198,(R u101 Z1936 101),Z2802⟩,⟨⟨(R u44 Z569 44),(R Z3933 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,Z1395,Z2170,(R u121 Z2941 121)⟩,⟨⟨Z793,Z4014,Z793,Z793⟩,Z1558,Z2394,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1068 85),Z4136,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z1797 100),Z2644⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1226,(R u101 Z1988 101),Z2840⟩,⟨⟨(R Z666 u69 69),Z3953,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1470,(R u60 (R u44 Z2242 44) 60),(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4034,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1582,Z2417,Z3375⟩⟩,⟨⟨⟨Z152,Z3724,Z152,Z152⟩,⟨(R u85 Z1107 85),Z4155,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R (R u100 Z1865 100) u108 108),Z2686⟩,⟨⟨(R u106 Z495 106),Z3880,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1277 121),(R Z2034 u36 36),Z2872⟩,⟨⟨Z710,Z3973,Z710,Z710⟩,Z1513,Z2329,(R Z3205 u122 122)⟩,⟨⟨Z923,Z4055,Z923,Z923⟩,Z1605,Z2439,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4083,Z972,Z972⟩,(R Z1657 u92 92),Z2537⟩,⟨⟨(R Z326 u5 5),Z3778,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),(R u37 Z1906 37),Z2776⟩,⟨⟨Z538,(R Z3919 u76 76),Z538,Z538⟩,(R Z1364 u59 59),(R u121 (R u106 Z2096 106) 121),(R u57 Z2923 57)⟩,⟨⟨Z778,Z3999,Z778,Z778⟩,Z1543,Z2371,Z3292⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z4102,Z1038,Z1038⟩,(R u106 (R u100 Z1752 100) 106),(R Z2591 u122 122)⟩,⟨⟨Z400,Z3823,Z400,Z400⟩,(R Z1205 u20 20),(R u101 Z1941 101),Z2811⟩,⟨⟨Z586,(R Z3938 u76 76),Z586,Z586⟩,(R u60 Z1401 60),Z2188,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z805,(R Z4018 u20 20),Z805,Z805⟩,Z1562,Z2400,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z4141,Z1076,Z1076⟩,(R u100 Z1801 100),Z2648⟩,⟨⟨(R u65 Z449 65),Z3862,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1232,(R u101 Z1998 101),Z2850⟩,⟨⟨Z671,Z3959,Z671,Z671⟩,(R u85 Z1482 85),(R u37 Z2287 37),(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4040,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1586,Z2424,Z3412⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3745,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1111 85),Z4161,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z505 106),Z3884,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1302,Z2045,(R Z2885 u64 64)⟩,⟨⟨Z720,Z3977,Z720,Z720⟩,Z1518,Z2343,(R Z3210 u122 122)⟩,⟨⟨Z927,Z4059,Z927,Z927⟩,(R Z1628 u64 64),(R Z2459 u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z4087,Z983,Z983⟩,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨Z343,Z3784,Z343,Z343⟩,(R u85 Z1170 85),(R u37 Z1910 37),Z2792⟩,⟨⟨Z555,(R Z3923 u76 76),Z555,Z555⟩,Z1379,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z782,Z4003,Z782,Z782⟩,Z1547,Z2375,Z3299⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1044 21),Z4127,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u106 Z1756 106),Z2601⟩,⟨⟨Z404,Z3828,Z404,Z404⟩,Z1217,(R u37 Z1961 37),Z2815⟩,⟨⟨Z645,Z3942,Z645,Z645⟩,(R u60 Z1410 60),(R Z2217 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z813,(R Z4024 u20 20),Z813,Z813⟩,Z1569,Z2406,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1080 21),Z4146,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1817,(R (R Z2670 u20 20) u36 36)⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,(R u57 Z1245 57),Z2011,Z2854⟩,⟨⟨Z684,(R Z3963 u20 20),Z684,Z684⟩,Z1500,(R u101 Z2310 101),Z3158⟩,⟨⟨Z883,Z4044,Z883,Z883⟩,Z1591,Z2430,Z3439⟩⟩,⟨⟨⟨Z258,Z3752,Z258,Z258⟩,(R u21 Z1130 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z515,Z3896,Z515,Z515⟩,(R Z1312 u58 58),Z2051,Z2894⟩,⟨⟨Z740,(R Z3982 u20 20),Z740,Z740⟩,Z1527,(R Z2351 u42 42),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z933,Z4064,Z933,Z933⟩,Z1634,Z2476,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z957 u20 20),Z4071,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1642,Z2485⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,(R u21 Z1142 21),(R u101 Z1894 101),Z2764⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,(R (R Z1337 u92 92) u122 122),Z2061,Z2905⟩,⟨⟨Z755,Z3987,Z755,Z755⟩,Z1536,(R u106 Z2362 106),Z3257⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z1018,Z4093,Z1018,Z1018⟩,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58)⟩,⟨⟨(R Z352 u69 69),Z3792,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,(R u101 Z1932 101),Z2797⟩,⟨⟨(R Z560 u76 76),(R Z3930 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1391 u92 92),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2938 121)⟩,⟨⟨Z788,Z4009,Z788,Z788⟩,Z1554,Z2390,Z3310⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1064 85),Z4133,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1785,Z2641⟩,⟨⟨(R u65 Z434 65),Z3840,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u101 Z1985 101),Z2837⟩,⟨⟨Z657,Z3948,Z657,Z657⟩,(R u21 Z1452 21),Z2222,(R u57 Z3106 57)⟩,⟨⟨(R Z824 u76 76),(R Z4030 u20 20),(R Z824 u76 76),(R Z824 u76 76)⟩,Z1574,Z2414,Z3337⟩⟩,⟨⟨⟨Z139,Z3703,Z139,Z139⟩,⟨(R u85 Z1104 85),Z4152,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u100 Z1856 100),Z2680⟩,⟨⟨(R Z481 u42 42),Z3877,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1268 121),Z2031,Z2860⟩,⟨⟨Z698,Z3968,Z698,Z698⟩,Z1510,(R u101 Z2320 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z920,Z4050,Z920,Z920⟩,Z1598,Z2435,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z4075,Z969,Z969⟩,(R Z1653 u92 92),(R u57 Z2490 57)⟩,⟨⟨(R Z295 u69 69),Z3774,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1154,(R u101 Z1901 101),Z2768⟩,⟨⟨Z531,Z3913,Z531,Z531⟩,Z1341,(R u57 Z2083 57),Z2909⟩,⟨⟨Z772,Z3992,Z772,Z772⟩,Z1540,(R u106 Z2368 106),Z3261⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,Z4099,Z1028,Z1028⟩,(R u106 (R u100 Z1749 100) 106),Z2583⟩,⟨⟨Z376,Z3816,Z376,Z376⟩,Z1202,(R u101 Z1937 101),Z2803⟩,⟨⟨(R u44 Z572 44),(R Z3934 u76 76),(R u44 Z572 44),(R u44 Z572 44)⟩,Z1397,(R u44 Z2175 44),(R u121 Z2942 121)⟩,⟨⟨Z794,Z4015,Z794,Z794⟩,Z1559,Z2395,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1069 85),Z4137,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u100 Z1798 100),Z2645⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u101 Z1995 101),Z2841⟩,⟨⟨(R Z668 u69 69),Z3954,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1475 85),Z2276,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4035,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1583,Z2418,Z3388⟩⟩,⟨⟨⟨Z173,Z3735,Z173,Z173⟩,⟨(R u85 Z1108 85),Z4158,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R (R u100 Z1866 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,Z1282,(R u100 Z2042 100),(R Z2880 u64 64)⟩,⟨⟨Z714,Z3974,Z714,Z714⟩,Z1515,Z2332,(R Z3206 u122 122)⟩,⟨⟨Z924,Z4056,Z924,Z924⟩,Z1606,(R u44 Z2442 44),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4084,Z979,Z979⟩,(R Z1658 u92 92),Z2541⟩,⟨⟨Z331,Z3780,Z331,Z331⟩,(R u85 Z1166 85),(R u37 Z1907 37),Z2778⟩,⟨⟨Z550,(R Z3920 u76 76),Z550,Z550⟩,(R Z1365 u59 59),(R u121 (R u106 Z2100 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z779,Z4000,Z779,Z779⟩,Z1544,(R u106 Z2372 106),Z3293⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u92 92),Z4124,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u106 (R u100 Z1753 100) 106),(R Z2592 u122 122)⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,Z1213,Z1958,Z2812⟩,⟨⟨Z618,(R Z3939 u76 76),Z618,Z618⟩,(R u60 Z1404 60),(R Z2196 u59 59),(R u121 Z3036 121)⟩,⟨⟨Z806,(R Z4019 u20 20),Z806,Z806⟩,Z1563,Z2401,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1077 21),Z4142,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1808,(R u60 Z2649 60)⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,(R u101 Z1999 101),Z2851⟩,⟨⟨Z672,Z3960,Z672,Z672⟩,(R u85 Z1487 85),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4041,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,Z2425,Z3427⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3746,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u85 Z1112 85),Z4163,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z506 u76 76),Z3885,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1305,(R u100 Z2048 100),Z2886⟩,⟨⟨Z723,Z3979,Z723,Z723⟩,Z1519,Z2344,Z3211⟩,⟨⟨Z929,Z4060,Z929,Z929⟩,(R Z1629 u64 64),Z2464,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z4088,Z984,Z984⟩,(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58)⟩,⟨⟨Z344,Z3786,Z344,Z344⟩,(R u85 Z1171 85),(R u37 Z1911 37),Z2793⟩,⟨⟨Z556,(R Z3924 u76 76),Z556,Z556⟩,Z1384,(R u106 Z2152 106),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z783,Z4004,Z783,Z783⟩,Z1548,Z2379,Z3300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4128,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u106 Z1758 106),Z2607⟩,⟨⟨Z405,Z3829,Z405,Z405⟩,Z1219,(R u37 Z1969 37),Z2823⟩,⟨⟨Z647,Z3944,Z647,Z647⟩,(R u60 Z1413 60),(R Z2218 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z817,(R Z4025 u20 20),Z817,Z817⟩,Z1570,Z2409,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1081 21),Z4147,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u100 Z1847 100),Z2674⟩,⟨⟨Z465,Z3873,Z465,Z465⟩,(R u57 Z1248 57),Z2019,Z2855⟩,⟨⟨Z687,Z3964,Z687,Z687⟩,Z1501,(R u101 Z2311 101),Z3178⟩,⟨⟨Z901,Z4045,Z901,Z901⟩,Z1592,Z2431,Z3456⟩⟩,⟨⟨⟨Z261,Z3753,Z261,Z261⟩,(R u21 Z1131 21),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z517,Z3897,Z517,Z517⟩,(R Z1314 u58 58),(R u100 Z2054 100),Z2895⟩,⟨⟨Z746,Z3983,Z746,Z746⟩,Z1529,(R u106 Z2356 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z934,Z4065,Z934,Z934⟩,Z1635,Z2477,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u20 20),Z4072,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1646,(R Z2486 u108 108)⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,(R u21 Z1143 21),(R u101 Z1895 101),Z2765⟩,⟨⟨Z524,Z3905,Z524,Z524⟩,(R (R Z1338 u92 92) u122 122),Z2064,Z2906⟩,⟨⟨Z757,Z3988,Z757,Z757⟩,Z1537,Z2365,Z3258⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,Z4094,Z1021,Z1021⟩,(R u101 (R u65 Z1704 65) 101),(R Z2567 u58 58)⟩,⟨⟨Z353,Z3793,Z353,Z353⟩,Z1192,(R u101 Z1933 101),Z2798⟩,⟨⟨(R Z561 u76 76),(R Z3931 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1392 u92 92),(R (R u106 Z2168 106) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z789,Z4010,Z789,Z789⟩,Z1556,Z2391,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u85 Z1065 85),Z4134,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1787 u36 36),Z2642⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R u101 Z1986 101),Z2838⟩,⟨⟨Z660,Z3951,Z660,Z660⟩,(R u21 Z1461 21),(R u60 (R u44 Z2229 44) 60),(R u57 Z3111 57)⟩,⟨⟨(R Z825 u76 76),(R Z4032 u20 20),(R Z825 u76 76),(R Z825 u76 76)⟩,Z1579,Z2415,Z3339⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u85 Z1105 85),Z4153,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u100 Z1857 100),(R u100 Z2683 100)⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,(R u121 Z1271 121),(R Z2032 u36 36),Z2863⟩,⟨⟨Z700,Z3971,Z700,Z700⟩,Z1511,(R u101 Z2322 101),Z3200⟩,⟨⟨Z921,Z4051,Z921,Z921⟩,Z1599,(R u44 Z2436 44),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z970,Z4077,Z970,Z970⟩,(R Z1654 u92 92),Z2511⟩,⟨⟨(R Z298 u69 69),Z3775,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨Z532,Z3914,Z532,Z532⟩,Z1346,(R Z2086 u42 42),Z2910⟩,⟨⟨Z776,Z3997,Z776,Z776⟩,Z1541,Z2369,Z3262⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u92 92),Z4100,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u100 Z1750 100),(R Z2588 u122 122)⟩,⟨⟨Z377,Z3817,Z377,Z377⟩,(R Z1203 u20 20),(R u101 Z1938 101),Z2804⟩,⟨⟨(R u44 Z578 44),(R Z3935 u76 76),(R u44 Z578 44),(R u44 Z578 44)⟩,(R u60 Z1398 60),(R u44 Z2177 44),(R u121 Z2943 121)⟩,⟨⟨Z796,Z4016,Z796,Z796⟩,Z1560,Z2398,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1073 85),Z4139,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u100 Z1799 100),Z2646⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1230,(R u101 Z1996 101),Z2842⟩,⟨⟨(R Z669 u69 69),Z3956,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1478 85),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4036,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1584,Z2420,Z3395⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3739,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1109 85),Z4159,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u100 Z1867 100),(R u100 Z2692 100)⟩,⟨⟨(R u106 Z503 106),Z3882,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1288,(R u100 Z2043 100),(R Z2881 u64 64)⟩,⟨⟨Z718,Z3975,Z718,Z718⟩,Z1516,Z2333,(R Z3207 u122 122)⟩,⟨⟨Z925,Z4057,Z925,Z925⟩,Z1608,(R u44 Z2446 44),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4085,Z980,Z980⟩,Z1659,Z2542⟩,⟨⟨Z333,Z3782,Z333,Z333⟩,(R u85 Z1167 85),(R u37 Z1908 37),Z2790⟩,⟨⟨Z551,(R Z3921 u76 76),Z551,Z551⟩,(R Z1366 u59 59),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨Z780,Z4001,Z780,Z780⟩,Z1545,(R u106 Z2373 106),Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u92 92),Z4125,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u100 Z1754 100),(R Z2593 u122 122)⟩,⟨⟨Z402,Z3826,Z402,Z402⟩,Z1215,(R u37 Z1959 37),Z2813⟩,⟨⟨Z621,Z3940,Z621,Z621⟩,Z1406,Z2214,(R u121 Z3037 121)⟩,⟨⟨Z807,(R Z4020 u20 20),Z807,Z807⟩,Z1565,Z2402,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1078 21),Z4143,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1809,(R u60 Z2652 60)⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,(R u57 Z1239 57),(R u101 Z2000 101),Z2852⟩,⟨⟨Z675,Z3961,Z675,Z675⟩,(R u85 Z1488 85),Z2299,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4042,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1588,Z2426,Z3428⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3747,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1128,Z4164,Z1128,Z1128⟩,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,(R Z1310 u58 58),(R u100 Z2049 100),Z2890⟩,⟨⟨Z724,Z3980,Z724,Z724⟩,Z1520,Z2345,Z3227⟩,⟨⟨Z930,Z4061,Z930,Z930⟩,(R Z1631 u64 64),Z2465,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4089,Z985,Z985⟩,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58)⟩,⟨⟨(R Z347 u69 69),Z3787,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1180,(R u37 Z1912 37),Z2794⟩,⟨⟨Z557,(R Z3925 u76 76),Z557,Z557⟩,(R Z1388 u92 92),(R u106 Z2161 106),(R u121 Z2935 121)⟩,⟨⟨Z785,Z4006,Z785,Z785⟩,Z1550,Z2382,Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1060 85),Z4129,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1765,(R Z2615 u59 59)⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,Z1220,(R u37 Z1970 37),Z2824⟩,⟨⟨Z648,Z3945,Z648,Z648⟩,(R Z1415 u20 20),(R Z2219 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z818,(R Z4026 u20 20),Z818,Z818⟩,Z1571,Z2411,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1083 21),Z4148,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R u57 Z1251 57),Z2021,Z2856⟩,⟨⟨Z689,Z3965,Z689,Z689⟩,Z1504,(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z903,Z4046,Z903,Z903⟩,Z1595,Z2432,Z3458⟩⟩,⟨⟨⟨Z262,Z3756,Z262,Z262⟩,(R u21 Z1133 21),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z518,Z3898,Z518,Z518⟩,Z1320,(R u100 Z2055 100),Z2899⟩,⟨⟨Z747,Z3984,Z747,Z747⟩,Z1530,Z2358,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z936,Z4066,Z936,Z936⟩,Z1636,(R Z2482 u108 108),Z3540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
