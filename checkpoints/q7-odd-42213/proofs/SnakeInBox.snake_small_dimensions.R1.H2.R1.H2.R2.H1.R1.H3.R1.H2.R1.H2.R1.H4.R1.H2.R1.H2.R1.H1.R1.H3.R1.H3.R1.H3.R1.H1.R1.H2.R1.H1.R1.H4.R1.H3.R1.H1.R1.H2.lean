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
private def s2533012 : Store4 := (node (node (node (node (node (lf 155653) (lf 104465886920854) (lf 59930430971941) (lf 9663873040)) (node (lf 10403111059) (lf 9371806279240076607646) (lf 62129856946225) (lf 12215148598)) (node (lf 35736342749201) (lf 6241787981) (lf 3244301) (lf 126456722931776)) (node (lf 4094042157) (lf 104576584825608357357961242) (lf 3490135) (lf 4094042157))) (node (node (lf 2483200005) (lf 1548349) (lf 130857387475110) (lf 14362001432)) (node (lf 47832447000599) (lf 1597507) (lf 9445818463007429755056) (lf 1925283)) (node (lf 123708011454609) (lf 5302181903) (lf 3195179) (lf 1925315)) (node (lf 7449468943) (lf 14832738461) (lf 3391845) (lf 7449468943))) (node (node (lf 2617434119) (lf 1564735) (lf 1007723) (lf 10469531676)) (node (lf 84626873552489231146975240) (lf 14430101703) (lf 1711436586065559612) (lf 16107503728)) (node (lf 1368103) (lf 15101206735) (lf 3424567) (lf 126458870415456)) (node (lf 97318524493969) (lf 123710025195679) (lf 3375473) (lf 97318524493969))) (node (node (lf 112709673787525) (lf 96114251522628260181950494) (lf 62129856897071) (lf 105563719991326)) (node (lf 8117288054694580748428) (lf 127557309071496) (lf 141303419248833) (lf 12214362166)) (node (lf 8560081976655523119240) (lf 14765555860) (lf 3342661) (lf 139653412798566)) (node (lf 3691405331) (lf 6510338141) (lf 3539321) (lf 3691405331)))) (node (node (node (lf 1106053) (lf 35737953558553) (lf 13134550210374361710628) (lf 123154966773776)) (node (lf 29139004465171) (lf 11806208975238779568160) (lf 13577312605488510992432) (lf 1335363)) (node (lf 35736342732825) (lf 5167947789) (lf 3178773) (lf 12885917760)) (node (lf 7315365933) (lf 1810525) (lf 3244381) (lf 7315365933))) (node (node (lf 10000343173) (lf 68723570860061) (lf 7584161895) (lf 876568)) (node (lf 118209782145171) (lf 811075) (lf 811091) (lf 1335420)) (node (lf 303139) (lf 14966972615) (lf 3326251) (lf 1597564)) (node (lf 12819226791) (lf 53332689936415) (lf 3408231) (lf 12819226791))) (node (node (lf 10134560903) (lf 69823350956087) (lf 68727060930661) (lf 10469802012)) (node (lf 87421711769747) (lf 15503777927) (lf 1720444884832075870) (lf 548916)) (node (lf 10847144907794593103878) (lf 15101206733) (lf 3522875) (lf 15033401440)) (node (lf 106114751766697) (lf 140202833862863) (lf 3482023) (lf 106114751766697))) (node (node (lf 783713206245908614) (lf 106115691372703) (lf 69826438291503) (lf 123155906297886)) (node (lf 86441664234464075638292494) (lf 1695949) (lf 141303352131776) (lf 12214632502)) (node (lf 385069) (lf 122609976533143) (lf 3293511) (lf 1925244)) (node (lf 11363464596172608782356) (lf 6510321745) (lf 3391869) (lf 11363464596172608782356)))) (node (node (node (lf 1204359) (lf 4362543157) (lf 13208364209916567371814) (lf 286744)) (node (lf 10182728842672787832836) (lf 106115691323553) (lf 141303419363505) (lf 15033172003)) (node (lf 53330676293657) (lf 15906513101) (lf 3490079) (lf 15033172035)) (node (lf 15906349229) (lf 68725987057693) (lf 3244383) (lf 15906349229))) (node (node (lf 11074117765) (lf 68723839311917) (lf 132506789404841) (lf 17046683672)) (node (lf 118209782145159) (lf 1459208065340948484) (lf 8523849851) (lf 12215189558)) (node (lf 1351843) (lf 8781650092566125265038) (lf 3375413) (lf 14362116182)) (node (lf 1450033) (lf 69825364451359) (lf 3178857) (lf 1450033))) (node (node (lf 1122313) (lf 34638576148511) (lf 68726792429613) (lf 131951865233436)) (node (lf 981871590655615122) (lf 13356277897) (lf 140754603065566) (lf 819252)) (node (lf 127004935774343) (lf 16175079633) (lf 3375425) (lf 1925220)) (node (lf 132504104607917) (lf 122610245099679) (lf 3539315) (lf 132504104607917))) (node (node (lf 82209907429036952849072136) (lf 105015911309471) (lf 132507192058063) (lf 15771877406)) (node (lf 122606218076311) (lf 1695939) (lf 3252619) (lf 131953610063926)) (node (lf 1925293) (lf 14430027926) (lf 3244363) (lf 139654083887216)) (node (lf 11437260579666835947558) (lf 1153045214564942032) (lf 3506557) (lf 11437260579666835947558)))) (node (node (node (lf 1597587) (lf 4094124083) (lf 130857454854310) (lf 12214255640)) (node (lf 1237015) (lf 1153027620231151792) (lf 9445818464107210014896) (lf 15435874339)) (node (lf 123708011454623) (lf 6376005711) (lf 3162407) (lf 15435874371)) (node (lf 3154436111) (lf 123709890977949) (lf 3490145) (lf 3154436111))) (node (node (lf 13221798021) (lf 68723570745373) (lf 1925227) (lf 11275567132)) (node (lf 963870386419851398) (lf 13758931077) (lf 8523833403) (lf 15033761888)) (node (lf 55528894275589) (lf 62128917192781) (lf 3506485) (lf 131955757547606)) (node (lf 62126769446929) (lf 105784551419033653416149022) (lf 3342701) (lf 62126769446929))) (node (node (lf 11342585993) (lf 69823216672799) (lf 130307833036972) (lf 10940039198)) (node (lf 51131384602653) (lf 127557309087940) (lf 140203706269886) (lf 16107044916)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 3522881) (lf 15435915366)) (node (lf 8855234388183685070992) (lf 140202699579551) (lf 3424633) (lf 8855234388183685070992))) (node (node (lf 1204243) (lf 140200551833775) (lf 9372026984762365821102) (lf 1376419)) (node (lf 35736342749213) (lf 1925339) (lf 3416479) (lf 13087801408)) (node (lf 1925307) (lf 1794139) (lf 3178833) (lf 1925307)) (node (lf 104465886920854) (lf 1153045214430625952) (lf 3408255) (lf 104465886920854))))) (node (node (node (node (lf 155655) (lf 35737953558581) (lf 59930162274341) (lf 9663963152)) (node (lf 84672462880915) (lf 1581121) (lf 62129856913457) (lf 12885426211)) (node (lf 53328528793617) (lf 5436448781) (lf 3457297) (lf 12885778496)) (node (lf 7315267629) (lf 14967087323) (lf 3539287) (lf 7315267629))) (node (node (lf 4630683653) (lf 35738222026805) (lf 1908841) (lf 15033171992)) (node (lf 47832447049751) (lf 565315) (lf 1007715) (lf 16107044899)) (node (lf 864779649745649808) (lf 7449862223) (lf 3244331) (lf 16107044931)) (node (lf 91277957943850287122137102) (lf 1826911) (lf 3424613) (lf 91277957943850287122137102))) (node (node (lf 4764917767) (lf 35738356244511) (lf 1941739) (lf 13087506460)) (node (lf 1269787) (lf 15503843527) (lf 1711436585126035516) (lf 17047027838)) (node (lf 56628540203047) (lf 16174948559) (lf 3473719) (lf 15033262176)) (node (lf 132503030849705) (lf 123710025162959) (lf 3408241) (lf 132503030849705))) (node (node (lf 95118293082253) (lf 106115691405495) (lf 69826572574799) (lf 10603749406)) (node (lf 8117414157133615939732) (lf 647245) (lf 141304291786976) (lf 13087719478)) (node (lf 1044928033423917192) (lf 1761367) (lf 3162439) (lf 16107044971)) (node (lf 33538930286629) (lf 53332690051153) (lf 3187075) (lf 33538930286629)))) (node (node (node (lf 1204357) (lf 4362543159) (lf 13134568224772871192612) (lf 15771762704)) (node (lf 29139004497941) (lf 11806208975238511067168) (lf 13577312604388730732592) (lf 1597603)) (node (lf 35736342732817) (lf 7315628109) (lf 3522841) (lf 139650862661696)) (node (lf 12685025453) (lf 68725987057755) (lf 3277149) (lf 12685025453))) (node (node (lf 11074084997) (lf 35738221977645) (lf 7584161893) (lf 1925144)) (node (lf 100615985488007) (lf 1614019) (lf 811059) (lf 17046683683)) (node (lf 319523) (lf 16040714439) (lf 3457327) (lf 17046683715)) (node (lf 16040452263) (lf 69825498701855) (lf 3424615) (lf 16040452263))) (node (node (lf 13355786375) (lf 35738356146207) (lf 68727060930637) (lf 126454307012636)) (node (lf 120407194837147) (lf 127008023109831) (lf 1720444884832075838) (lf 1597492)) (node (lf 100617059377319) (lf 16174948557) (lf 3211583) (lf 139653010145376)) (node (lf 97318390276241) (lf 123710025097375) (lf 3359091) (lf 97318390276241))) (node (node (lf 927837191354310790) (lf 140200686117047) (lf 69826438094895) (lf 10604019742)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 3162371) (lf 126456051843126)) (node (lf 10994736881380318609442) (lf 14899929286) (lf 3342663) (lf 17046683755)) (node (lf 11363446580124630417428) (lf 6510321697) (lf 3416479) (lf 11363446580124630417428)))) (node (node (node (lf 1335431) (lf 3825639449) (lf 13208337187768711561254) (lf 1335320)) (node (lf 10537312403) (lf 141300197744817) (lf 141303419347177) (lf 15033720928)) (node (lf 53330676293649) (lf 15906611405) (lf 3522847) (lf 15033983072)) (node (lf 4228259887) (lf 68725718491165) (lf 3318163) (lf 4228259887))) (node (node (lf 13221601413) (lf 68723839311901) (lf 15638257833) (lf 86871887822876)) (node (lf 819742003734659206) (lf 1679557) (lf 8389615707) (lf 1376323)) (node (lf 1368227) (lf 1712209) (lf 3391797) (lf 126458199326806)) (node (lf 62126769446959) (lf 69825364418639) (lf 3211625) (lf 62126769446959))) (node (node (lf 11342520455) (lf 69823216705591) (lf 110016382146554406048989228) (lf 10469998620)) (node (lf 1286173) (lf 15638077639) (lf 140754603065534) (lf 15435874356)) (node (lf 127005875298439) (lf 15101206673) (lf 3408193) (lf 16107044964)) (node (lf 106114751733905) (lf 140202699612319) (lf 3252619) (lf 106114751733905))) (node (node (lf 7674638247921714299016) (lf 140200551866551) (lf 140203907735759) (lf 131951999451166)) (node (lf 1318945) (lf 1794255) (lf 3293443) (lf 12214829110)) (node (lf 1433763) (lf 794711) (lf 3260747) (lf 17046683772)) (node (lf 11437260579666835947542) (lf 1013431976714698912) (lf 3539325) (lf 11437260579666835947542)))) (node (node (node (lf 873787397950718084) (lf 94905178124558541550665754) (lf 1071984270166769830) (lf 12885426200)) (node (lf 30238247673875) (lf 1153027620231151776) (lf 8892402629997261095088) (lf 15436374118)) (node (lf 106113677893777) (lf 7449747535) (lf 3211559) (lf 15436636262)) (node (lf 7449468967) (lf 14832853149) (lf 3514795) (lf 7449468967))) (node (node (lf 1105927) (lf 106115557187741) (lf 893035) (lf 10469408796)) (node (lf 1677910037) (lf 1630279) (lf 68726792364093) (lf 1376356)) (node (lf 10773348923200854310916) (lf 12396716473473078771788) (lf 3522869) (lf 14362312790)) (node (lf 11216124835161333678124) (lf 105785658228184424664121374) (lf 3211631) (lf 11216124835161333678124))) (node (node (lf 24740957921293) (lf 69823216607263) (lf 1957999) (lf 11275583518)) (node (lf 51129237020685) (lf 114362498449544) (lf 141304358904033) (lf 1015860)) (node (lf 97318121824393) (lf 6107586579) (lf 3547567) (lf 15772467302)) (node (lf 3691421747) (lf 9371954918371161129118) (lf 3449251) (lf 3691421747))) (node (node (lf 5570207763) (lf 140200551833759) (lf 9372022478413690945710) (lf 426019)) (node (lf 53328528793629) (lf 1053962173398220994) (lf 3514795) (lf 117660629778496)) (node (lf 1053944579064430754) (lf 6376104027) (lf 3211601) (lf 1053944579064430754)) (node (lf 12752183462) (lf 6913040483) (lf 3441023) (lf 12752183462))))) (node (node (node (node (lf 286739) (lf 31339772813337) (lf 13134568226422340206660) (lf 9664102416)) (node (lf 1220629) (lf 35738356260913) (lf 62129722695729) (lf 12886237248)) (node (lf 53330676293663) (lf 6241755205) (lf 3522833) (lf 15772155968)) (node (lf 4094009381) (lf 14967070875) (lf 3490139) (lf 4094009381))) (node (node (lf 4630814725) (lf 68723839311931) (lf 62129454243941) (lf 819224)) (node (lf 100615985488019) (lf 581699) (lf 1007699) (lf 16107462768)) (node (lf 1008894837821505680) (lf 14027448519) (lf 3260715) (lf 16107724912)) (node (lf 11879702695) (lf 69825498701915) (lf 3457381) (lf 11879702695))) (node (node (lf 4765048839) (lf 69823350956091) (lf 1958123) (lf 117658213859356)) (node (lf 32437673631771) (lf 15503909063) (lf 2089087) (lf 12214255668)) (node (lf 56628540137479) (lf 14027448465) (lf 3506487) (lf 15772418144)) (node (lf 106114751783057) (lf 140202833862871) (lf 3441009) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 140200686117051) (lf 69826572574767) (lf 13087522846)) (node (lf 8117414157133615890572) (lf 745551) (lf 141304291786944) (lf 117659958689846)) (node (lf 1044931881915957384) (lf 6376054855) (lf 3211591) (lf 16108052592)) (node (lf 31339638464533) (lf 53332690051105) (lf 3219847) (lf 31339638464533)))) (node (node (node (lf 1335429) (lf 3825655833) (lf 1892455) (lf 10469212184)) (node (lf 29138736029701) (lf 11806208974138999439392) (lf 141303419363561) (lf 14362001443)) (node (lf 53330676293661) (lf 14027432133) (lf 3490077) (lf 14362001475)) (node (lf 15906250925) (lf 68725718605853) (lf 3342685) (lf 15906250925))) (node (node (lf 13221568645) (lf 35738221977629) (lf 1621357445551800420) (lf 16107044888)) (node (lf 118208171532423) (lf 1630403) (lf 1666398938913718322) (lf 17046986878)) (node (lf 417827) (lf 16040845519) (lf 3309873) (lf 17047249022)) (node (lf 16040583343) (lf 69825364451415) (lf 3457383) (lf 16040583343))) (node (node (lf 11208417415) (lf 69823350956079) (lf 68727060930605) (lf 10469859356)) (node (lf 120407060603027) (lf 127008023044231) (lf 1720444884831944766) (lf 14362001460)) (node (lf 100616656707719) (lf 14027432081) (lf 3277119) (lf 15435874404)) (node (lf 132503030833321) (lf 140202833862815) (lf 3391859) (lf 132503030833321))) (node (node (lf 82209907429028706310520840) (lf 140200686117039) (lf 110620845065368920025317422) (lf 126454441230366)) (node (lf 88521357615255) (lf 1794253) (lf 3187075) (lf 12214689846)) (node (lf 1433773) (lf 122060220711062) (lf 3162443) (lf 17047576702)) (node (lf 11363464596172608667668) (lf 12986944728738600452128) (lf 3441021) (lf 11363464596172608667668)))) (node (node (node (lf 1597575) (lf 4362543129) (lf 13208364209916567142438) (lf 1376280)) (node (lf 10537312389) (lf 106115557105825) (lf 141303419314353) (lf 819235)) (node (lf 106113677910173) (lf 8707854109071898083468) (lf 3178789) (lf 819267)) (node (lf 7449485359) (lf 12839366271999406604316) (lf 3342687) (lf 7449485359))) (node (node (lf 11074183301) (lf 68723570810925) (lf 16175145129) (lf 10469269532)) (node (lf 963857191810515078) (lf 13758931077) (lf 8389615675) (lf 1597608)) (node (lf 1351717) (lf 62128917192783) (lf 3424565) (lf 14362173526)) (node (lf 62125695688721) (lf 69825364418591) (lf 3260777) (lf 62125695688721))) (node (node (lf 9731907717) (lf 69823216705567) (lf 132507057627309) (lf 139648446742556)) (node (lf 18143888236565) (lf 14027382921) (lf 140754602934462) (lf 876596)) (node (lf 6715398561535624495238) (lf 132506252353681) (lf 3440961) (lf 1015908)) (node (lf 132504104607913) (lf 140202699579599) (lf 3375481) (lf 132504104607913))) (node (node (lf 7674638256168252850316) (lf 140200551866527) (lf 140203773452495) (lf 10604216350)) (node (lf 18144022470681) (lf 1925327) (lf 3326211) (lf 139650191573046)) (node (lf 1532079) (lf 712729) (lf 3293515) (lf 1532079)) (node (lf 11437233557518980268054) (lf 1153045214564941984) (lf 3359103) (lf 11437233557518980268054)))) (node (node (node (lf 1089541) (lf 12819341499) (lf 127558852591782) (lf 548888)) (node (lf 30238650343447) (lf 1153027620231053472) (lf 9445818464107209818288) (lf 1925155)) (node (lf 123705863938193) (lf 6375989319) (lf 3227943) (lf 1925187)) (node (lf 4228243471) (lf 15101305037) (lf 3195235) (lf 4228243471))) (node (node (lf 2617319431) (lf 106115557073053) (lf 909419) (lf 100066027552796)) (node (lf 2214797335) (lf 56630687948871) (lf 1711436586065690716) (lf 15436415078)) (node (lf 95119098552453) (lf 12396644407632502292496) (lf 3359031) (lf 139652339056726)) (node (lf 11216124826914795126800) (lf 123710025195735) (lf 3285391) (lf 11216124826914795126800))) (node (node (lf 42333143965709) (lf 96111964126363120197550110) (lf 69826572574823) (lf 10603626526)) (node (lf 85837127663781805736280084) (lf 127556637982856) (lf 141304358904001) (lf 17046683700)) (node (lf 792726454291169416) (lf 12470404365078690807826) (lf 3178821) (lf 131956831289446)) (node (lf 3959857203) (lf 9371950412022486253726) (lf 3473785) (lf 3959857203))) (node (node (lf 82814444134824463330082835) (lf 140200551768223) (lf 1974385) (lf 1335348)) (node (lf 18144022437905) (lf 1679437) (lf 3547567) (lf 123158187999296)) (node (lf 1417261) (lf 6241869907) (lf 3227987) (lf 1417261)) (node (lf 12752183446) (lf 106993846205060452603936802) (lf 3473791) (lf 12752183446))))) (node (node (node (node (lf 9518817198302440767492) (lf 3825655861) (lf 13134568226422340206628) (lf 117657408552976)) (node (lf 29138736029715) (lf 11806208975238779568176) (lf 13577312605488510992464) (lf 1597475)) (node (lf 18143888220177) (lf 7315497029) (lf 3522835) (lf 131954281152576)) (node (lf 7315234853) (lf 122060556427418) (lf 3178845) (lf 7315234853))) (node (node (lf 9463472261) (lf 68723570860085) (lf 7047274597) (lf 15435874328)) (node (lf 118208171532435) (lf 680003) (lf 1007667) (lf 1015843)) (node (lf 1335331) (lf 16040730831) (lf 3309867) (lf 1015875)) (node (lf 16040468655) (lf 69825498701903) (lf 3359079) (lf 16040468655))) (node (node (lf 9597689991) (lf 35738356211743) (lf 1941613) (lf 123155772080156)) (node (lf 50029859676187) (lf 14430036103) (lf 69826438225983) (lf 12885426228)) (node (lf 10846928735012479320070) (lf 132506252353743) (lf 3522871) (lf 131956428636256)) (node (lf 132504104607919) (lf 123710025162911) (lf 3457393) (lf 132504104607919))) (node (node (lf 17043571204103) (lf 106115691372719) (lf 69826438291535) (lf 117658348077086)) (node (lf 1302559) (lf 12175328519692063703106) (lf 141304291655872) (lf 123157516910646)) (node (lf 1044931881915941000) (lf 12617996332616565440534) (lf 3227975) (lf 1015915)) (node (lf 11363464596172608782372) (lf 6510338081) (lf 3375485) (lf 11363464596172608782372)))) (node (node (node (lf 1597573) (lf 35737953542169) (lf 13208364209916567371846) (lf 10603446296)) (node (lf 29139004465157) (lf 106115691421873) (lf 141303419363537) (lf 14362632278)) (node (lf 35736342700049) (lf 14832771277) (lf 3522845) (lf 14362894422)) (node (lf 15906218149) (lf 68725987057741) (lf 3211615) (lf 15906218149))) (node (node (lf 10000375941) (lf 68723839311925) (lf 16175145191) (lf 1015832)) (node (lf 118209782210711) (lf 1613893) (lf 25233784888) (lf 1376308)) (node (lf 811043) (lf 16040714383) (lf 3326257) (lf 123159664394326)) (node (lf 16040452239) (lf 52232909938719) (lf 3539303) (lf 16040452239))) (node (node (lf 13355901063) (lf 69823350956063) (lf 68726792429645) (lf 15771861020)) (node (lf 837756402579759250) (lf 8486466157489704943750) (lf 1720444884026638398) (lf 15033172020)) (node (lf 127005875314855) (lf 132506252353741) (lf 3350935) (lf 876644)) (node (lf 106114751766673) (lf 140202699612375) (lf 3506547) (lf 106114751766673))) (node (node (lf 82209907429036952849072140) (lf 140200686117023) (lf 140203907735783) (lf 10604077086)) (node (lf 105014032031895) (lf 1925325) (lf 3227907) (lf 15772074038)) (node (lf 1532077) (lf 14899929238) (lf 3195211) (lf 16107143280)) (node (lf 1499191) (lf 141302345490653) (lf 3473789) (lf 1499191)))) (node (node (node (lf 1335443) (lf 4228358203) (lf 130857454854342) (lf 426008)) (node (lf 85771907383428) (lf 869299194305052832) (lf 9445818464107210014928) (lf 1335396)) (node (lf 123705863954589) (lf 5436465223) (lf 3227941) (lf 1597540)) (node (lf 4228243495) (lf 15101305051) (lf 3408225) (lf 4228243495))) (node (node (lf 13221666949) (lf 68723570810909) (lf 131957033582760) (lf 10940022812)) (node (lf 963870386419851410) (lf 1613957) (lf 8523833435) (lf 14362673238)) (node (lf 55528894341157) (lf 62127843434513) (lf 3473717) (lf 15772336214)) (node (lf 62126769446957) (lf 69825364353055) (lf 3309933) (lf 62126769446957))) (node (node (lf 11342520453) (lf 69823216672815) (lf 131957302050988) (lf 10603487262)) (node (lf 51129505521685) (lf 14027366537) (lf 1153061708313116862) (lf 1925172)) (node (lf 8486285992611741450374) (lf 6107619411) (lf 3473729) (lf 17046683748)) (node (lf 132503030800529) (lf 122609976598687) (lf 3408249) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 105015642808479) (lf 8855513644349823500462) (lf 139648580960286)) (node (lf 18144022470673) (lf 1794243) (lf 3350935) (lf 12885450816)) (node (lf 1925295) (lf 794649) (lf 3342667) (lf 1925295)) (node (lf 105015642742935) (lf 1153045214564843680) (lf 3383707) (lf 105015642742935)))) (node (node (node (lf 4630585349) (lf 12685107355) (lf 1071984270166769830) (lf 1597464)) (node (lf 30238247673863) (lf 1153027620096835744) (lf 9445818464106941382832) (lf 1335403)) (node (lf 123708011454621) (lf 7449731143) (lf 3162411) (lf 1597547)) (node (lf 7449600047) (lf 15101304989) (lf 3342691) (lf 7449600047))) (node (node (lf 4764803079) (lf 105565801365676) (lf 876643) (lf 105563585773596)) (node (lf 2214797333) (lf 12027664488512300269574) (lf 1711436586065690684) (lf 1925288)) (node (lf 94569074278532) (lf 12396716465226540220432) (lf 3408183) (lf 15033204832)) (node (lf 106114751783081) (lf 140202833862875) (lf 3342703) (lf 106114751783081))) (node (node (lf 9887797121271134789636) (lf 96114251527134608856825886) (lf 62129856897103) (lf 100066161770526)) (node (lf 85837127663781805736230924) (lf 127557309087880) (lf 141304358772929) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 1613973) (lf 3293509) (lf 15436054630)) (node (lf 3557187603) (lf 1843297) (lf 3506553) (lf 3557187603))) (node (node (lf 10134659219) (lf 9371810785588751483038) (lf 62129856946281) (lf 12214255651)) (node (lf 35736342749209) (lf 5436448837) (lf 3383707) (lf 12885721152)) (node (lf 3288703013) (lf 6376087635) (lf 3277139) (lf 3288703013)) (node (lf 12282282134) (lf 59930430972003) (lf 3539327) (lf 12282282134))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd607c82470511 0x9643bbc4b10999 0x994136817a8ef3 0x9b625284cc84cb) (w 0x16823bdc4df07f1 0xf541b545a18bd6 0x104c25581f48efb 0x14f62fb853c8eff)) (q (w 0x17a23c0c3ab0ef1 0x1e162cb87838bd6 0x13ac27685150275 0x11742654515800e) (w 0x1e260ed81f28f0f 0x17dc2fa478b8146 0xdb23c7c5e70f1b 0x170a3c8c3c30582))) (q (q (w 0x1e4e24384bd0f06 0x103a3cac08b03d1 0x17dc2ea479787f6 0x17ac2a947998bea) (w 0x1e762f2856e8f37 0x12b23cfc35107e1 0x14d227fc4ff0b96 0x14f429845358bb6)) (q (w 0x1e8610381ea8b97 0x1854162814f0839 0x1e8e30c86270c42 0x14ca2ccc59b0b31) (w 0x16641f647a58f36 0x185421987a28f4f 0xb141b847a38c4e 0x1eae25884c88f53)))) (q (q (q (w 0xdb23d6c4b10995 0x92426647af858e 0x1ece1e287ae8f63 0x1cfa3dac5f70aa1) (w 0x17dc2f347b7884e 0x1eee29e85508f73 0x7c23dec1c902f5 0xd820ccc19d0332)) (q (w 0xd441fc419d8566 0x1e860ed87a08f7f 0x169c3e0c5f70b81 0x13ee27d850c8f87) (w 0xb9c29385930ae9 0xb1c00d450d82d6 0x5ac27b85288f8b 0x14cc2f585d68a53))) (q (q (w 0xb7418682de8f8f 0x1f2e2f585328f93 0xd823e6c2c706e1 0x1f3e15983a10126) (w 0x18b43e8c42b0c49 0x1f560a581f88fa7 0x17d23ebc27302f5 0x1f6614587b58f6a)) (q (w 0x1f12205c40b0c49 0x4cc0b147c5855a 0x176c2ec47db8262 0x12bc2aac5550fbb) (w 0x1eba145c28b0fbf 0x17dc2d347e1877a 0x149e293816a8bef 0x132c2fac7c10be9))))) (q (q (q (q (w 0x10cc0a881648f83 0x1f96195847a8fc7 0x7fa3f3c4e1093d 0x3341c347e9829e) (w 0x7cc27c853e8fd7 0x1e8410381db0a66 0x1964332801a8fdb 0x4cc0ff86808ccb)) (q (w 0x1fc63dd82888fdf 0x17b229ac5350bd9 0x14d426047f38bb6 0x1fde1c884c08feb) (w 0x7c23fcc3a10339 0x154414447fb8492 0x9243f881f08ffb 0x1e6e3cd85e88fff))) (q (q (w 0x13f42c148018512 0x183a2c1c54706ce 0x1e742dd4803820a 0x1502402c46d05ce) (w 0x13ba2a0c5fb0bb6 0x201e00385230ba6 0x202627c85e90981 0x101a405c1db03cd)) (q (w 0x76c0f8480d8946 0x13d627b84f4901f 0x12f227bc59b0b01 0x12c426045818962) (w 0x204e22487389023 0xa2240ac8010981 0x205e0f487a58f4a 0x116424f818d092d)))) (q (q (q (w 0x1e6c25f4819892e 0x2076117828d1037 0x142a40fc481097d 0x13bc003450b89fa) (w 0x69414c44ef89e2 0xc1c25e41a98352 0x151e27e854689e3 0x14ea104c2090ff5)) (q (w 0x201c0b544fd89fa 0x148e291816a8a77 0x1362403c4ab03e1 0x128c20248218482) (w 0x15c62b882e69047 0x171a3cdc79b0985 0x32c1c345c78b92 0x129c266482587a6))) (q (q (w 0x13b42758006904f 0x13b613584d289d7 0x38a1e9c3d309b1 0x18c03a48298192) (w 0x7a425384c080eb 0x13e429985e91057 0x24c064808289f3 0x17c429c882a8193)) (q (w 0x14e63d281e68a67 0x12fa2f4c4490979 0x163a415c44d046a 0x8fa3cec2e70f3a) (w 0x17d4244421f843e 0xf1c1f9423f8992 0xed412784cc905b 0x127c1888498905f)))))) (q (q (q (q (q (w 0x1f063e084889063 0x1432419c45d0991 0x17ea41ac0c5018e 0x5bc13f48378bb6) (w 0x2405a483982da 0x62c0ec483b8016 0x62e14e829b034e 0x69e25f87f30b45)) (q (w 0xdaa41ec3c306d5 0x2a41b8483f877a 0x9ac1e284d49083 0x8ec11e817a9087) (w 0x169e3dc85a6908b 0xfec2248411097e 0x211e19584788f73 0x212623384690a19))) (q (q (w 0x16ac24485db0b89 0x11743dc45c58822 0x11242e247b98962 0x1de22e2c3fb08ba) (w 0x99c422484b876a 0x103a426c29d053e 0xd241fc484f8946 0x168e2ed85a290a3)) (q (w 0x16aa429c0c701b9 0x17242d64837906e 0x21561e383f68b5b 0x215e1a383c307ed) (w 0x169242cc449097d 0x7440bd45a58b92 0xa6c14f826304ce 0x17663f985d890b7)))) (q (q (q (w 0xaec20947f38982 0x98c0bd485d87f6 0x218613581fa90bf 0x1a421c4df1085) (w 0x16c41a44f589ea 0x16e07b80dd01be 0x7ea3ebc2790fad 0xfec20848638356)) (q (w 0x219e1e2836e90cb 0x1562434c45d0911 0xfec20945598ab6 0xd4421782de90d7) (w 0x2e400880b690db 0x2e62ed85aa816f 0xdc2289c55b0a25 0xb2443645ab8576))) (q (q (w 0x20be258882e8bb7 0x7cc436c24109a9 0x9d426a486f894e 0xed43bb487182f6) (w 0x11ee222847a90e7 0x11da167c2ad059d 0x4cc0aa4477888a 0x566099815882ab)) (q (w 0x11e20abc13302ad 0x110c22b4479888a 0x1166221845888af 0x1f9209fc131027d) (w 0x111442347e5888a 0x114e21d8452908f 0x5220a3c12b028d 0xa9c1ae41498256))))) (q (q (q (q (w 0xafe15282be86bb 0x11b2158c2a30561 0x10fc1fe446d887a 0x4ee094813a87fb) (w 0x171221fc0530fc5 0x10943dc45c5884a 0x1f8e21e88488f73 0x1a28ac1290a29)) (q (w 0x141c03e400789e6 0x13ce28f816a80fb 0x5aa283c52102d5 0x14ac0d1416b8a4a) (w 0x86e2a4821a8347 0xb9a28fc56d05cd 0x15cc17345218ade 0x14ae2ba82e68a4b))) (q (q (w 0xd72173c57705cd 0x15fc1ae45498afa 0xe062c2838086bb 0xff22b6c59f07f9) (w 0x173425643fd8b3a 0x15ce2e884ac8adf 0x15ba256c5cf0959 0x1724281456f8bd6)) (q (w 0x68e2e481a28a07 0xe02288c59b0a21 0x156c28743818b36 0x14162ad85048a1f) (w 0x86a03ec55b00f9 0x178c28c421b8ab6 0x156e2f185628a33 0x147a279c5e309e5)))) (q (q (q (w 0x1794283451f8bc6 0x14862f285208a0f 0x145a1fec5e507f9 0x174c28e45178ba6) (w 0x158e2e985668a3b 0x16d22a4c5d30a91 0x16f40b545678b7a 0x14962de852482d7)) (q (w 0x15a22afc5930abd 0x164c00345698b26 0x14ae2c9852a800f 0x6a297c54f0a5d) (w 0xbc400d454f8e42 0xaae155801a85e3 0x6a2bac6870035 0xa8400d45778e3e))) (q (q (w 0xab6156801a8543 0x6a175c2eb0035 0x1ad400d42f785ee 0x15fe38b801a8afb) (w 0x6a2c2c6f90035 0x1cb400d45938e52 0x1676392801a8b37 0x6a2cfc70f0035)) (q (w 0x1c6c00d45b58dc6 0x172630f801a8b7b 0x6a2e6c7130035 0x190c00d45cf8d96) (w 0x6600c82fa8037 0xbea2e8c68b05f5 0x5417d400f801e 0xbee35085d0802b))))))) (q (q (q (q (q (q (w 0x15d22a7c6a10a9d 0x1a7c2bb4127824e 0xa8634482a08aeb 0xff22b6c12f0ad9) (w 0x19e42be43fd825e 0x15f634b857e8aef 0x164a2bfc6850b09 0x1ab42cd45858d52)) (q (w 0x166e352859c8b27 0x16d22cec68f0b3d 0x1a6c2de459f8d02 0x16f630985c88b6b) (w 0x173a2e4c6930b99 0x18dc00d45cd8cfa 0x173e3ef828c8037 0x194a2e8c24f0515))) (q (q (w 0x14ea2e9c22d045e 0x7ca29dc1df03ba 0x212c10385ff0a8e 0x178e05181db04b2) (w 0x17961df83c90029 0x17ae12c82070f15 0x76c25787c703d1 0x1f5c0fe461f840e)) (q (w 0x12bc2aa82888c87 0x1262340c24f0aab 0x1b4a24cc43108de 0xa2a343c6d908ba) (w 0x1f7c3ba428b8372 0x10ac368468b8416 0x10ac3b8468f8db2 0x10ac3ae46a18eae)))) (q (q (q (w 0x8cc31d46b5884e 0x53c20c46cb845e 0x7140e7885e8dc7 0x132a0e7c29f0536) (w 0x157415846f988b6 0x1c4e04d84ee8e1f 0x78604d81e103e5 0x133a38bc0af06dd)) (q (w 0x1df2267c2590756 0x1174207471b8582 0x1332390c3fb0e3f 0x101c34a472584aa) (w 0x1c4a394c129025e 0xb14325409f813e 0x1cb605687ae8e27 0x1c9c3bec4490809))) (q (q (w 0x1e2e15182a90e2a 0x10ec22084bf0ecd 0x1f1e25888588f5f 0x85c12f816b0a99) (w 0x212605687cc84bf 0x8a442fc4b50981 0x64c0ca84ca90eb 0xcfc28f857890ef)) (q (w 0x21e6162836a867f 0x8c15884f50ac1 0x10c20940238546 0x21ee2d285dc8087) (w 0x127a021c0410085 0xfec202487d88de 0xa66135829890ff 0x220612284b90999))))) (q (q (q (q (w 0x10a441c2c5082d 0x914144488587f6 0x208e41184be910f 0x3c00c80150af9) (w 0x222e25c84ca9113 0xab2446c09d03e9 0x16dc229488f8032 0x16fc236452b8a56)) (q (w 0x224613284d28b6f 0x1672443c225110d 0x1cdc00c800f002a 0x225603580729127) (w 0xdc2130c54d04c1 0xb6a2a6c2c70162 0x143244bc34b0566 0x74444848819102))) (q (q (w 0x1e34266489189ba 0x226e12981f29133 0x2244217846f1061 0xb7a44ec4dd08de) (w 0x2286217889f858a 0x924400c8011021 0x229613e84d49147 0x20561c882331029)) (q (w 0x15c240dc81b0511 0x107a1d2c3a7074a 0x198a453c4710586 0x1db2454c72b07b2) (w 0x223a455c44509a2 0x166a447c2c1058e 0x22b63b28019002a 0x22be2a8853d03e5)))) (q (q (q (w 0xa32458c2b505c1 0x1e6e118844d0f36 0x22ce16083d706d5 0xb616f802d05b1) (w 0xb6a45ac1ad08ed 0x11cc40c48b78092 0x27412381f29173 0x22f602282be9177)) (q (w 0x27c45fc14503e9 0x23062938523000e 0xc6e18d8317081d 0x12fa461c3cf06d5) (w 0x15bc2fc48c5845e 0x1174258823e918f 0xca619482ce847f 0x1f0622484b10f81))) (q (q (w 0x2242464c4491045 0x1e141f6489188de 0x232611788c88f0b 0x1ddc25888090bf1) (w 0x37a404c391046e 0x6b443143098612 0x232e026815690c7 0x121a3bec3fb0ef9)) (q (w 0x17d622e88330bea 0x23360fc81a502ad 0x132a467c3510941 0x84c30a4837906e) (w 0x109420346af8d5e 0xd441fb48d187f6 0x207e40f84ca91a7 0x235604a82b706c1)))))) (q (q (q (q (q (w 0x21bc137809d0cc5 0x235e258872b09aa 0x187246cc3770e21 0x21ec20248db86ee) (w 0xa8c21588dd895e 0x1ff246fc4490552 0x1cac258824909fe 0xfcc1f880f309b6)) (q (w 0x8bc0ed82a9054e 0x238623784d08ffb 0x238e1e1834107e5 0x239623983c909ad) (w 0xa8600c800f0541 0x15bc473c5d7095d 0x237c39148e98962 0x3c405948eb89c2))) (q (q (w 0x1c6443c87a90102 0xf1446c48ed884e 0x1c8c39584dd11ae 0x1c34393878b0962) (w 0x16842f0854706ea 0x83425785d70ade 0x1c3447682a70552 0x1b840ed861d06ea)) (q (w 0x57a3c5c7150d92 0x13640a08491091a 0x26407781f510de 0x4d439588a906de) (w 0x79c25886b30cc6 0x151c27e856f1176 0x23b425785e10bae 0xa9c36481db045e)))) (q (q (q (w 0x1c8c1ba870d0552 0x1e2c37b871511be 0x1c9c370861d041a 0x1ace2ea84ae891b) (w 0xdd4386478b8bee 0x22a6160837090df 0x76c04e820503e5 0x22be45782889177)) (q (w 0x1ec246bc45b081d 0x2841b347b18962 0x22ea1b3c2a7054a 0xf1c33188ed84b2) (w 0x13dc2a383670e1a 0xa9c0ed84ad0ae6 0xd9e1d184b10552 0x13e1b5804f06dd))) (q (q (w 0x1352256c5110a89 0x7a227bc4d1116a 0xdd430e4511845a 0xe141e380d08a8b) (w 0x3ac25681f2916b 0x8bc3f888ba81d7 0x198c12380ff0d92 0x1fc61e3872c895b)) (q (w 0xdd4386820b095a 0x236c38887270c3a 0x7a2256c6e1091a 0xd242f248ef83b6) (w 0x179626f877b07ea 0x4405b88b5009d 0x1dee24688db0e22 0x1dec078872d10dd))))) (q (q (q (q (w 0x21ba078c48d0c3a 0x22d4396477b8fc2 0x1dec06883750e1a 0x1c4430e801101e2) (w 0x21ba068c48d11b6 0xd9c36440f18fe2 0xb1c3d9836d0e56 0x1dee30e83750e1a)) (q (w 0x1cac1b3834907e5 0x238c2f286c9002a 0x1c9c08f871d073e 0xd9c1c2804e86cf) (w 0x3443bd861d016e 0x1c4439384ad0dee 0x3c424686e111b6 0x123446d87110c3a))) (q (q (w 0x34607f8288816f 0x3c638e80150541 0x21e4150c5450e19 0x1c64238881907de) (w 0xf2c1f94367884e 0x1236124828687df 0x1c52256c7cb03d1 0x1796393820711be)) (q (w 0x3c438e83670e29 0xd9e211839d072e 0x1dee15482a711d1 0x11cc15083c309a1) (w 0xd9c3bd872b09b6 0x1c9c07885e50e46 0x81c0ed8397073a 0xe5c1a080f08543)))) (q (q (q (w 0xdaa150c2a1061e 0xdd438683678582 0x160c2f544738c3a 0x198c395870d0146) (w 0xe8c1e583c90786 0x1b2415382a508e6 0x12c446387788147 0x1cac39382a9054e)) (q (w 0x1c341e383c50cc6 0x1b240ed83a30a8a 0x23ac37b44738dc2 0x1c8c1a787fd07e2) (w 0x3c438a820711be 0xa840518473070e 0x1c9c05b86e10d92 0x2de162841e8147))) (q (q (w 0x79a078c24903e5 0x2640f942a1845e 0x28e05188d888e7 0x18722a2c2c305bd) (w 0x90410040a38146 0x17961a882e08b07 0x104a2f5c39d0339 0x21ec25746638282)) (q (w 0x1c9e17683da8dc3 0x1c7a3bdc3c509a1 0x20a152c2a9054a 0x15416d40cd819a) (w 0xba41a388b880ab 0x6fc3de434789b6 0xcac02582ce8e3f 0xb9a3d9c2d905c2)))))))) (q (q (q (q (q (q (q (w 0x107a3dec30b06f6 0x95c286441f88de 0x66c0a347e184a6 0x200a3fec40f0826) (w 0x642de48038222 0x21be315800f002a 0x22d61a083490029 0x22b63b2800f1159)) (q (w 0x9e018802702b9 0xc601a802902b9 0x1fda29dc53b03d1 0x130a3fbc4b1046e) (w 0x1f2c11a81e7030e 0x4b415048b98f06 0x8bc3d282a18252 0x2bc32b47a58cf6))) (q (q (w 0x23661ba8610918f 0x236e11980f90aa9 0xa2246fc3770c21 0x14f435948e981f2) (w 0x5400c81268d67 0x82c3fd4127801e 0x1a523fdc12d0256 0x150426548eb884e)) (q (w 0x12bc43d872891e3 0x1124394487b8892 0x1ca634a842b0d2a 0x23ce351842b0d29) (w 0xa8633d82110541 0x59a47ac2130c21 0x1a7409348f7827a 0x195c1aa8854824f)))) (q (q (q (w 0x3cc08580f90c06 0x1a3433d822d0512 0x21b43d2460391b2 0x1a341e288d301e6) (w 0x1a9c33d821111b2 0x12ba34ec8df0d22 0x175c33d821111d6 0x21b635382a10f96)) (q (w 0x180c12788c70f51 0xdf42a48589072a 0x12fc27f867f0616 0x4b425887fb1022) (w 0x2364346812f000a 0x14f433d822f0422 0x17cc3e585530a62 0x1a4435382a109fa))) (q (q (w 0x16436869911be 0x16002869d0d55 0x4be1ce8397024d 0xfe41de834f024d) (w 0x2364346885707ea 0x23643468857025e 0x125a093c8df0d22 0x12fc211845b088e)) (q (w 0x1aac25884af0992 0x236434683a3078a 0x175c298878d06a2 0x79c27e85f30f96) (w 0x49c08f8635046e 0x1434188df0d22 0x4b433d81290d4e 0xfc41b3812e800b))))) (q (q (q (q (w 0x237c3488351000a 0x19ec47a88d90d1a 0x175c2d08728800b 0x49e00286a30d4e) (w 0x12ba094c3c506d5 0x1435186950856 0x1633d88f5024e 0x1a9c351887b0d29)) (q (w 0xddc34884e111e6 0x184433d8213000a 0xf1c1278656824f 0xe8c35384e70eee) (w 0x1314002878d06de 0x4be46c868d0d06 0xd3e29882a10d4d 0x93c07f87a50d4d))) (q (q (w 0x82433f80af0cae 0x18441a7853d025e 0x2364346812d0256 0x19ec09386830422) (w 0x14dc2d28728824f 0x1a9c35186830542 0xddc34884db09be 0x184409386ab000a)) (q (w 0x49e154856c800b 0x21aa095c2a907f9 0x109c432412d884e 0x82621d87bc825f) (w 0xd1a150c4250e41 0x43440a434785ea 0x6de0db879a869f 0xdc21bec2ef1139)))) (q (q (q (w 0x4e40f543fd80fe 0x64c403841089cf 0x1d44444456d832a 0xe7c08f83f88b13) (w 0xeea301c4e106a2 0x21621ddc5210b1e 0xdfc1ae458f901a 0x18d63cc84ae8c23)) (q (w 0x19ee10386578ef2 0x15233fc2c5107d 0xeb42644055856e 0x1441a43ad896e) (w 0x16e002805a8d07 0x13aa346c0050fc5 0x1427a44eb800a 0x13be00284ee89eb))) (q (q (w 0x149a003c005000d 0x142944527800a 0x148e00285228a53 0x141a279c00509e5) (w 0x140b54507800a 0x1a46002888082d7 0x8a286c0050a19 0x1412f4023800a)) (q (w 0x27e002809e84bf 0x1f8234ac0051181 0x1429d4699800a 0x34612780d0800b) (w 0x93c1d587770c5d 0x844144453b86ee 0x1a8e00385268d3b 0x14ec2ff85590d39)))))) (q (q (q (q (q (w 0x51a29dc105049e 0x17220a3c5230a3a 0x1d1400c800f002a 0x95c478880e8d3b) (w 0xdba353c14308d2 0x15c2de46ab8152 0x10fe219843f02ca 0x1c860b2802b02bd)) (q (w 0x161e28f85870729 0x79c0f480210a29 0x132418c84868a2b 0x171c2ea878d08c6) (w 0x1f5c26c43198bba 0x7cc3dd877488c7 0xa416d4729848e 0x1e6615b83610eeb))) (q (q (w 0x76c10280a103e5 0x1d940ea86be8143 0x125a3d2c42b0f37 0x1eee221844506a2) (w 0x151c0f980990f51 0x81c0ed84af0bc2 0x9a41ed88788f7b 0xf6e17c82f504d6)) (q (w 0x224c1ed87bd0ddd 0xbd434e824106e6 0xa021edc2f905de 0x2641b78867078e) (w 0x12bc2f0854703e6 0x5dc377820703b6 0x18aa0bcc24102f2 0xe8c3bb42818426)))) (q (q (q (w 0x12bc2ea878d10f2 0x5e4135876d0502 0x8dc32741798482 0xe241cf87830982) (w 0x12c443983f50bf2 0x9a43b6867107ba 0x90417c82f504d6 0x28431542818e6e)) (q (w 0x81c25785e10a8e 0x5e439b82810dde 0x1da414883db0482 0x1e943a840a18526) (w 0xdd439b40a18142 0x28605086d682f3 0xa060ed86b303e5 0x1e1a1edc4290f35))) (q (q (w 0x22ec36b47a58962 0x19c413586ef0482 0xbd417c886f04de 0x1bbc10686b305de) (w 0xbd417c886f04d6 0x1e6a359c42305de 0x2843ad82410f4a 0x1b5a359c6b30eda)) (q (w 0x1f74257879b8426 0xbe443786b30bf6 0x1da421182ef05ea 0x1ef622e87c08d67) (w 0x1ef43b683c51155 0x224c3dd87650b12 0xf6c1bb83750e8a 0x9040d886b30ed2))))) (q (q (q (q (w 0x21bc050875b0526 0x28617782f505f2 0xa4e25887f3095d 0x1ace34e83770c55) (w 0x7f23ddc44d0a19 0x1aca3dec1fb1196 0xbbc17c82f509be 0x28622280a109a6)) (q (w 0x1d42359c3770d39 0x171c43487c18892 0x1e6c31547e18bba 0x1db41ed87e1095e) (w 0x1afc0ea87650142 0x153a050c7690362 0x5541a980a900aa 0x10cc217804d03b2))) (q (q (w 0x1ea416288830842 0xdd41bb88930e8a 0xbbc0bb844502e2 0x1d6c02ac2f905ea) (w 0xbd4177886f0142 0xd642b740a185f2 0x15602a862a82ab 0x1db433880ff0ba1)) (q (w 0x1c140d883c5078e 0x111437141718142 0x1e3441381f083b3 0x7c62f085d50a8e) (w 0x1362177c22f0ed1 0x136217cc76d07b2 0x12321acc445078a 0xbe433843db8416)))) (q (q (q (w 0x111412082470492 0x6140c4840685f3 0x28417c87048313 0x12361ba862a85f3) (w 0x109c3a845d18e6e 0x19c40b887168dc7 0x1bbc1bb80ff0e8a 0x156414382f90c56)) (q (w 0x1b8c25785cf0bc2 0x1543ad81b105de 0x28438286d70422 0x11143bd40558ba2) (w 0xafc27a856a8143 0xbbe1e684d882e3 0x12fa17cc4610a19 0xa143c344618962))) (q (q (w 0x17042fe88590912 0x16a42fb85ad0f06 0xa16258845d0892 0x79a371c3770e89) (w 0x119c264477b83ba 0xe7c41643a7874e 0x126c1a886e28f0f 0x1542218445086a)) (q (w 0x32605280c88887 0x18ac3b284430d7d 0xbbe13d82ee8887 0x1b8e259837b0979) (w 0x1d9625a8227097d 0x1f863ad843303b1 0x108c21481d90eb5 0x14320ecc6bf0886))))))) (q (q (q (q (q (q (w 0x111417741818302 0x1f8e258883285df 0x17543c688330fc1 0x1db4258879b095e) (w 0x1afc315824106b2 0x1cdc22187690e8a 0x1dda3f0c1d9091a 0x1cc30547f38c6a)) (q (w 0x1c8402b828b05a6 0x7dc2a780ff004e 0x1aac382867100d6 0x210c177886706d6) (w 0x1fcc3b683c506b2 0x7643f0879b0a9a 0x18ac02a82f502ee 0x110c3b487450d7e))) (q (q (w 0x1f8a013c48d0e6e 0x21e43ad84290c6a 0x1db412c8671078e 0x1da43a2824106b2) (w 0x83424687370886 0x15601386ef0c56 0x2640f981db0dad 0x220c3ad417786de)) (q (w 0x76622284230852 0x1db42a383c502ed 0x76425787f30bc2 0x9c377820d00aa) (w 0x1d143b4848d0e6e 0x18ac1bb84430c56 0x156283851a804f 0x112c25e8301090d)))) (q (q (q (w 0x17742e385d70f06 0xbd622484868517 0x1d42180c0550291 0x1116221876910b2) (w 0x96c12a828b0a19 0x110c38e8439098e 0xec41db87690962 0x21e43ad4439804e)) (q (w 0x2bc33884390f4a 0x110c01383a306de 0x10e62ea878d0ed2 0x9c26387c1090d) (w 0x5dc19984430ed2 0x193c1cf811f07e6 0x111411782370e0a 0x171c41584390dde))) (q (q (w 0x175c2ee85470f06 0xe8c25884af0bc2 0x1d142218769004e 0x12ba013c6d70ba2) (w 0x2fc30f41778fba 0x3fc33882ef0dde 0x1c1411787df0512 0x2841ac84df0482)) (q (w 0x174436b80270eda 0xddc3b4862b0e8a 0x7640bc40278c56 0x1e6c221862b004e) (w 0xcc07240278c56 0x20cc25184108067 0x67c20840a188ba 0x12d425f4179832e))))) (q (q (q (q (w 0xbbe243876283b3 0x8ae115813703d9 0xd66217835105b1 0x10720ecc22503b1) (w 0x4cc0bd415382a6 0x7f40ff826304ce 0xc7c2434225804e 0x16043b3431f862e)) (q (w 0x12e439244398876 0x1116113877a8887 0x1be06d80d700dd 0x105206dc1dd09fd) (w 0x9ac26a44158d1a 0x9960138264891b 0x21120bdc02702f5 0x9c40c44b5804e))) (q (q (w 0x153e013884c8973 0x216a2e8c0270fad 0x9c438460b804e 0x3e013800e8c57) (w 0x520e7c027039d 0x9c00c4015804e 0x193e01388908033 0x1c7a338c027111d)) (q (w 0x9c45a46bf804e 0x118e01384628daf 0x183a013c0270c85 0x1732321c6230232) (w 0x2ac0fc46ef801e 0x143412883ba8e0b 0x542da42518d32 0x1d1a1ddc00f0032)))) (q (q (q (w 0x107a38ec4df09ba 0x54377441f8862 0x72413246ef8032 0x15da38fc29b053e) (w 0xa72392c00f0032 0x1afa132c2650d7e 0xa6e14f829b04c6 0x1ff213ec27d02f5)) (q (w 0x8bc261429f8086 0x1d1625381e68e6f 0xfec20447518982 0x1d6e21a88ce8813) (w 0x1c7c11d823d04c9 0x7340bd423b89be 0x47c33041c38386 0x9c40bd423d822e))) (q (q (w 0x116c3cb426584ee 0xd4421a849e84e3 0x1c7e00a872484ef 0x522392c26302f5) (w 0x1ecc13b4149832e 0x1c923b4c1d5086a 0x1194265472584ce 0x1dee43b82868edb)) (q (w 0x189a3cdc4650911 0x1f060a0814f025e 0xa6c2a781bf0969 0xa6e4238418837f) (w 0xad61a482b505b5 0xa5a3ebc45d109d 0x564018411b8236 0x1e6e43b879a8fbf)))))) (q (q (q (q (q (w 0x132a3ddc44b0f75 0x229431547e18336 0x6fe08f81be8c57 0x106a126c24d0ef5) (w 0x20dc432477b88b6 0x5660d281588ff7 0x101a0d2c16702c6 0x65c12f480783ca)) (q (w 0x20561a584a084bf 0x57a11dc11f0475 0x1a8a098c1310266 0x7040bd46a3828a) (w 0x80c078417b8396 0x99410040f183b6 0x7ec0d487bc8383 0x72e238849e8353))) (q (q (w 0x1f6e3ed86bf02c9 0x1d1c40cc42b0e7d 0x37c02e805a906b 0x17614d841c80b7) (w 0x1d3214dc4270d79 0x23ba35ec7530852 0xd0c0e54837840e 0x1ed63da88268397)) (q (w 0xbe213ac27504f9 0x1ed440b427d88be 0x1ed621788a685f3 0x21a23c3c1170f0d) (w 0x109414248278852 0x1eee21d87ba850b 0x15b213ec43d04f9 0xbe4144456d8286)))) (q (q (q (w 0xa6e14d86ba85f3 0x1d821f7c34107dd 0x1b4a422c757084e 0x1d02423c6d1084e) (w 0x85430b47b78f6e 0x18942138626909b 0x1a5c213869a909f 0x215e00c86648d2f)) (q (w 0x4cc356846f0831 0x1ad635a86bc90b7 0x1af6324842b0ca1 0x12426c2111099) (w 0x1611581ed0272 0x185201ac03506c1 0x63c09f422b86ea 0x982390c15f0e42))) (q (q (w 0x93c17c426182d6 0x21a60ee81e885f3 0xb82435c3730c45 0x24c2e6486d86a6) (w 0x20a6049882890e3 0x24243dc7eb0031 0x24630e84eb0a12 0xc3618683270029)) (q (w 0x2382193c5290b6d 0xdd431144eb877e 0x16de04588368a13 0x220610982150d8d) (w 0xfc2441c3750b79 0x1fc04b48898682 0x22461a483f0911f 0x1a720e5c42f0395))))) (q (q (q (q (w 0x35c0f6489d8566 0xaf43cb40d981b2 0x67c23642bd88be 0x67e252826d0992) (w 0x242136c45d0759 0x10f417743ad8042 0xd142a242ef8876 0x189c214862c868b)) (q (w 0x1f6c13181fa894b 0x1f6e25581788a8b 0x12e170804b05b1 0x3a452c22d11d1) (w 0x1c8a453c3430696 0x22c30f48ab854a 0x1d8c215874e916b 0xb14219841c9183))) (q (q (w 0x232e117881a918f 0x1d0c469c3c510f1 0x1cd43ac862906ee 0xddc31448d98ed6) (w 0x23862ec84ae91bf 0x1d3c213878b0f2d 0x4a415d86d50426 0x10f446f87430c52)) (q (w 0x1dae46c876b0e6a 0x236636a88c50e05 0x21e43ac84270e9d 0xcc1b0474f895e) (w 0x8dc3268095023e 0x93c38182210daa 0x2bc058866f0aea 0x132c12081fd0712)))) (q (q (q (w 0x1e0c3c684bf0872 0x10ec3a785d70baa 0x1aac3b3843d0882 0xcc10986d48067) (w 0x1bb439a876b0c52 0x3fc12788ca8067 0x193430188c08873 0x10e411b84af0e06)) (q (w 0x1f7425f86d50426 0x1eac2fc85fb0f06 0x10f4220843b0ece 0xe8c1e3866f0c52) (w 0xce39a876b0066 0xce01988df0e85 0x2421d4c3a907d9 0x18742778571071a))) (q (q (w 0xf041cb83f28123 0x15c609b827c87db 0x15d612b81430ff5 0x193610982070c31) (w 0x1ada337c22d0d01 0xefc24646ed8456 0xd9e1e183668e9f 0xd623b3c25b0ed9)) (q (w 0x22b41dd82ab0ce2 0xeee00a8019001e 0x105a3fdc39b1049 0xaaa23ac4750596) (w 0x16da412c0b10152 0x112428a45b7846e 0x9a40fe4515889a 0x232e1c582e69183))))))))) (q (q (q (q (q (q (q (q (w 0xdaa041c0a90105 0x1b8441148df855a 0x15420bbc1770bda 0x8b429d46e19132) (w 0x14ee117853a9133 0x121a0aec13d02b9 0x1fc05a48e984fa 0x4c60ea8130816b)) (q (w 0x5fc15f85630a45 0x5fe4688827063e 0xa1a18fc1330841 0x18d42654421845e) (w 0xc2c2c346358962 0x1e763ce83b8904f 0x130a18fc2c5063d 0x23be1b088eb8712))) (q (q (w 0x6f2478c4350aed 0x100c47741bd8216 0xc742864403855e 0xe741a082fa863b) (w 0x23be1fa83f7072e 0xbec428c39d10a1 0x137c47783c9077e 0xe7427087be91df)) (q (w 0x222e129888a91e7 0x184a3c4c2070f11 0x22f420748f586ee 0x158415848bd8822) (w 0x215608c88548ac3 0x220a47cc39707e9 0x23ee0098017001a 0xabc47ec44902ed)))) (q (q (q (w 0x6e4087828c91ff 0x1a6c4638678851b 0xf6a463c1330852 0xf6e2588249103e) (w 0x207e1ce839705f5 0x103c18284b30ae1 0x23143b28177080e 0x16843c185f70e6e)) (q (w 0x175c2ea844907f6 0x21e42da84af0afa 0x15fc3098881045e 0xaec46385cd0d12) (w 0x23d434983c506d6 0x3447d859d0d52 0x135a2b8c013002e 0x46423b80b304d6))) (q (q (w 0x5c477887906ce 0xf141b781730026 0x23ec2ce847d09be 0x15c40098017001a) (w 0x199226bc8f50d26 0x15c61d183c70cf6 0x16d42be845d05e9 0x18dc3c3833310f2)) (q (w 0x17742e384fd0b6e 0x151c4768659078e 0x184c10984af0bc2 0x231c2e684d70d5a) (w 0x23ec2ce88f50d26 0x1aa40098017001a 0x2bc134820085eb 0x96c022817e8d13))))) (q (q (q (q (w 0x11743d282a110ca 0x238c23c831f0b6a 0x17dc2d0869f02e6 0x17742e385d50f1a) (w 0x1d9409986890cca 0x47c2f483890892 0x15f442c82370c6e 0x84c25785d70f06)) (q (w 0x12c447d859d118e 0x173423e84d70d5a 0x3417a859f0d52 0x1a4c30980170026) (w 0x2bc3f7413391ea 0x3441ed86590b3e 0x1e0c2f08559045e 0x12bc2ea878d0bae))) (q (q (w 0x23ec2ce88c70afe 0x22042e684d70d5a 0x5c00681330c26 0x237a099c6a90026) (w 0x117431a4173878a 0x4cc0b9417f8852 0xbdc17582f10d66 0x22ba0b9c5bd0266)) (q (w 0x11e217ac1db045e 0xc7e20e84170356 0xab417884c50866 0xf6e2bb847d0266) (w 0xdac3c683a30f55 0xab425785d50b0a 0x16f4109845d0266 0xf6c2da84290b9a)))) (q (q (q (w 0xf6c0b9859287b7 0x8d409b874482e7 0xdd444943db9056 0xbdc17582f102e6) (w 0xbc417b886f0266 0x14320b9c13305d6 0xe3411482390f36 0xf0c02742f18726)) (q (w 0x11e61de804e883b 0x14a43dd8239097d 0xc64178885889af 0x1e0c22484b10b02) (w 0x171c2ea878d0bae 0x85431042f18bba 0x22b400781728aef 0xd2436b80190b9b))) (q (q (w 0x1f2c3c187508c6f 0xd601c80348cb3 0xdba01cc1c50969 0x8bc29c41c587a2) (w 0x1a7e25388588a73 0x1ab61d0839b001d 0xdba165c2cb1079 0x8dc0f646b3877a)) (q (w 0x87c07246d78116 0x7540af40e581c2 0x1d161628358843f 0x205a3a8c39f07e5) (w 0x76c10181090116 0x1ec419184ca90cb 0x224020878d0122 0x22bc1c985510042)))))) (q (q (q (q (q (w 0x228c1448539102e 0x12c40ed82030ffe 0x86119824910ca 0x2052020c4db10f9) (w 0xff404b409188aa 0xacc1ce879906c2 0x1ec61bb86168a73 0x19c633882c1001d)) (q (w 0x20020d7c1af00d5 0x62c26947ff849e 0xe9425b88328317 0xe962b285630a42) (w 0x185a25bc009012d 0xe5425e44d386ea 0x96c12a84d70f76 0xb9c292879d0b16))) (q (q (w 0x1c5c36242e78962 0x125c0e3847a89af 0xb1415086d2892f 0x125c25045258576) (w 0xe961d288bc892f 0x73a2b2c5f70f1a 0x1bba01cc54f0072 0x1d1433f81cf8566)) (q (w 0x1b3c34788470596 0xcbc0d742cb8f62 0xb5e16b8360835f 0xcbe1a0867f0ddd) (w 0x1b3a2a7c6cb0d15 0x10c45f458b8f62 0xdac15d840e8087 0x1140a344a98952)))) (q (q (q (w 0x1a3e1bb86ce828f 0x1a32393c2e90e4d 0xb341b844438886 0x200605481fe8f77) (w 0x211e165820d0fe5 0x153436286db04b2 0x1f34056865d0c2e 0x1a3a056c04f0746)) (q (w 0x185c05686dd0252 0x1f0c24340ad858e 0xa1421287968253 0x1f3604a88708f87) (w 0x1bba438c39d0d1d 0x1b3c1e188a3873a 0x73a45fc3830f62 0x22fc1b083bd0786))) (q (q (w 0x1bba0e7c6170d1e 0x22fe2c5839706ce 0xadc1c3808105ed 0xdbc02782f78ce2) (w 0x19f445f836106d6 0x21c40ce81cf839e 0x185a0cec617039e 0x50409641cf90e2)) (q (w 0x1b140ff80b910e3 0x185c3bb88470bf6 0x9640fe86c4908f 0xf1c32e88470482) (w 0x1b4c15d836f0746 0x1ea41a485390db6 0x211e069858b0da2 0x18ec45fc0ad0f99))))) (q (q (q (q (w 0x211e0ce8847118f 0xd2429c836907e5 0x67442388bf039e 0x14a42b0840491c7) (w 0x16a411481b50b42 0x14941fd87b90b8a 0x5040a786d30a72 0x115c0be81c90062)) (q (w 0xbf416586d50db2 0x1b6c00e863b0da2 0x181410686c50d5e 0x238c30b88810242) (w 0xbc0e78315088e 0x211c45f888f006e 0x10d40b34031833a 0xa401a803103aa))) (q (q (w 0x220435781cf111e 0x67442388bf0c2e 0x158634687968063 0x8a411c82bb0da6) (w 0x12fc29c88a1071a 0x1e0c2fb86d90b02 0x12bc2eb85d505e2 0xd2418a8031088e)) (q (w 0xbc01486db0962 0x22fc31d888f006e 0xb2c36a86c90da2 0x67442381cf05fa) (w 0x12da018c6170d1e 0xf0c37741cf8022 0xdc3ba4229877a 0x19c43c88341111e)))) (q (q (q (w 0x1b3c0ce867d0dde 0xde06980310f62 0xdb411cc799111d 0xbfc19b82e6896f) (w 0x101424387e30f4a 0x16843c185c10bfa 0x16a42fb85ad0c0a 0x1a1c22482a10242)) (q (w 0x1b5436486d909ca 0xfec36d86cf098a 0x92426b42ff8da6 0x8cc34085550cba) (w 0xbfc27086c71102 0xfc407984b70576 0xb2c30b836307e6 0xde40188229033a))) (q (q (w 0x19fc06986d1072e 0x1b6c3d886cf006e 0x17dc292836a85ff 0x1a1c22484870b82) (w 0xbfc19983510db2 0x8a4165867f0db6 0x1b3c01b86d10062 0xc60ce88c70f62)) (q (w 0xd24197835109ed 0x137c1b583f1064a 0xde01886dd078a 0x1f341b082b305ed) (w 0x19f41b780ad06d6 0x47608e83f2815b 0x67626c85f704e1 0x1e5c2aa845b1041))))))) (q (q (q (q (q (q (w 0x1b7405686d10d96 0x12bc2ea85f70062 0xb2c43c86d30db6 0x9c61cb88a28453) (w 0x18ec36381090451 0x1b3c13880ad006e 0xdac15d861706ee 0x2b601886dd0e36)) (q (w 0xddc3678271006d 0x1c6c056884d0d8e 0xde01886dd0c2e 0x2b62d087831045) (w 0x8a615b88250f51 0xcf415f855b0af1 0x8fc02283170372 0xa1420887c30bea))) (q (q (w 0x12c41fd845d084a 0x10c28a40458892 0x17dc26084c30946 0x2242a384fd0f06) (w 0x187c2f085d70baa 0x81c0ed8429095e 0x22c322423f846e 0x7c15842718c42)) (q (w 0xae40308314803f 0xa160b9859a80c3 0x1a920a9c2cd02a5 0x3fc31941338266) (w 0xa9c15480da8597 0x11b42dd85210a0e 0x654241830b0306 0x23143d7832306f6)))) (q (q (q (w 0x132c14384af1022 0x154c2eb85f3099a 0x14c43e584fd0f1a 0x36e11782110962) (w 0x1204191837b1009 0xa1c26684cb032a 0x17543c685e10ab2 0x12c4462830b0f5e)) (q (w 0x175c3c1822f1022 0xe5c1ce871e854f 0xacc1a582e08553 0xbde117867c859b) (w 0x5260f9814903e9 0xbfe25188d709b1 0x8c41438183097d 0xc5e42d81328463))) (q (q (w 0x1c5a098c1310265 0x99c3ea4325878e 0xcde1ce8890865f 0xc9a19ec0af1181) (w 0xbec1dd4327887a 0xa9e10882a68777 0x16a178c42b05e1 0x109c335405b81ee)) (q (w 0x109c3aa40f78cda 0xd4402044058ebe 0x11b621d88d8887b 0x102241c4db09d5) (w 0x61c40540418c9e 0x178427e823508c2 0x1302243c5d70f06 0x7a2251c4b306f6))))) (q (q (q (q (w 0x118a102c1db040a 0x11de0b7817508ee 0x1e5225bc4b10bd1 0x85c0f944d7846e) (w 0xf1402741f38432 0x1e3437c849a8433 0x206c2a88423088e 0x13ae25882890aaa)) (q (w 0x205a28ac3c111f1 0x2352292c1db0406 0x17dc3bf4539873e 0x156e2f085d50a8e) (w 0x32e0658399070d 0x62a1ccc05711ed 0x137443e418b84d6 0x109c1fd88dc8af3))) (q (q (w 0x15160a785448b37 0x98c39286bf02b9 0x11440c4846082bb 0x1e7a0c4c7830b42) (w 0x147c38745bb89b6 0xae615c83608a3f 0x22c22e0c8630f79 0x4643df45c580ae)) (q (w 0x137c3a745fd89c2 0xc426986cc8c0b 0x2bc1ec836e8063 0x1b341e2803689a7) (w 0xc436e861706ea 0xe40c540318b16 0x15e201bc4df0476 0x47201cc1d50862)))) (q (q (q (w 0x45c3a8411d873e 0xbcc27b418b879a 0x15e617d86708477 0x1cca2c5c237106d) (w 0x108c213849f08e2 0xd44217804088e3 0x185e1a887688083 0x13c22bbc5770aa9)) (q (w 0xf2444944f1860a 0x107400a463b877e 0x2fc102441d88f2 0x3c4457853f0f96) (w 0x8bc0ed820b0492 0x14343b6852a817f 0x19763bb84cb0646 0xa1233ec22905b9))) (q (q (w 0x1f5c41946878f76 0x1a961ce82b88d1f 0xa12362c3cf0475 0x187a363c0950126) (w 0x1fc414246c9846e 0x14e41cf86731052 0x151c32888ed023e 0x187c2f08221046e)) (q (w 0xdd439c8207095e 0x1a52328c3770e8e 0x178424385471136 0x12bc043808d0176) (w 0x76c39187630ca2 0x81c3b784b10d4e 0x2363b8875d0d6a 0xdba065c3c10195)))))) (q (q (q (q (q (w 0x22cc3564651814e 0x1cb4328828511aa 0x50c2b681a28ca3 0x66612b819908d2) (w 0x1b1419b871b1159 0x1ce43a3871d078a 0x1f120d1c37506ee 0x2322b6c3cf0fd6)) (q (w 0xdd439c408d8346 0xddc3a388d30347 0x15043bc46c5811a 0xf1c0d1454191da) (w 0xe8c3b785410ce6 0x1b2c43c81a28d97 0xddc3a346cb8ee2 0x23436286cb0d9b))) (q (q (w 0x7d40cb86a2811b 0x1a8e0ed82070f12 0x18b2362c3cf06dd 0x18b2046c031011a) (w 0x77c0aa46cb8d9a 0xb1421b82e082ab 0xe7435287990052 0xa1221bc2b70692)) (q (w 0x1fca366c0b10152 0x7f41d182410d6a 0xdc416382850d56 0x210c36687710fd2) (w 0x1b3e36081a30ede 0x4b40a0815d03f5 0x17dc02b81330576 0x20f4456412d8baa)))) (q (q (q (w 0x4b402b883f056a 0x1d4c3ae86b5095e 0x15162198544825b 0x15c2a2812d0345) (w 0x4b637886c10d9e 0x18b409682130061 0x1162046c08d0d96 0x10d446785c50732)) (q (w 0x1384357812d83aa 0x138409641a386a2 0x1e0c230412d86a2 0x238423043998c62) (w 0xad401486a48b8b 0xf0c1de8369001e 0xc4c22c42b5844a 0x127421785c08d4b))) (q (q (w 0xd442708295119e 0x10bc162802c852b 0x11ec3f2883c8b83 0xb041e183308d83) (w 0x160647085808663 0x3c1de839707e1 0x1b0424e84550662 0x1c94135826700d2)) (q (w 0x182c0d481210522 0x3427088550012 0x1a609683510b82 0xa3c0c886c10939) (w 0xd44270872504ce 0x71e0e387bc8243 0xa3e27082950539 0x64435282b50f3d))))) (q (q (q (q (w 0x71c147429589c2 0x340d482950242 0x4b41a885c11086 0x48403441a989c2) (w 0x170400688430352 0x8dc306406986a2 0x6a611b85c48243 0x74404841c78c72)) (q (w 0xf741be82ce851f 0xcdc1ce85fd0f32 0xd4427082e905da 0xa560348009001a) (w 0x9ac3a788e5001d 0x10bc2f242b589c2 0x1e641b082cf0052 0x241a8800f072e))) (q (q (w 0xb0c1ac4331856e 0xa4614888cc8587 0x170639d85810e79 0xdd431785810c61) (w 0x127421184470b82 0xe2441d8291093e 0xcac1fb879f0232 0x241a884e10652)) (q (w 0xb0c09681a3056a 0xc2004c2b70662 0x191439e8293046e 0x108c1c4822b0e76) (w 0x4b4004802d0f32 0xad41a885390346 0xfdc1c183f88013 0x1a414a8008825b)))) (q (q (q (w 0x185c38f4009811a 0x5400c80410556 0x9ac3a788e505f6 0xdd443741a389c2) (w 0xabc2cd86248523 0x72c3d984470c4e 0x75421a82770eb6 0x138414883750c2a)) (q (w 0x53c10f41cb86a2 0x11640b6818f08f6 0x75421a82770eb6 0xbcc115818f89c2) (w 0x1ada0d1c1cb0346 0x1384179874f031e 0x7542388730831f 0x72e35b835109c2))) (q (q (w 0x111c3cf83890b01 0x75413b875b065a 0x1cec27081cb0d6e 0x9ac47241cb8e7a) (w 0x68c0c788930396 0x63e004808d09c2 0x1f0414c83990b51 0x116439086250322)) (q (w 0x84c317860d046e 0x10d409881bf0062 0x1d6c223827708b6 0x63c27086af03aa) (w 0xab416c418f811a 0x64605880a9104a 0x5400c82ab05b1 0xd9c0c886b30ce2)))))))) (q (q (q (q (q (q (q (w 0x210435986708323 0x1e4400a41a38152 0x23c20e5c0b108f2 0x72c1a881910346) (w 0x207c1de879e8323 0x63c0c8836705f6 0x63e004808d09c2 0x4c633c84350261)) (q (w 0x10bc24e884308f5 0x5b40e8809108aa 0xba41a884e1044a 0x2c405482ea8123) (w 0x17aa048c1310122 0x11ea098c603111e 0xcbc13b828f004e 0x13840ea84350fd2))) (q (q (w 0x6ac276402785d2 0x9c1be820102ae 0x9ac04b81cf002e 0xe742f585fd07ba) (w 0x2440988603066e 0x240c782e905da 0x7b2004c08d09c2 0x8d42308027830e)) (q (w 0x95412d850c8263 0x61e284872e82af 0x63e30a83770d71 0x2352011c3070045) (w 0x152c12e41918712 0x129c25641ab8a0e 0x23120e5c81d0aa6 0x12c421c41d1894e)))) (q (q (q (w 0x7460e881e8843f 0x1a1a01bc11f006d 0x9a4382422b8d9a 0x16843c1858e84bb) (w 0x3fc17c42918892 0x3c35682b8852b 0x106c18682de8533 0xc8c40242b585ba)) (q (w 0x2b420182908573 0x2312056c7830892 0x13415a4291901a 0x542e6404d8092) (w 0xe2c26042b58032 0xb7e11688648587 0x23b2176c223102d 0x17cc14842f98a8e))) (q (q (w 0x79c29b84fd0b4a 0x14d41024291845e 0xbee0458237097e 0xc1e3f1878f0f8d) (w 0x8440880d703d1 0xc3611981db0406 0xca633583c70e61 0x205a17ac24905e9)) (q (w 0x1592195c1db0492 0x17a43c985e70672 0xfec22e8449084a 0x4a41d2432f8962) (w 0xe9c197838f07c6 0x12c421283fb0fc6 0x13da094c45d0892 0x1df2197c71b078a))))) (q (q (q (q (w 0x1e3c25b4331884a 0x235436641298252 0x10bc05b433986de 0xdf604586c8816f) (w 0xe6645d85cb0b6d 0x18aa1d2c42f0879 0x1e3c3fb43e387b2 0x129c40b43f98fc6)) (q (w 0xd3e116834f021a 0x55a201c07f10cd 0x1e720abc3b70762 0x12c426587770646) (w 0x2ac052859c8873 0xe6c1d082b48157 0x11562158730887b 0x1b8c10b88770301))) (q (q (w 0x1e0c2e283190912 0x18d42ee85c70bae 0xa2c2ea878d0f56 0xb9a0c0c4b1095e) (w 0x215a10bc3b1076e 0x23f2173c015001e 0x1166312862d0fa6 0x176219814f00b9)) (q (w 0xc1c22e83650f2d 0xd061a0863686cb 0x43c0dc81cb0519 0x1e143fb41b9845e) (w 0x1e0c0e841cb8722 0x234c35a41d18f96 0x19243c3866a851b 0x189416f80bf013a)))) (q (q (q (w 0x150431242df8492 0x21541f8866b0746 0xb7e16f86ff09c2 0x1ba2238c3c50b75) (w 0x11e601886ab05be 0x1d5437482df0061 0x11ee1a884710eae 0x1a0427581d70535)) (q (w 0xc429c822f0246 0x18942be824f042a 0x11ec192854d0cd6 0x3cc3aa86ff08f2) (w 0x21e43cf83f309c2 0xa6e238875706a2 0x11e63f98295109d 0x1bfc1278211045e))) (q (q (w 0x21416f86e90012 0x17ac3aa80310e8a 0xef419485890566 0x1d5c14d83a30786) (w 0x11c41a8847d06c6 0xda40ad81fe8537 0x116c17082d90936 0x196c26482b3086a)) (q (w 0x93c223878d05ce 0x12bc3f985c50baa 0x12c41d18211045e 0xb7e04982ea82b7) (w 0xe3418a863f005e 0x1a142e284f9088e 0x235416f42e7810a 0xf0e0b6889485bf)))))) (q (q (q (q (q (w 0x10dc22b812302f6 0xf1423883f308ee 0x108c22381a90e16 0xb1417083150426) (w 0x1e64014802f0c36 0xc41a48367064a 0xb7c31f87090566 0x11ee2a685eb0d0a)) (q (w 0xb9c2fb81410829 0x175c2ea84510402 0x12bc0d4824104aa 0x1c0410984270fe6) (w 0xaec162861b0e16 0xff403f84030746 0x8dc23d82eb0d56 0x198438482df0c7e))) (q (q (w 0xc9437f86f70d0a 0x17ac1a482fd0a9a 0x282173c2b30062 0x17dc3c6874d0282) (w 0x9042ea84490402 0x2863f984af0352 0x84c3d183070c49 0x2404886b50142)) (q (w 0xc411b81ef06c6 0x1aac1d1807f0016 0x2462f583fd058a 0x24109878b0541) (w 0x1d54202862f0ebe 0xb1415d80310122 0x7fa048c5eb07fa 0x12bc2ea85f710e2)))) (q (q (q (w 0x18c43b088450426 0x210c01880910eae 0xff416282bb00fe 0x11240c040918bd6) (w 0x24213845d0426 0x192432586550c1a 0xb1404886410ca6 0x7bc01987cf07fa)) (q (w 0x210c01885eb06c6 0x151422e864a8123 0x84c01481c70302 0x183435e83610892) (w 0x14e415b86410c92 0x286004847d02e6 0x194c05088430ca9 0xc400481730a72))) (q (q (w 0xd8c0f780330a9a 0x1e0c34f84d68143 0x12bc2f085d709fa 0x1d5c31886a10426) (w 0x11f401882371086 0x1dca0e3c0a10012 0xd020e3c1c71086 0x1d7a0ffc799107e)) (q (w 0x7fc15d82c50542 0x84c25785d50bee 0xc4034842b0c5e 0x15342c287550012) (w 0x85c3d24069838e 0x1d343c1878d0fc6 0x175c2ea87150cd6 0x6a425784490896))))) (q (q (q (q (w 0x1f1a183c47d0d6a 0x1e8c31282a10b4e 0xb1411b83070426 0x5cc0ff80310576) (w 0xc941ef800908fa 0xd8c0f780330a9a 0x1a603481c70142 0x1a400b80910345)) (q (w 0x1140ad867280d3 0xf7c19480f70cda 0xe8c1b3832506c6 0x93c23c4045877a) (w 0x11610883a3008a 0x9042fb88710401 0x3e425785550baa 0x1d5c33b8761108a))) (q (q (w 0xa5431740918caa 0x84404880450cea 0xb9c3e780850ba6 0xb1417e83490bd6) (w 0x68c1d183c50576 0xc435588410152 0x2460348325002e 0x48c0b6818d1129)) (q (w 0xf1423883f308ae 0x3e4202866f0ee6 0xbc32982c5062a 0x19d416f87990052) (w 0x153419286a90b0a 0x17ac1a4809106ce 0xb9c15980310422 0xf0c22b40a180d2)))) (q (q (q (w 0xa4017806102f6 0xa1421b812308ee 0x11c419c83f30266 0x153419283c511a6) (w 0xd24048806906ce 0x7442eb40618bd6 0xc544228447095e 0x164c3cc802f058a)) (q (w 0xc41178211010a 0x124c27240f78566 0x114170831507e2 0x21417e8029005e) (w 0x3dc1598031045e 0x1a417380610142 0x153404883490bd6 0x184c07f8680808b))) (q (q (w 0x11417586650d2e 0xc41178211064a 0xb9c03080a101ee 0x2441a485eb00d2) (w 0x1e6411540458a9a 0xd2404882c506b2 0x1392022c0450566 0x48c039849508ee)) (q (w 0x1861f883f305c2 0x11dc09184e507e9 0x1ac030835106a6 0xa401780cf02ea) (w 0x3c1b083bd070e 0xc940068539056e 0x24403483670a9a 0xbdc46f4061808a))))))) (q (q (q (q (q (q (w 0x8543f986810746 0x161407f824f084e 0xa1423885930b7a 0x15f433285b50afe) (w 0x1a42a6832500c2 0x11f415a40618122 0x103433f80698776 0x1161b3804500c2)) (q (w 0x138407982f50e01 0x11c43cf83f30ec2 0x1bac1de820706a2 0xac2030c0450cfe) (w 0x232439b8139060a 0x19b2039c4490522 0x6a412c87130ca2 0x137c11d4091840e))) (q (q (w 0x1cc38080910ec2 0x1d940cb85270abe 0x1e0c3c481f507b6 0x175c2a384fd0b42) (w 0x1d7422484af0bc2 0x81c3af80610d6a 0xdbc018809903b6 0xef43a68759107e)) (q (w 0x186022867f0dd6 0x8bc35a86030e01 0x162c41b84af0c96 0x14fc29e87cb0baa) (w 0x19b408c882c80e7 0x1e2407882590e02 0x23b4427867a8123 0xdbc1d183c70cda)))) (q (q (q (w 0x1bac03980910132 0xc43af8349008a 0x1c02039c5eb010a 0x137c325861f0466) (w 0x11c4146832f05be 0x21403987610432 0x1bac2f5875f0062 0x1a2039c69b008a)) (q (w 0x1ca030c36700c2 0xc402286eb040e 0x124142406980c2 0xb140ff807f05b6) (w 0x17ac03487450f52 0x18603083490566 0x1a616388b706e1 0x115c0b6818d0fbd))) (q (q (w 0xa140178437062a 0x184206804500fe 0xd2415980690bd6 0x1dcc2c5865480e7) (w 0x17dc3c6868f0dea 0x12bc2f085d509fa 0x24620686b50c9a 0x1dbc33984270cf5)) (q (w 0x2443a987710de2 0xdc41d183c70576 0xb7c039886706de 0xc403080450266) (w 0xacc03485eb010a 0x8dc31940738692 0x1582050c67b0c3e 0x4dc06380c50b5a))))) (q (q (q (q (w 0x3d43f680eb0a86 0x194c12c88ed013a 0x109c05086750c5e 0x50439040a183b6) (w 0x10d40ea888d092e 0x14c436184e10a7a 0x19542a785b70e16 0x2843b986310cee)) (q (w 0x286213840d03b6 0x138424b84350d61 0x19bc0d486df088e 0x18f430c865f01ea) (w 0x193405086f30dea 0x286213840d0146 0x167c2c985710b09 0x17ac02288d50126))) (q (q (w 0xd2415980690062 0x1cc14d842708e2 0x8e41b840c580c2 0xb84249831481d7) (w 0xbe4478029005e 0x2841e3833706de 0xba402280eb0576 0x11c4042803105fa)) (q (w 0xd2415980730536 0xdba050c0610bd6 0x1e1c04980c50166 0xacc03480450142) (w 0xba050c5eb0692 0xdbc03f80b30f0e 0x1cc05083a3066e 0xd2415985eb00d2)))) (q (q (q (w 0xe1c007402f808a 0xd9c1b7888f01da 0x1e5c35d4069805e 0x10341e9845b034a) (w 0x1a8c254807c80e7 0x7cc0c2825f098e 0x187c2ad87890f42 0x13f42a383a303b6)) (q (w 0x1f62ea85f70bc2 0x1bd437482f10c79 0xa0c046807d0de6 0x171c177807309ca) (w 0x12bc2ea85dd0bee 0x30c07786b50c9a 0xccc1a882d3070e 0x7401a800f0052))) (q (q (w 0x26444783f307ea 0xdac1b780690576 0x103402280a306ce 0xe8c042802f00c2) (w 0x1f601887f101ce 0x73c1b7807f0165 0x1f602283a300fa 0x2cc359857906e1)) (q (w 0x114050c367083a 0x1acc00c40c5805e 0x3ae017807f0f22 0x1cc048808d09c9) (w 0x193425785d50bee 0xd4416980ef0d6a 0xa41f983f5070e 0x25c0348035001e)))))) (q (q (q (q (q (w 0xdbc1b582bb0062 0x3143f883c706ce 0x1034022807d01d6 0xd6042802f00c2) (w 0x28414283510f0d 0xd446a8093083a 0x6201ac02f008a 0x282034c87b077a)) (q (w 0x1a402283510f0e 0x1a4142802f06ce 0x10741b38361056e 0x184a034c02f006a) (w 0x6c2138237116a 0x15f42cf85850556 0xd8415b8061008a 0xbc01a841d0062))) (q (q (w 0x2041c3401b80d2 0x6c00c83bd06de 0x175a00dc02f06ce 0x8dc017c4af09f2) (w 0x19c441e40358116 0xe741cb80170032 0x23438340458036 0xe5c1b382b480c3)) (q (w 0xaa2034c01b073a 0xab415582d9086a 0xd9c00a881f001e 0xe74022806906a2) (w 0x134200dc01b072e 0x81c0fa4045879e 0x16441dc406983b6 0x13fc266837f0a92)))) (q (q (q (w 0x6c37240738f1a 0x24604d814880fb 0x114a04bc2030655 0x8bc26088c50616) (w 0x102404380228137 0xfec21384070f42 0x1b4083805e8047 0xb8c18d832100e2)) (q (w 0x14042b581bb117a 0x1c27784f50a5a 0x14c303859d00f2 0x584028805700b2) (w 0x8c09a81370272 0x50c0a284350062 0x17dc09787970282 0x175427e85050b42))) (q (q (w 0xfec25785e10bae 0x1b94106870d084e 0x116c37d81d50c42 0x1cc439c846f0e66) (w 0xddc13b872e800f 0x13740ea80070c42 0x1e35b87390df6 0x1c00483770e5d)) (q (w 0x12fa003c6210df6 0xddc317405f894e 0x1c61ba872e80db 0x1d4203cc3770b91) (w 0xe341c040a186a2 0x63c00d86ec818b 0x3be111886881d7 0x14f43c687e1101d))))) (w 0x213430d40f184ae 0x17ac1f6886e81ef 0x12f87de 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,419245490366227134823456305071734728589318),(3,1148535560240545856),(4,123708011634800),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1843415),(15,178125984538633),(16,314474552821352054828417941533),(17,7221300421097760810281268876091398),(19,93091309770781282659573780),(22,127557309087877),(23,37782769200088648121753620),(24,52),(25,7181353014),(26,37782769200086448896974873),(27,77077876451004021784985757),(28,9408924972109620846761),(32,9408924972110761697442),(33,7261870192367526728186649626689543),(34,1153061708313092311),(37,127557309071495),(38,8560329701575210754183),(39,14899929223),(42,1328620168083259436),(45,386578382959305066761281567924922548912145),(46,9372026980360896495785),(47,1711436585125773363),(48,16107044928),(52,1396146124611698710),(54,1015905),(55,673467491848248150193405566990),(56,123159664394265),(57,562167574122520064091573787716445307912210),(58,62870636653085369849487502),(60,1008886589873487897),(62,123707272642614),(65,968374535534575763),(70,16107708528),(72,6288274916704792318260056982446086),(75,38385793119740276307656724),(77,7708216907519667890909367100678188),(79,14647012062339038109700),(80,1085491220153893021),(81,1491011),(85,7896030709700805820502),(86,126035977494082992298827836),(90,963857191810539654),(91,1085498367583903910),(92,3449191),(95,38388006751547119590645782),(98,1062190337140148175408543801370),(100,100615985537171),(101,123709756268701),(102,986374640124461203),(104,96718751334932021088870425),(108,93090719456954875036049437),(109,93394205601230858849075253),(114,66498004403236016451911820),(117,168),(119,11363487115820214427668),(120,124826276897675129070723119),(123,12885368856),(141,7121298999746992775313),(142,1013431975908974737),(144,702630265440608280),(147,224307217989731),(148,21104030014092485154350856367713730626),(149,216060880781411),(150,1153045214363517088),(151,68010194857552017374740504),(152,940927521831035310835316924436),(157,1315106069726666756),(159,11544076420),(163,32039153918684608174850087),(164,767611684168065468537604587526),(169,1044962121572868231),(170,15385134050510213914643),(171,314468810017930061362114166815),(172,1035927981732978822),(174,477902588124312915239213531269),(181,1806001728584532012),(184,25994783133581884581265412),(187,37782916828106974120345656),(188,13208337187768711503919),(191,4686036006804967112760),(192,2576175538829796663166556833333304),(195,15034138720),(196,126035202730826948493983789),(197,1148541613997547677),(200,10537181277),(204,70622499146272974635121726990330511407),(206,1022615549661934649514323124294),(207,945896811412502722554310058062),(211,1607853794636169276),(212,38388006945228841804013597),(213,262462633466165444101101944862),(215,131402243891334),(219,37783101241484723672686624),(220,2535581007548732757490821440372753),(222,752701396206757848011262664733),(223,77379554359464781218594973),(224,6752283041383941660822),(225,1085469776657326242),(226,120410952949910),(229,314474552489441279634735104029),(231,10470203527),(232,1032479775680659593313728765972),(236,1711436585125814331),(240,11437260579666835742739),(248,113945944395045975534002214),(258,11363464595622852763668),(260,15053034108739421585474),(267,4237314471934693842528055072423750118110912543),(269,130870721258093759498174490),(271,314474552895139031673011953689),(274,106115154411670),(276,1040449724644516002),(280,940931148534693672577527119917),(286,1013398437381013534),(287,309519165776192828636427362333),(294,945882908765622169971827605551),(296,144295676237479092629783422816950273032236),(302,869295344537821319),(304,311992928758686608703401328670),(306,860288145685758111),(310,14093884491596093415511),(312,963856087936049173),(314,1148522919883980959),(318,279808000370424893023302664236),(320,3837202021298500706326),(322,131951194325124),(325,113945870734198511432958029),(327,9445818460806594437293),(329,4686036001856426573880),(330,2576098772038406225590269455310868),(332,981897979001733253),(335,886453928013460644046087569431),(338,13208440776058102145091),(339,933445177628094913627862581301),(342,896305396087570564),(346,131956026753228),(348,2271904730338006225373277352116270),(350,108203030288100962368938063),(351,1468220762757849094),(353,14020088513049400139836),(357,5829873724570430832665),(358,132506722082952),(359,1035945575865442438),(363,120960306020489),(367,8117490719426792824966),(374,160950945634271493906367774740),(376,933445177628144475216412164125),(380,15975452355225274540057),(381,37783433354930146722947097),(383,886442145340542829720847048774),(384,32040297616812779986280454),(388,703177750449056501326776868884),(390,7708078258839841491549495354630173),(395,127558852305022),(396,113945944521174806136946767),(398,2150170653798176453410861072367660),(399,9372026980913873797318),(402,123709488029855),(403,33854018585804027250196524),(408,13134644792563942072388),(414,118210453495967),(415,277330608654923736974124138512),(416,131956496613585),(418,1044962121035686024),(419,1148550411701723343),(423,309514328670826707031288946708),(430,1801489334743490578),(434,7261417112660377793911753280249916),(446,4612154423028761206809),(460,37781219506949420338094105),(466,1148550411634614448),(467,14093884496543895789647),(468,106389051208812818512216095),(470,1365185175439622160390),(497,9445881501853313941663),(502,1013430326641557663),(503,1013430876330262687),(508,314474553079777631738687561757),(510,118210788761747),(514,15436054633),(517,13134568223121590222872),(527,9408924972108949561510),(528,96718677547956825762471984),(540,519972560685190730473846523740230540312606),(542,131956228079773),(543,8523188488508103868440),(545,63473212939603218722903377767884488735),(546,11363757331797856657444),(554,117655328333910),(556,8855000142721428422680),(560,1711437685778645052),(561,9408911456361258516642),(566,1711473419906662507),(569,11437661403332273954866),(570,1148545463832207567),(577,1148550411634614491),(579,113945944534654265380479021),(582,1153061707239137463),(588,77380661380311127124476073),(593,1711436584253612092),(594,131956831232024),(602,869298643609600157),(603,14020097521898996146268),(604,9445818464106941382860),(615,14093884489946423025695),(617,140202162446495),(619,93091900048575593386844185),(627,93091014604860055328292869),(629,40047212550011432053880776452055957536),(632,1711436586065436741),(633,1751958533056086060),(635,9445881515601102094542),(636,126035128795207673676472340),(637,3514653),(638,3547445),(639,1860053722890649650),(641,3481873),(643,1769972931565568044),(645,3547417),(646,262470492037476332793191841836),(647,3547421),(648,93089686439286748240650260),(649,3547423),(650,1153045214363123871),(651,3252517),(652,3186983),(654,3252519),(655,32039854985043497856811012),(656,14499618272979467206722),(657,1783483730447679532),(658,19647332235249081842401300),(659,1819512527466643500),(660,1842030525603495980),(661,2271899778577775274351287710793772),(663,3350833),(665,129359674799147903906914324),(666,3121461),(668,15100780677),(669,4686035998006323879967),(670,3383607),(672,38388006882151508784439321),(675,3547447),(676,1787978535861379090),(678,14429905031),(679,47152719119399064267120669),(682,3837215535396253270048),(684,3547457),(689,3252551),(691,3285353),(692,3318087),(694,631415919036265032420110344324),(695,1878068121400131634),(697,1945622115810689074),(698,314473646274736963223181254703),(699,64681368659495298676523040),(704,4686036004056255397944),(705,100616455241791),(707,262472305979671133941301526556),(713,1143994578694602878),(716,3514721),(717,486445391383396408),(718,963850593599782998),(720,3416421),(721,3449189),(722,3481957),(723,3121511),(725,14429634631),(731,11363757329598631878681),(733,1148550411231936732),(734,80273342496792),(738,4686036004056255135800),(739,3481969),(740,1008886589873487968),(743,3837215534296473141280),(744,1148522920622260386),(745,85766269542453),(748,3121529),(749,1085494518889906311),(753,4686035992508094652447),(754,1085495068646211720),(757,15101173908),(762,314473646385435442613838397520),(763,3383655),(769,132506252222621),(770,1148541614736023735),(776,1801492083522560018),(783,468407350286786580),(794,4686036005155766779960),(797,9408852910117939150934),(801,869283245211238424),(806,12214280245),(807,9408924972108614082722),(808,1080985970789310621),(811,38388006927208945736409119),(812,126035128795207673676472356),(814,34894767858756870265132534910787480476180216758316),(817,13208620915095327490118),(823,314468204448125530483500245021),(824,981902929958592674),(829,38388006927208945669283871),(830,70126220901793329763860616),(831,127008694296791),(832,38387231988298772769931295),(833,2150128559605231334346751075393563),(836,968380035039019167),(837,3837215534296405893149),(838,314470321470415540720478142508),(840,519972560299795235629690440237428496515116),(842,28317776302989068642133190450579977017154502541316),(844,2576128490155799620174094440783916),(846,1008926177124515936),(849,421967749342159459622661977496996930535428),(850,15906611372),(851,38387896242220013063675951),(853,122060220588179),(854,121509860581509),(855,1376313),(863,869296994543542434),(866,140202431144086),(867,131951932645510),(870,1080982120351064196),(875,93091900048575592447320089),(880,1445725307562344510),(909,17114521807),(910,1157565304919687264),(914,869299743725289634),(915,1144037465621373086),(916,160950341060676716899353206806),(918,122060220391559),(923,14020088505352482988085),(946,1711436585125765173),(947,14093884496544566468639),(949,8456593494),(955,1720444885033271358),(956,14093884498192558907423),(957,1044962120431878255),(960,14093884498192760234015),(961,3416445),(964,1396149973036736534),(966,3383679),(971,13208364209916567396422),(973,945897415875457571913424764975),(977,56080864821272),(978,14093884498193834369086),(979,15827743316089871400992),(980,15503909014),(981,1720444885033402462),(982,1720444885033402430),(986,132506654990502),(987,126458870440032),(994,968383332164452484),(995,14020097521898996146236),(996,127557107761288),(997,3416373),(999,13758603411),(1000,7584161816),(1001,16106987544),(1004,14130498728525914570784),(1005,13208337187766362595375),(1006,3449209),(1009,14093884498193834369118),(1011,72846562326919316090921136),(1015,10939973686),(1017,4686036001856560807992),(1018,1391681012522254396),(1019,14020097521897922011165),(1020,13758603412),(1021,140202430685341),(1022,886453928013460644046087569414),(1023,314474552304843223513530892319),(1024,118209782268051),(1025,86867928686625),(1027,881445952805698035489740070933),(1028,38388006895683748747452445),(1029,11363464596172743024676),(1032,1711437685778513980),(1033,8855400994427634491478),(1034,9445818463007429730480),(1036,123152886472800),(1037,309521886043632802900539277344),(1042,7932987261437885997188),(1043,269902968640626434001976442908),(1044,8117414157133750182035),(1045,14020088513050473570349),(1047,14093884498192089227295),(1048,9445818464106941358256),(1049,14093884496544566927454),(1050,131956428578912),(1051,1387141674270367764),(1052,1144019871287582878),(1056,118210789040275),(1060,14429708423),(1061,14093884498192089145375),(1063,15435898904),(1064,140752589529248),(1065,703177750965524787600768081940),(1068,14020088513050473963580),(1070,13208765030283403370534),(1071,1711436584052031547),(1072,140200686051494),(1076,11363464597822077575188),(1077,15033098264),(1078,1044958821762605192),(1079,119860593524760),(1081,14093884498192089202719),(1082,1711436584052023325),(1084,15503966423),(1087,13134568226422474448964),(1089,80273342496855),(1090,13208337187768912502791),(1091,96718751605150747711701024),(1092,1153045214564942031),(1093,1720444884026351671),(1095,85772041625732),(1099,132504910086280),(1100,4685909879623765975069),(1102,1008926177124458592),(1103,1044962121573073032),(1106,96716463925153882997776413),(1107,132505782591621),(1108,14430101654),(1109,13208949690512576405571),(1111,160950945671164983153298505750),(1116,126035128795205474451865645),(1118,886463599641382996314285588558),(1121,140202431144134),(1122,14020088513050138124341),(1125,1010196854899879905402200621122),(1128,13134590746619634556964),(1130,14765236357),(1133,37782769078492557694197789),(1139,27918139448),(1140,500914421643819640010504582637496452988972),(1141,1711489362825150524),(1142,11437553313092724842521),(1145,1085491219013312672),(1151,59544208811002853518180408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533012,get4 s2533012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc01881bf0241 0x2421588590fe6 0x21cc1da85f90f06 0x184c120801b0c42) (w 0x189425882690c1e 0x486317826b0c62 0x213c0a78801087d 0x16f402b815c8267)) (q (w 0x189a09ac6131002 0x7dc0a7837110ba 0x4cc2a681350282 0x98c35f83730c42) (w 0x17ec05c86250c26 0x48431183ab0eee 0x18bc12082690c1e 0x486075826b0c62))) (q (q (w 0x78c468805d0c4d 0x21643f986af0062 0x138400487d30892 0x189425883730c46) (w 0x16843c186310c5e 0x18c41da88730bf2 0x16ac209405d8c5e 0x2e409a814103ee)) (q (w 0x1ddc3f985fb0d5e 0x6c2a686230756 0x99c02e884f0c42 0x183c31781210482) (w 0xfec135863104d2 0xb6205cc6250c4e 0x7dc21780b7091e 0x1ea411482c509c6)))) (q (q (q (w 0x17431080b90036 0x184c13382410242 0x176134860f04d6 0x130405bc22f0061) (w 0x2e6258805d0c36 0x186a090c40d109d 0x6f42c34133816e 0xc2c10483e50a5e)) (q (w 0x4cc2aa85c5050e 0x8c423380b906f6 0x15643c1863508d2 0x1fcc25785e10bae) (w 0x904314861d0242 0x12c402e861b01ee 0x4ce15380308173 0x186c07b861d095e))) (q (q (w 0x126c0eb8600826b 0xcec0f6835100de 0x188c2c3857b0c2a 0x14ac1f085210802) (w 0x204425184470616 0x1e0c28184cd118a 0x15442a985570f1a 0x6540d0846b050e)) (q (w 0x12c4314861d02d2 0x116c11784230c5a 0x50e200862480df 0x206c2f980d50435) (w 0x11142888143118a 0x36206ac22f03ba 0x2314408809b0802 0x17e42ac87830512))))) (q (q (q (q (w 0xc8c2dc84cd0bfe 0x18a406a83270a52 0x26e06d822f0962 0xe8c1f380a10c45) (w 0x179c079878d099a 0x12c40a188c51036 0xfac1ca40a1845e 0x17e42ac86590512)) (q (w 0xc8c2c684cd0bfe 0xc9c29482e305ca 0x26c30680a1088a 0x8bc31684b10c52) (w 0x102a04dc0db00de 0x8c40c185ed0b46 0xc8c2c340d5850e 0x133446284a30616))) (q (q (w 0x154c3c687830cb2 0xd8415780d50aa2 0x18a430e860d073e 0x356311822f0962) (w 0xe341c982b90999 0x3e42a887ff0f1a 0x51611784b1114a 0x7b4255808501a9)) (q (w 0x51430680a103ce 0x5f4132860f0a76 0x18a4309806f0136 0xc406d822f01ee) (w 0x17430d862d026a 0x1be05c82410c3a 0x9fc1c2821d01c5 0x126c19681ad10de)))) (q (q (q (w 0x3941aa8065023a 0x39c08088390c02 0x4ba032c0f30c36 0x1834032860f06a2) (w 0x7b406c8623010a 0x111c0a1838907d6 0x231440881b101e6 0x15643c182870512)) (q (w 0x1bc26585ff0bf2 0x108c018822f01b6 0x90431680b9026a 0x131402e861b01ee) (w 0x117409940658962 0x11f43e98635095e 0x3dc120861d00ca 0xe52032c05d0c36))) (q (q (w 0x12cc18285290b1a 0x231439b81d90366 0x175c2ac87830842 0x155440184af0bc2) (w 0x18a4018822f08b2 0x11f430985d102fa 0x183c312844911b6 0x3dc032863104f6)) (q (w 0x1f4c120805d0c36 0xdcc310406f88fa 0x107c1d282c50c46 0x184c30a814f0386) (w 0x1943188273109e 0x134204dc06f0c5a 0x11c03581af0792 0x136c031807500ee)))))) (q (q (q (q (q (w 0x6c4311860106aa 0xa1c07988030202 0x12bc2f085590aaa 0x2dc30788db0c1a) (w 0x17430d80f70482 0x9ec30985d104f2 0x1bc31680650c62 0x53c07540478136)) (q (w 0x1ae1bd83b880cb 0x3aa03ac43101d5 0x229c16d4077886a 0x2860b380ea8137) (w 0x72a05bc15101d5 0xecc12840b98756 0x8dc1c884c281ab 0x36e0b180ea81b3))) (q (q (w 0x1a72071c07705b9 0xe4218831108ea 0x114349864f0932 0x61c075846f09ba) (w 0xf5c1e8869c8073 0x42407c860e81cb 0x474165860c823b 0x4340828632823b)) (q (w 0x18040888608820b 0x43c0898622821b 0x4460a680ea821f 0x44e22784f10b35) (w 0xddc097c01b0e95 0x4d60b080ea8267 0x18ea0a1c3510681 0x2bc0554145878a)))) (q (q (q (w 0x3961e380e48157 0xaf2086c10f0219 0x1104236410f884a 0x25604a8298829b) (w 0x15d20a7c207090d 0xa8c28f415188d2 0x576069854e82b7 0x7420b0c0f90cdd)) (q (w 0x12c41264163845e 0x5a6107829482cf 0x3aa0b6c20f0371 0x73407541738392) (w 0x4f609e80ea82eb 0x3aa0bdc1d301d5 0x10cc075417d83aa 0x6160eb80ea8307))) (q (q (w 0x3aa02cc05901d5 0x52c075405380a6 0x15e02b80ea8297 0x3aa0afc15f01d5) (w 0x10ec32e40eb82ca 0x6360be80ea82cb 0x17dc23481790995 0xab420b418f8f1a)) (q (w 0x164c142846f062e 0x16f400d8078832b 0x52e0a584b480f3 0x9a43f781f9052e) (w 0x6520cbc1ef015e 0x16720cac28500ea 0x4d20d0c0791106 0x4d60c2806500ea))))) (q (q (q (q (w 0x1e20d1c3750e75 0x1c92015c02b1002 0x1e606d81fb027a 0xea20d2c4670f2d) (w 0x19443041ad866a 0x6c604981a0835f 0x6e61cb839d10dd 0xa2c12c8033042d)) (q (w 0x1e0c22e817f0fc6 0x12bc2ea878d0bae 0x2c40fc41bb8962 0xe8c1b741bd8222) (w 0x6fe3d487411066 0xbc42c081910c8d 0x20d439f84af0892 0xe8c3bc86e70d9a))) (q (q (w 0x1d0c388847d10f2 0x1d0421481ba8323 0xd8c0df87490322 0xb20c8c1870e22) (w 0x210405881a100ee 0x15340d88360805b 0x21c0ef81ea8163 0x6c60728668810f)) (q (w 0x1c6c22485810e95 0xe24356873f106a 0x6c20ddc47d11aa 0x1d043c688790322) (w 0x604257845d0baa 0xba438d874b0962 0xc7a0c8c7430e22 0x60422e87410306)))) (q (q (q (w 0x11243a18711098a 0x157400f41b188fa 0x1d0427980c10662 0x18240c181b501fa) (w 0x142c2d085c70916 0x175c2ee8333069a 0x89c16d87c90bc2 0x187c02484af046a)) (q (w 0x1b9c334808505be 0xf6417e82b30ff2 0xdac15a80990d9a 0x6c43a588c306e2) (w 0x1a4c2248191087a 0x1cbc0dd847d0e86 0x1cfc109837706ea 0xddc23e883506ee))) (q (q (w 0xe0c03f8360803f 0x14c02b869d0b92 0xb6416e834b0686 0x1c6c461869c8093) (w 0x19a42a080fd8e96 0xacc41280e50dce 0xb141d18049056e 0x108c3db87a910f2)) (q (w 0xddc1ba872f0d26 0x19a432b80fc8323 0xacc41280e50dce 0xb143d48693056e) (w 0xb1402488790746 0x3f621787a910f2 0xe0c1b0802901c5 0x38e02b809a8053))))))) (q (q (q (q (q (q (w 0x1cbc071802906d5 0xa72014c37706ea 0x66c02a40e384d6 0x1e5c14f81dd026e) (w 0x30426b86d70826 0x175428584fd0bee 0xb8402884af0bc2 0x19c4334834b01ea)) (q (w 0x1d0c34986c507b2 0x1d041fd8361010a 0x84c3a4819101fa 0x1cfc1ba872f0062) (w 0x15615d83770c8e 0x175410085f70cc5 0x1d2c3f984af0482 0xff41d182bb00aa))) (q (q (w 0x1724058807f0d56 0x3f43a083fb06c2 0xc410987490322 0x1b9c39f83750e5e) (w 0x774346405586ee 0x17dc1bc84d70f2e 0x175445382bb09fa 0xb8416e87410bc2)) (q (w 0x3f4257844f08a2 0x84c0c881a900ae 0x1cfc388803100aa 0x1cbc373854d00ee) (w 0xd203fc37506ee 0xc40c880358426 0x20a03fc07f0712 0xdc4338838506be)))) (q (q (q (w 0xacc412836f0b92 0x66e2a68693056e 0x66c3a4807f0e95 0xddc1ba872f0dce) (w 0x118c0b780ce80ff 0x1e5c1e7845b070e 0xa417082bb114e 0x17dc02a800b00ae)) (q (w 0x12bc01a85d50712 0x84c0c880fd0e82 0x1b9c2a684d30062 0x34c03b873f0d26) (w 0xd61bb83750e5e 0xb1401887b706f9 0x33e1bb83750e5e 0x33c1b8804906d5))) (q (q (w 0x1dc1ba872f006a 0x64430f403586ee 0x1fc018808b046e 0x94c34a4035806a) (w 0x1ce3a1871100e6 0x1cc0f0835b0d31 0x15bc4768113034a 0xdd425886a7029e)) (q (w 0x1e0c1bb87430e22 0x17dc02180230272 0xfec2a381db0baa 0x175c2d085e109fa) (w 0x2352011c20d095e 0x225c3a340738d5a 0x14c461801f0d3a 0x1cc34985c90f8a))))) (q (q (q (q (w 0xddc1ba872f0e36 0x15b2067c0310f9e 0x1c6c03988c30736 0x1a7406787488273) (w 0xdd4397871b0272 0x1552067c6230d26 0x91c292416f848e 0x1a741ea836c834b)) (q (w 0x6c636286930ce2 0x3720dac2370e91 0x106a07cc0f90d06 0x175a05bc2c9016e) (w 0x187c2578085015a 0xb1433e41bb840e 0xfc0b841bf8306 0x74208841308be))) (q (q (w 0x26436681410182 0x12ac0ef81fd10c2 0x142c27e85f703d2 0x1d0425785e10baa) (w 0x9ac33480f5037e 0x206430f86e709a6 0x1c4404581b50426 0xd8c31186470d26)) (q (w 0xfe01886fd08fa 0x90413783990cd1 0x123426a87490dce 0x1dc166869d079e) (w 0xc401f87470e3a 0x1c6c37e86230c8e 0x15418981b0807f 0x13f406082050132)))) (q (q (q (w 0x116c3cb85af0a16 0xb4416a84a1093e 0x14c02b80510576 0x1dc02c8609020e) (w 0x191c0da808b0e7e 0x1463118213019e 0xdc41b5889d0091 0x12603b871b1186)) (q (w 0x1edc02480510061 0x1c7401c817d0e82 0x1b340fe40398e8e 0x187c373826b0093) (w 0xc404581b51032 0xfc02b803908fa 0x1bf431180cf0c8e 0x188c0c888348073))) (q (q (w 0x191c0cd8034807f 0x239a01ac623019e 0x1cfc107844902c6 0x187c37380350e8e) (w 0x8b4311808b007e 0x1d2406786470072 0xd631180710062 0x1e943cd8255028d)) (q (w 0x170c2fc840f0822 0xe6258845d0b52 0xe8c07286570cd1 0xdb405385c8807f) (w 0x64407e40518e5a 0x15601882130e92 0xd4039807f0c8d 0x19a422187aa80ff)))))) (q (q (q (q (q (w 0x2a435581c50746 0xbcc1bc807f0b92 0x6242a681ef0e22 0x44c2ea878d07f6) (w 0x1edc25785d70f06 0x1cfc25887410426 0x22a2067c0350e96 0x1a743388343005a)) (q (w 0x198c344402d8d26 0x1aac42087270576 0xb4174807f0b92 0x12bc2ea85f7019e) (w 0xd40f7854d0e92 0x1d041fd87b70426 0xaec011407f8e7e 0xacc1a5874905b2))) (q (q (w 0xd43a580770e7e 0x178417c866881cb 0x1d2c01f84af00a2 0xa201fc213006a) (w 0x8c15d803f056e 0x1fc37380e50e92 0x1cfc02a87410f6e 0xc437e80350e96)) (q (w 0x7c16287408047 0x6a40c0864708ba 0x84c39f88350892 0xd43a587430e22) (w 0x8c3a4801f8e8e 0x4fa011c0710062 0x3ac06d817300f2 0x188a014c18300ca)))) (q (q (q (w 0x2fc3a440238046 0x8c01a874b017a 0x155201fc6230062 0x1d2400f822f0322) (w 0xd43a58249007e 0x188c0118031041e 0x1dc166802c807f 0x7c0c880fd019e)) (q (w 0x188c0118031041e 0x7e3a4803f0dce 0x1c2016c7d90995 0x22ba00fc623003e) (w 0x76c12480970176 0x1461178748807f 0x7c02c810d007e 0x8c10580350e96))) (q (q (w 0x8a01fc0310c46 0x9040fe405180a2 0x1ea43db855500ab 0x1642e4810d0152) (w 0xc4108805100ae 0x7c011803f0dce 0x61c00fc01f00a6 0x2840ac80da8047)) (q (w 0x1461138868807f 0x1e5c3d581790639 0x12c41fd868d0996 0x114409b840680e3) (w 0x8d422881a700f3 0x28613581bc80ff 0x14c03b81110319 0x2fe03b88148177))))) (q (q (q (q (w 0x3c00c80150341 0x5628a83cb001f 0xfdc1fa83970285 0xf241df800e8033) (w 0xf72067c8510032 0x4b425c8015065a 0x3da06dc8f307ee 0x12ec47440e58426)) (q (w 0x98207ac38b071e 0x3de02881e90fb6 0x3aa07ec17b0235 0x5ec02c80fd0296) (w 0x296052820081d7 0x11bc083c0650831 0x11d4007410d80ea 0x11623784dd008a))) (q (q (w 0x44e02980570329 0x11bc03a88310089 0x1342022c17d09ba 0x46e26d846f079a) (w 0x191a096c22710bd 0x4c0d0413782ba 0x3d2006c017001a 0x178427e883700a2)) (q (w 0x1b9a009c5dd0b8e 0x1f3c15a401786ee 0x3438d81390166 0x18341c8823e8167) (w 0x11c26c40f58c4e 0x13a427b414b8c5e 0x2ca0acc01b0e36 0x2ce027836f0ca2)))) (q (q (q (w 0x187431780f50c31 0xddc0ac808d0166 0x179a059c01b003e 0x189422480d9033a) (w 0x189c039806f0c1a 0x1b34252862d0c5e 0xdac15d836f0166 0x6c00f83770e36)) (q (w 0xddc00f40b38062 0x2ce43c80b2803f 0x4e43e287cf0ce1 0x3d6006871b00e6) (w 0x19d432985d30d15 0x5ba09cc6f30e12 0x18cc108822f020a 0x19b20acc63f0c7a))) (q (q (w 0x130417f86eb0d16 0x175412087830bee 0x41425785550bae 0x4161c882370422) (w 0x1e0c45c88750d45 0x2242f085d70a8e 0x81c30f84af011e 0x1b7c381870103b6)) (q (w 0x56411b8391020a 0x4dc33440898146 0x4e404486e70dfa 0x9d424784d88113) (w 0xb8401f813d07c6 0x29c3e282b700ae 0x26415d80f50112 0x1dc1b7804f06d6)))))))) (q (q (q (q (q (q (q (w 0x186201fc00d0166 0x19341408017802e 0xdbc04c84d50482 0x21e4059803f09ba) (w 0x22604f8068807f 0x213a01fc03f0061 0xfc05984050322 0x1d2201fc8790062)) (q (w 0x123c26a406d80da 0x23e1bb80470296 0xd2053c4dd01c5 0x15c170806d011e) (w 0x13c35581a1056e 0x6c01f80b300ee 0xfc1e2801e807f 0x10f43638360803f))) (q (q (w 0x1b630f8618809f 0xb7c2a6822f010a 0x3c1d0861b0ff2 0x3401f83d5079e) (w 0x13ec0d680f8811f 0x13e4299824b0b2e 0x2ce1c8822f069e 0x21431280ad11cd)) (q (w 0x8bc1c881b70166 0x18b4314861b0c1a 0x3c17e862f011e 0x187401f83d5079e) (w 0xf6430787d301ca 0x15400b408f807e 0x213c306815d11b6 0xb64162836901ea)))) (q (q (q (w 0x186c03b82b30696 0x394047862f0c1e 0xf3c00783d9078a 0x56a00bc03f07aa) (w 0x101c0d681e510a6 0x143c2d185990662 0x3642f985ed0be2 0x189c312844907f6)) (q (w 0x15c11b8391037e 0x13c024860d003a 0xbf432680a104d6 0xf643078629011a) (w 0x3c00b862f0566 0x3401f83d5079e 0x189c00987a6803b 0x8d40c183330bbe))) (q (q (w 0x187c3e482db095e 0x214363861900a6 0x2543fc80f50162 0xacc04683a30742) (w 0x3c30e80170c5e 0x7401f83d5079e 0x13e0dd86248027 0x112425785d901b1)) (q (w 0x74009860d0c4a 0x1f4c00b862f011a 0x29c11b806c8027 0xd84092860d010a) (w 0xb64352805901ea 0xa3c05f8121059a 0x189c03b82b30696 0x4c26e817d008a))))) (q (q (q (q (w 0xf641e280170c5e 0xfc1ea83cf001e 0xd3407a82da8027 0xacc300860d00b2) (w 0x3c307810301f6 0xf541e783d90026 0x4e00f8031007e 0xc3c16b82df111d)) (q (w 0xb7416c804d00ae 0x3415982c50f52 0xf140098034802f 0x4ec0434013807e) (w 0x7e1bc800e803b 0x40c11280af0c1d 0x3f414b860102e6 0x186c079861900ba))) (q (q (w 0xfe0ee82ec806b 0x8b40ed809d0e51 0x9940fe4045841e 0x1b84144404d801a) (w 0x17dc3c6807080ab 0x21e159800e80db 0x3a2046c115032d 0x3401b408f8186)) (q (w 0x2bc0b9804c806f 0x16c19f404d811a 0x37c1d380c70606 0x143c3c6825b01ba) (w 0x17cc2f381cb1012 0x8dc3fb84b10756 0x2363fa820480b7 0x25611382350a45)))) (q (q (q (w 0xadc17982c10135 0x19c2039c07300ae 0x340e0409b801a 0x1060068040813b) (w 0x6fa050c00d01d5 0x3401440a7801a 0xa607d80b8801b 0x17fc2a3847306e1)) (q (w 0x2be12c82c50f02 0x21b2058c39d001d 0x19b2059c2af00b2 0x2e63a086eb064a) (w 0x8dc26b85350f8d 0x30e089800c817f 0x36a06cc1430315 0x36e2708351019e))) (q (q (w 0x12c44088827097d 0x276032809c81bb 0x37e29c80c90341 0x82071c4df019d) (w 0x18a401040e98216 0x972010c6310c32 0x32606481a10222 0x14e02b80530341)) (q (w 0x202a075c3ed001d 0x3d60ed81e9075a 0x3e6307853b0c5d 0x12e16c804b059d) (w 0x28c29183010111 0x51c208408983de 0x6cc24080fd881e 0x3de25580f70842)))))) (q (q (q (q (q (w 0x68202fc05f03d1 0x1c39e41039052 0x1b9400986f4800f 0x57c0a9802a820b) (w 0x19403a817d031a 0x1d8400987328057 0x1844172819e80eb 0x209c096410b8a92)) (q (w 0x4c33b41118eca 0x4c37d41138cce 0x4c3a541158e16 0x4c39541258e5e) (w 0x9c02f412d8e1a 0x8440774027846a 0x14341f2888681df 0x12c41d3838b0d22))) (q (q (w 0x81c0a784ae826f 0x1fe1fd807e8273 0x1cc2061c8010185 0x1cf209dc7570026) (w 0x1fe400741338266 0x1dc209ec3d707a2 0x8a0a3c7390026 0x29a0a5c3770036)) (q (w 0x1c34162884100a6 0x14a051c0a30e32 0x3a0a9c00d1002 0x21e41eb83d1002e) (w 0x3663fd80d8802f 0x3f43fe8467057d 0x141c28d85270ad2 0x57600d870c82b3)))) (q (q (q (w 0x52097c013025d 0x68a00ac01910a2 0x661bb87490036 0x19140afc183002d) (w 0x19420b7c6330c96 0x4c322413d827a 0x19406141718caa 0x2a4066809a8187)) (q (w 0xe3c465409b9082 0x178427e80268153 0x52013c5d70f06 0x1cbc39e84df0232) (w 0x33608a8113025e 0x2220b9c6030df5 0x15240bcc0010006 0x14a429181270ae6))) (q (q (w 0x14f43c680f11116 0x13f4226847f071a 0x2fc30f808d0a62 0x84c11b85b705f6) (w 0x194205fc1db0962 0x192c3368733078e 0x61e00d873082f7 0x27c034803d0181)) (q (w 0x151c28585230112 0x12bc0c085e108ca 0x61c224842b09ce 0x84c0288837046a) (w 0x61a01ec1db0146 0x2261bb80230856 0x191433388d50205 0x116c0c1841b058a))))) (q (q (q (q (w 0x50401d81810712 0x1a40a48449096e 0x147407980bd030e 0x1e0c0788523007a) (w 0x884113854709fa 0x4e42f085d70baa 0x5ec04484af0c3e 0x28c10981db017e)) (q (w 0xddc01180190962 0x2e4399403d88fa 0x2260a5873080d3 0x14a43bb859500d5) (w 0x1194113878d0356 0xc642e285d5004e 0x10ac25785810302 0x84c01e80890892))) (q (q (w 0x6406684b10146 0xc048403d86ee 0x4ac28c857306ba 0x10b42d985b10ace) (w 0x16fc0bc810a8007 0x14a4291816b0ae6 0x94c001845107fe 0x14f43c680f10872)) (q (w 0x14c427e830b071a 0x16dc17d861f011a 0x12c40518213046e 0x5cc0b7400383b6) (w 0x1ae1bb80230036 0x52c37d80090dc9 0x18403580030113 0x33400c8023007a)))) (q (q (q (w 0x57c397400386ee 0x3a01ec7410cd2 0xe7c2f583ef0196 0x1914333823d00d7) (w 0x214045803d0036 0x8a001c3770006 0xa940c08449030e 0x12bc2ea85f708ba)) (q (w 0xf606682130852 0x199c03b811901b5 0x184011801b0df6 0xc00c8377007a) (w 0x6c39a400386ea 0xc3a18375007b 0x400e400386ee 0x49c28b856f0a92))) (q (q (w 0x44421585290a46 0x17fc41584af0ece 0xedc3e587830baa 0x14fc29e85470762) (w 0x96447685410732 0x6258821303b6 0x1cbc373806502a5 0x6a200ec7410dfa)) (q (w 0x41a046c4490856 0x6c39986e50306 0x1124215818108b6 0x84c000801d030e) (w 0x28c00183770032 0x2460be87e68003 0x24404fc01b0df5 0x108c22d83510123))))))) (q (q (q (q (q (q (w 0x17fc25787ad0046 0x23b429e85470baa 0x7205cc21304b2 0x403080b90112) (w 0x600183770032 0x20ac45581571065 0xa2c3c185f70f1a 0x5fc25785d70baa)) (q (w 0x12c423e845d0852 0x1eb422d8090803b 0x96447685470bfe 0x27a044c35100ee) (w 0x8c044807d0012 0x84c000801d00c2 0x600183770032 0x9c411b84550c3d))) (q (q (w 0x1cf4071811f0c8a 0xddc00c8125025e 0x30c0d7873c8007 0x1a030c003020a) (w 0x49408a80610036 0x112409d406186ee 0x1914138823700be 0x84c097873d006e)) (q (w 0x11f41bb81250032 0x13f43c18003020a 0x10a425785e10bae 0x4c09940038426) (w 0x18403a8003000e 0x1d0a000c001022a 0x61bb8001007a 0xe02583bf010d)))) (q (q (q (w 0x7a2000c3750001 0x58c077802701ee 0x178427e8559045e 0x1e0c0a685d50bee) (w 0x1e21482830bae 0xb201ec11700d5 0x93c340847f090a 0x8bc10980ff043e)) (q (w 0xf4138402d8962 0x186042801b0cce 0xdd40008019005a 0x115447f813a805b) (w 0x5c4097839f06c2 0x8bc1bb8213005a 0x2141ba80190002 0xedc06e402d8116))) (q (q (w 0x10ec02a87830762 0x34410f824f0aa6 0x22c117821301fe 0x5142dd406b8962) (w 0x51c1cf873d0bd6 0x1840358171025e 0xddc00c80a3005a 0x22c04283750002)) (q (w 0x5740358060805b 0x641bb800106ea 0x109c409817680c3 0x51409d82af0b76) (w 0xe7c39e85eb06c2 0xb40308171025e 0x411783770426 0x22c04283750032))))) (q (q (q (q (w 0x372016c3770046 0xec41db878302ba 0x87c0b485530876 0x186117821301a2) (w 0x1dc1a882cd01d5 0x541f7805309ca 0xe7c01e81170126 0xa0c00d86450cce)) (q (w 0x59200ac061098a 0x1e0c0f681310802 0xfc1d8878d0f96 0x1ffc2a885530616) (w 0x87c127816902c2 0x12c4117821301a2 0xdd40c3403f8212 0x1ae076838680c3))) (q (q (w 0x8040ba824109d5 0x84c007806b013a 0x8bc08483f300ca 0x41ba802d002a) (w 0x13aa035c01906ee 0x15c24880ab0b06 0xfc403582cd0832 0x1ce41a887b50306)) (q (w 0x1941098061011a 0xfc00d866700d2 0x8bc084809700fa 0x4016801502ba) (w 0x1ae1ba801906ee 0xb3402b80ab0401 0xf0402a800f0482 0xe5c05840878746)))) (q (q (q (w 0x1ed4043806b0113 0x194030808d0e72 0x12c410980690306 0x8bc084809700fa) (w 0x5401f801b0cce 0xb41ba815d06ee 0x1b201fc0190002 0xe341c985d5048a)) (q (w 0xa4c257857700fe 0x1cc4258822f084e 0x574109801b007e 0x5408480970066) (w 0x4117802d06ee 0xddc01183750032 0x16ec1a38088802b 0x2cc303402380ee))) (q (q (w 0x1124215816d02ee 0x4ec00d822f0426 0x400c80338306 0x49400d8739005a) (w 0xfe1ba801506ee 0x10a4257861f000d 0x8c39c803f00ea 0x8bc1098113079a)) (q (w 0x1cf401680190002 0x541bb81250036 0xacc0a2400786ea 0xd1c011810d0096) (w 0x12e00d807706a2 0x7a4030c4ab01f9 0x90c27e85f704fa 0x9c1c683930326)))))) (q (q (q (q (q (w 0x236c2e785e10baa 0x1d421484af005e 0x4140258739007e 0x6c39e8007008a) (w 0xb400c822f0426 0x54092812d0ed6 0x4084837706ea 0x12c0198738800f)) (q (w 0x199c07f81a5020a 0x6c39e822f01b2 0x7a42408060805f 0x90c27e81630bee) (w 0x175c2ea80270366 0x12bc2e785770bc2 0x1ce401780750852 0x3fc0d281050096))) (q (q (w 0x6c39e80d90cce 0x5c43b5822f0426 0xb400a8125000e 0x641bb800106ea) (w 0x1e340c781368003 0xe3c2f085d50ab2 0xfec14984af00fe 0x189400b8627109e)) (q (w 0x18a430e821101f2 0x18c4258862d00ee 0x400d86230026 0x5619e864c800f) (w 0x1dc00b884f095e 0x17b43ee80198002 0x4c318860d0fee 0x1ec07a40278002)))) (q (q (q (w 0x13f42fb804309fe 0x17541fd861f0a8e 0x64313884f0bc2 0x19340ed8625002e) (w 0x9c069804d0c32 0x18c4258862d00ee 0x186c00d86230026 0x201a013c001000e)) (q (w 0xfec02d84af088e 0x116c313884f0936 0x168c30c87ab0056 0xccc12c878d0fba) (w 0x3ec40485e70bda 0x18743fb83910052 0x186c0be80770c52 0x9c30783ab000e))) (q (q (w 0x4c318801b0c46 0xa6000862d0c4a 0xac30c81db015d 0x183c31180130c62) (w 0xb0c038402b8002 0x9543c185f70f1a 0x1fcc2eb85d5089e 0x213c257807f0b8a)) (q (w 0x18a430e802b0c4e 0x188c30783ab0962 0x431280130c62 0x24c3e7809a805b) (w 0x19342a6802f8342 0xa43068073005a 0x1c30d801b0c5a 0x7a003c0270002))))) (q (q (q (q (w 0x126c038834b0686 0x12f422d8447089e 0xe9c2b180a9117a 0x17dc3c680950a52) (w 0x17540a883fb0f06 0x1864313884f0bae 0x187402680170032 0x18c425880770c52)) (q (w 0x89c11a86210026 0x186c0be82370c1a 0x5e0008625045e 0x19c049808f0105) (w 0x5640d08601110a 0x144c2fb80bb0142 0x186401a824104b6 0x19ec3f985e10baa))) (q (q (w 0x189c42783fb095e 0x186c03b86290056 0x183c1d580730c4a 0x188400986310c46) (w 0x2ec01740198002 0x1cc00b80190c9a 0x8d411086230c42 0x1834117861b044e)) (q (w 0x6c0038001046e 0x18bc000862d0c42 0x23431240078002 0x431080130c62) (w 0x4306862f000e 0x5c00a80e4802f 0x188200ac0010c42 0x12ba00cc0010036)))) (q (q (q (w 0x1e2429e85d50fa6 0x6e30c82590132 0x29c31383f90c5d 0x11f402480570756) (w 0x226430d805d000e 0x183c30680190c46 0x18840098631002a 0x5600080170c9a)) (q (w 0x5409e88490d8d 0x4310800708fa 0x210400d87a8802b 0xb140a1889f00a6) (w 0x4c31881830cfe 0x54307800708fa 0x18ba00bc0010c42 0x5c00dc627003a))) (q (q (w 0x188400986310c52 0x400a860f000e 0x420687a2802f 0x5043bd84ce803b) (w 0x12bc2ea81f10f1a 0xb1400e82590fa6 0xeac003847d0306 0x5430780170c46)) (q (w 0x431080130c62 0x4c31886290036 0x5430780070c42 0xfa42fa40178002) (w 0x18bc25884490252 0x4c31886290c3a 0x189c25286250c42 0x6431183ab001a))))))))) (q (q (q (q (q (w 0x193402e804900ae 0x54307801701ca 0x4c318800708fa 0x682003c0010c42) (w 0x14c2f285db056e 0x11c052400d80ee 0xb34007401380ca 0x18041f68059068a)) (q (w 0x18a401080e901e6 0x18641a884c500ee 0x4317800d0026 0x5632180da8027) (w 0x4c30680930079 0x1dc07380150c36 0x188c0038363001a 0x4fc09a40138002))) (q (q (w 0x384300806300b2 0x2040798101023a 0x8bc02a81b9016a 0x186c3da8201049e) (w 0x18640048065008e 0x4c30783b50bc6 0x188c006800b0022 0x18bc258847d06c6)) (q (w 0x1c1b98001000e 0x6143e781228017 0x341a3800f019e 0x136c08d8041074a) (w 0x18c443580770906 0x2e00080070016 0x1c402880d7110d 0x4314861d071a)))) (q (q (q (w 0xec0428004801b 0x3430680df007a 0x2044462860f089e 0x186c417822f02ce) (w 0x1564314861d0012 0x17dc3c185e109fa 0x168403c85d50f1a 0x12c41fd84af0bae)) (q (w 0x3d2002c0010c5e 0x5430d822f061a 0x18640ed884b0086 0x18a42588155000a) (w 0x18941fd862f08fa 0x1e0c2f084fd0a8e 0x17543c685f70bae 0xd8c3118121095e))) (q (q (w 0xd1c00140058002 0xd4400286310046 0x1dc00383630c46 0xdcc000800b0c4e) (w 0x1bc0fd4003800e 0x4001862d0c5e 0x1124312400580ca 0x18a430e845d0302)) (q (w 0x1294313862f0c5a 0x2e0008003000a 0x1124056808502c5 0xc3168625045e) (w 0x12bc2eb80010c5e 0x2b4042805e801b 0x8dc31287830892 0x3430d80370c1a))))) (q (q (q (q (w 0x13f42eb862d0c5e 0x1425284af0bc2 0x400586310006 0xf405b86c6800b) (w 0x212c0c0860f08b6 0x1e3408f80e30c62 0x8dc2ea861b0c1a 0x11240dd84af001a)) (q (w 0x18740c186250fa6 0x18bc001862d0c52 0x40028619000e 0x66414580d48017) (w 0x11743f1826d029e 0x18a430e817f0962 0x17740ed80010c5e 0x1e342fb85e10a8e))) (q (q (w 0x13a008c4af0baa 0x38c08f860d046e 0x18c4317800d0c36 0x2c31384a50022) (w 0x18b431180050c32 0xdcc00080070006 0x1f440044003800e 0x400180e50c9a)) (q (w 0x11c03281fa800b 0x431780030c9a 0x11842d383648017 0x17bc475400d8892) (w 0x3c2d283c91112 0x3e15782b310fe 0xd840e780b503f9 0xdc02384c30712)))) (q (q (q (w 0x3c071811908fa 0x24224860509be 0x189c00180e50c9a 0x18bc1b180050016) (w 0xc22007c001000e 0x31c06240118726 0x56c1ab83af0966 0x101c01281e50022)) (q (w 0x17dc2d1810f0662 0x179c2f685f10a1e 0x3cc321800f0be6 0x18c401b80e30c1a) (w 0x1423e8629001a 0x1124005862707f6 0x39432686230012 0x4003862f0006))) (q (q (w 0x18c401c860e801b 0x14e401b85a10192 0x78c11a860d080e 0x11f41038629046e) (w 0x2c31383fb000a 0x39432680090892 0x34000862f0006 0x431280010c46)) (w 0x18800706e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2533012 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1393 u89 89) u123 123),Z2554,(R Z3895 u76 76)⟩,⟨(R u65 Z443 65),Z1605,Z2863,Z3986⟩,⟨Z785,(R u37 Z1907 37),Z3375,Z4072⟩,⟨(R u21 Z1078 21),Z2299,Z3722,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1500,(R (R Z2646 u113 113) u123 123),(R Z3930 u76 76)⟩,⟨Z522,Z1659,Z2911,Z4008⟩,⟨Z823,(R u37 Z1971 37),Z3519,Z4094⟩,⟨(R u21 Z1145 21),(R u106 Z2373 106),Z3776,(R u21 Z1145 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1553,(R u37 (R u21 Z2720 21) 37),Z3947⟩,⟨Z586,(R u100 Z1796 100),(R (R Z3181 u58 58) u64 64),(R Z4030 u20 20)⟩,⟨Z936,(R u100 Z2042 100),Z3575,Z4134⟩,⟨Z1214,Z2412,Z3826,Z1214⟩⟩,⟨⟨Z286,Z1579,Z2813,Z3966⟩,⟨Z719,(R (R u100 Z1870 100) u108 108),Z3310,Z4051⟩,⟨Z1038,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3641,Z4153⟩,⟨(R u57 Z1251 57),(R u44 Z2436 44),Z3864,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1400,(R Z2565 u58 58),Z3909⟩,⟨Z465,(R Z1629 u64 64),(R Z2881 u64 64),Z3991⟩,⟨Z789,(R u37 Z1912 37),Z3412,(R Z4077 u126 126)⟩,⟨(R u21 Z1085 21),Z2329,Z3745,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1510,(R u60 Z2652 60),(R Z3934 u76 76)⟩,⟨Z554,(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),(R Z4014 u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),Z3525,(R Z4100 u126 126)⟩,⟨(R u85 Z1166 85),Z2391,Z3786,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1560,Z2764,(R Z3953 u114 114)⟩,⟨Z645,(R u100 Z1801 100),(R (R Z3232 u59 59) u64 64),(R Z4036 u90 90)⟩,⟨(R Z959 u20 20),(R u100 Z2048 100),Z3596,(R Z4139 u126 126)⟩,⟨Z1219,Z2416,Z3830,Z1219⟩⟩,⟨⟨(R Z347 u69 69),Z1585,Z2824,Z3972⟩,⟨Z746,(R u101 Z1889 101),(R (R Z3316 u124 124) u126 126),(R Z4057 u114 114)⟩,⟨(R u21 Z1044 21),Z2214,Z3649,(R Z4159 u126 126)⟩,⟨(R Z1311 u58 58),(R u44 Z2446 44),Z3874,(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u60 Z1407 60),(R Z2616 u59 59),(R Z3920 u76 76)⟩,⟨(R Z481 u42 42),Z1640,Z2894,Z3999⟩,⟨Z796,(R u101 Z1934 101),Z3465,Z4085⟩,⟨(R u85 Z1111 85),Z2345,Z3753,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1515,Z2680,(R Z3939 u76 76)⟩,⟨Z558,(R (R Z1734 u36 36) u42 42),(R u57 Z3106 57),(R Z4018 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2009,Z3563,(R Z4125 u114 114)⟩,⟨Z1182,Z2398,Z3793,Z1182⟩⟩,⟨⟨Z141,Z1565,Z2771,Z3957⟩,⟨(R Z666 u69 69),(R u100 Z1848 100),(R (R Z3258 u123 123) u125 125),(R (R Z4042 u90 90) u114 114)⟩,⟨Z972,(R u100 Z2054 100),Z3614,(R Z4143 u114 114)⟩,⟨Z1223,Z2421,Z3841,Z1223⟩⟩,⟨⟨Z378,Z1591,Z2838,Z3976⟩,⟨Z763,(R u101 Z1894 101),Z3322,Z4061⟩,⟨(R u85 Z1064 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3665,Z4164⟩,⟨(R Z1363 u59 59),(R Z2482 u108 108),Z3878,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1452 21),(R (R Z2642 u113 113) u123 123),(R Z3924 u76 76)⟩,⟨Z512,(R Z1654 u92 92),Z2907,Z4003⟩,⟨Z813,(R u37 Z1960 37),Z3498,Z4089⟩,⟨(R u21 Z1141 21),Z2359,Z3762,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1520,Z2700,(R Z3943 u20 20)⟩,⟨(R Z563 u76 76),(R u106 Z1756 106),(R u57 Z3118 57),(R Z4025 u20 20)⟩,⟨Z903,Z2025,Z3569,Z4129⟩,⟨Z1202,Z2404,Z3817,Z1202⟩⟩,⟨⟨(R u100 Z186 100),Z1572,(R (R Z2804 u114 114) u126 126),Z3962⟩,⟨Z687,(R (R u100 Z1865 100) u108 108),(R (R Z3263 u123 123) u125 125),(R Z4046 u90 90)⟩,⟨Z988,(R u57 Z2080 57),Z3619,Z4148⟩,⟨Z1231,Z2427,Z3860,Z1231⟩⟩,⟨⟨Z406,Z1597,Z2856,(R Z3982 u20 20)⟩,⟨Z780,(R u101 Z1901 101),Z3331,Z4066⟩,⟨(R u85 Z1073 85),Z2276,Z3689,(R u85 Z1073 85)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2487 u108 108),Z3882,(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1395,Z2560,Z3898⟩,⟨(R (R Z455 u89 89) u105 105),Z1606,Z2866,Z3987⟩,⟨Z786,(R u37 Z1909 37),Z3395,Z4073⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3724,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1501,Z2647,(R Z3931 u76 76)⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z4009⟩,⟨(R Z824 u76 76),(R u37 Z1972 37),Z3521,Z4095⟩,⟨Z1154,Z2382,Z3778,Z1154⟩⟩,⟨⟨(R u1 Z103 1),Z1556,(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z618,(R u100 Z1797 100),(R (R Z3184 u58 58) u64 64),(R Z4033 u20 20)⟩,⟨Z954,(R u100 Z2043 100),Z3577,Z4135⟩,⟨Z1215,Z2413,Z3827,Z1215⟩⟩,⟨⟨Z287,Z1580,Z2814,Z3967⟩,⟨Z720,(R u37 Z1873 37),(R (R Z3311 u124 124) u126 126),Z4052⟩,⟨(R Z1039 u92 92),Z2170,Z3642,Z4154⟩,⟨Z1299,Z2437,Z3866,Z1299⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u60 Z1401 60),(R Z2566 u58 58),Z3913⟩,⟨Z471,(R Z1631 u64 64),(R Z2885 u64 64),Z3992⟩,⟨Z791,(R u37 Z1913 37),Z3439,Z4078⟩,⟨(R u85 Z1104 85),Z2332,Z3746,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1511,(R u60 Z2658 60),(R Z3935 u76 76)⟩,⟨Z555,(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),Z4015⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),Z3540,Z4101⟩,⟨(R u85 Z1168 85),Z2392,Z3787,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1561,Z2767,Z3954⟩,⟨Z648,Z1808,(R (R Z3233 u59 59) u64 64),(R Z4037 u90 90)⟩,⟨Z967,(R u100 Z2049 100),Z3608,Z4140⟩,⟨Z1220,Z2417,Z3833,Z1220⟩⟩,⟨⟨(R Z352 u69 69),Z1586,Z2826,(R Z3973 u114 114)⟩,⟨Z747,(R u101 Z1890 101),Z3317,Z4058⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3651,Z4160⟩,⟨(R Z1312 u58 58),(R u44 Z2448 44),Z3875,(R Z1312 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u60 Z1410 60),(R Z2618 u59 59),(R Z3921 u76 76)⟩,⟨(R u106 Z492 106),Z1641,Z2896,Z4000⟩,⟨Z797,(R u101 Z1939 101),Z3467,Z4086⟩,⟨(R u21 Z1131 21),Z2349,Z3756,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1516,(R u100 Z2683 100),Z3940⟩,⟨(R Z559 u76 76),(R u106 (R u100 Z1749 100) 106),(R u57 Z3111 57),(R Z4020 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3564,Z4126⟩,⟨Z1191,Z2399,Z3794,Z1191⟩⟩,⟨⟨(R u100 Z177 100),Z1566,Z2776,(R Z3959 u126 126)⟩,⟨Z671,(R u100 Z1850 100),(R (R Z3259 u123 123) u125 125),(R Z4043 u90 90)⟩,⟨Z982,(R u100 Z2055 100),Z3615,(R Z4144 u114 114)⟩,⟨Z1225,Z2424,Z3854,Z1225⟩⟩,⟨⟨Z402,Z1592,Z2840,Z3977⟩,⟨Z777,(R u101 Z1895 101),Z3325,(R Z4063 u126 126)⟩,⟨(R u85 Z1065 85),(R u60 (R u44 Z2229 44) 60),Z3666,(R Z4167 u126 126)⟩,⟨(R Z1364 u59 59),(R Z2483 u108 108),Z3879,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1470,(R Z2643 u113 113),(R Z3925 u76 76)⟩,⟨Z515,(R Z1655 u92 92),Z2908,Z4004⟩,⟨Z817,(R u37 Z1961 37),Z3500,Z4090⟩,⟨(R u21 Z1142 21),(R u106 Z2362 106),Z3763,(R u21 Z1142 21)⟩⟩,⟨⟨Z88,Z1529,(R u37 (R u21 Z2710 21) 37),(R Z3944 u90 90)⟩,⟨(R u44 Z569 44),Z1765,Z3178,(R (R Z4026 u20 20) u114 114)⟩,⟨(R Z906 u20 20),(R Z2032 u36 36),Z3570,(R Z4131 u126 126)⟩,⟨(R Z1204 u20 20),Z2406,Z3820,(R Z1204 u20 20)⟩⟩,⟨⟨Z261,Z1573,Z2806,(R Z3963 u20 20)⟩,⟨Z689,(R (R u100 Z1866 100) u108 108),Z3298,(R (R Z4048 u90 90) u126 126)⟩,⟨Z1021,(R u57 Z2083 57),Z3620,Z4149⟩,⟨(R u57 Z1239 57),Z2432,Z3861,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z415 1),Z1598,Z2858,(R Z3983 u90 90)⟩,⟨Z781,(R u101 (R Z1904 u69 69) 101),Z3337,Z4069⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2278 37),Z3690,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z2490 57),Z3883,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1397,(R Z2562 u58 58),(R Z3901 u90 90)⟩,⟨Z459,Z1608,Z2872,Z3988⟩,⟨Z787,(R u37 Z1910 37),Z3399,Z4074⟩,⟨(R u21 Z1081 21),(R u101 Z2317 101),Z3739,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1504,Z2648,(R (R Z3932 u76 76) u114 114)⟩,⟨Z550,(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z4010⟩,⟨(R Z825 u76 76),(R u101 Z1985 101),Z3522,Z4096⟩,⟨(R u85 Z1156 85),Z2385,Z3780,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1557,(R u101 (R u85 Z2742 85) 101),Z3951⟩,⟨Z621,(R u100 Z1799 100),Z3211,(R Z4034 u90 90)⟩,⟨Z956,(R u100 Z2044 100),Z3578,Z4136⟩,⟨Z1216,Z2414,Z3828,Z1216⟩⟩,⟨⟨Z288,Z1583,Z2815,Z3968⟩,⟨Z723,(R u37 Z1879 37),(R (R Z3312 u124 124) u126 126),Z4055⟩,⟨(R Z1040 u92 92),(R u44 Z2175 44),Z3644,Z4155⟩,⟨Z1302,Z2439,Z3868,Z1302⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u60 Z1404 60),Z2594,(R Z3918 u76 76)⟩,⟨Z473,(R Z1632 u64 64),Z2890,Z3997⟩,⟨Z793,(R u101 Z1932 101),Z3456,Z4083⟩,⟨(R u85 Z1106 85),Z2339,Z3749,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1512,(R (R Z2670 u20 20) u36 36),(R Z3936 u76 76)⟩,⟨Z556,(R u101 (R u65 Z1698 65) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4016⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),Z3550,Z4102⟩,⟨(R u85 Z1170 85),Z2394,Z3789,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1562,Z2768,Z3955⟩,⟨Z651,Z1811,(R (R Z3234 u59 59) u64 64),(R Z4040 u90 90)⟩,⟨Z970,(R u100 Z2050 100),Z3610,(R Z4141 u114 114)⟩,⟨Z1221,Z2418,Z3835,Z1221⟩⟩,⟨⟨Z376,Z1588,Z2829,Z3974⟩,⟨Z751,(R u101 Z1891 101),Z3318,Z4059⟩,⟨(R u85 Z1060 85),(R (R Z2218 u105 105) u108 108),Z3661,Z4161⟩,⟨(R Z1314 u58 58),(R Z2459 u64 64),Z3876,(R Z1314 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 Z1413 60),(R Z2619 u59 59),(R (R Z3922 u20 20) u76 76)⟩,⟨(R u106 Z503 106),Z1646,Z2903,(R Z4001 u114 114)⟩,⟨Z806,Z1957,Z3488,(R Z4087 u114 114)⟩,⟨(R u21 Z1133 21),(R Z2351 u42 42),Z3757,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1518,(R u100 Z2692 100),Z3941⟩,⟨(R Z560 u76 76),(R u100 Z1751 100),(R u57 Z3112 57),(R Z4021 u20 20)⟩,⟨Z883,Z2019,Z3566,Z4127⟩,⟨Z1192,Z2401,Z3797,Z1192⟩⟩,⟨⟨(R u100 Z180 100),Z1569,Z2795,Z3960⟩,⟨Z672,(R u100 Z1851 100),(R (R Z3260 u123 123) u125 125),(R Z4044 u90 90)⟩,⟨Z983,Z2057,Z3616,(R (R Z4146 u114 114) u126 126)⟩,⟨Z1226,Z2425,Z3858,Z1226⟩⟩,⟨⟨Z403,Z1595,Z2849,(R Z3979 u126 126)⟩,⟨Z778,(R u101 Z1896 101),Z3327,Z4064⟩,⟨(R u85 Z1066 85),(R u60 (R u44 Z2233 44) 60),Z3668,(R u85 Z1066 85)⟩,⟨(R Z1365 u59 59),(R Z2484 u108 108),Z3880,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1475 85),(R (R Z2644 u113 113) u123 123),(R Z3926 u76 76)⟩,⟨Z518,(R Z1657 u92 92),Z2909,Z4006⟩,⟨Z818,(R u37 Z1969 37),Z3501,Z4092⟩,⟨(R u21 Z1143 21),(R u106 Z2366 106),Z3767,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1540,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨(R u44 Z572 44),Z1782,(R (R Z3179 u58 58) u64 64),(R Z4027 u20 20)⟩,⟨Z921,(R Z2033 u36 36),Z3572,Z4132⟩,⟨(R Z1205 u20 20),Z2409,Z3823,(R Z1205 u20 20)⟩⟩,⟨⟨Z262,Z1574,Z2811,(R Z3964 u90 90)⟩,⟨Z694,(R (R u100 Z1868 100) u108 108),Z3299,(R Z4049 u90 90)⟩,⟨(R Z1036 u92 92),(R Z2086 u42 42),Z3632,Z4150⟩,⟨(R u57 Z1242 57),Z2434,Z3862,(R u57 Z1242 57)⟩⟩,⟨⟨Z429,Z1599,Z2859,(R Z3984 u90 90)⟩,⟨Z782,Z1905,Z3339,Z4070⟩,⟨Z1076,(R u37 Z2281 37),Z3701,Z1076⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2511,Z3884,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u60 Z1398 60),(R Z2563 u58 58),Z3908⟩,⟨Z462,(R Z1628 u64 64),(R Z2880 u64 64),Z3990⟩,⟨Z788,(R u37 Z1911 37),Z3410,Z4075⟩,⟨(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3742,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1507,(R u60 Z2649 60),(R Z3933 u76 76)⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),(R Z4013 u126 126)⟩,⟨Z830,(R u101 Z1987 101),Z3524,(R Z4099 u126 126)⟩,⟨(R u85 Z1159 85),Z2390,Z3784,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1559,Z2753,Z3952⟩,⟨Z622,(R u100 Z1800 100),Z3231,(R Z4035 u90 90)⟩,⟨(R Z957 u20 20),Z2045,Z3579,Z4137⟩,⟨Z1217,Z2415,Z3829,Z1217⟩⟩,⟨⟨Z305,Z1584,Z2823,Z3971⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R (R Z3313 u124 124) u126 126),Z4056⟩,⟨(R Z1041 u92 92),(R Z2196 u59 59),Z3645,(R Z4158 u126 126)⟩,⟨(R Z1310 u58 58),(R u44 Z2442 44),Z3873,(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1406,(R Z2615 u59 59),(R Z3919 u76 76)⟩,⟨Z476,Z1634,Z2893,Z3998⟩,⟨Z794,(R u101 Z1933 101),Z3458,Z4084⟩,⟨(R u85 Z1109 85),Z2343,Z3752,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1513,(R u100 Z2679 100),(R (R Z3938 u76 76) u126 126)⟩,⟨Z557,Z1712,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R (R Z4017 u20 20) u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),Z3551,Z4124⟩,⟨(R u85 Z1171 85),Z2395,Z3792,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1563,Z2770,Z3956⟩,⟨(R Z665 u69 69),Z1817,(R (R Z3236 u59 59) u64 64),(R Z4041 u90 90)⟩,⟨Z971,Z2051,Z3613,(R Z4142 u114 114)⟩,⟨Z1222,Z2420,Z3840,Z1222⟩⟩,⟨⟨Z377,Z1589,Z2837,Z3975⟩,⟨Z762,(R u101 Z1892 101),Z3321,Z4060⟩,⟨(R u85 Z1062 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3663,(R Z4163 u126 126)⟩,⟨Z1341,Z2464,Z3877,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1449 21),(R (R Z2641 u113 113) u123 123),(R (R Z3923 u76 76) u90 90)⟩,⟨(R (R Z506 u76 76) u90 90),(R Z1653 u92 92),Z2906,(R Z4002 u114 114)⟩,⟨Z807,(R u37 Z1959 37),Z3491,(R Z4088 u114 114)⟩,⟨(R u21 Z1140 21),(R u106 Z2356 106),Z3759,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1519,(R (R Z2695 u114 114) u124 124),Z3942⟩,⟨(R Z561 u76 76),(R u106 (R u100 Z1753 100) 106),(R u57 Z3117 57),(R Z4024 u20 20)⟩,⟨Z901,Z2021,Z3568,Z4128⟩,⟨Z1197,Z2402,Z3816,Z1197⟩⟩,⟨⟨(R u100 Z183 100),Z1571,(R (R Z2801 u114 114) u126 126),Z3961⟩,⟨Z684,(R u100 Z1857 100),(R Z3261 u125 125),(R Z4045 u90 90)⟩,⟨Z985,(R u57 Z2076 57),Z3617,(R Z4147 u114 114)⟩,⟨Z1227,Z2426,Z3859,Z1227⟩⟩,⟨⟨Z405,Z1596,Z2855,Z3980⟩,⟨Z779,(R u101 Z1898 101),Z3328,Z4065⟩,⟨(R u85 Z1068 85),(R u60 (R u44 Z2242 44) 60),Z3670,(R u85 Z1068 85)⟩,⟨Z1384,(R Z2486 u108 108),Z3881,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1481 85),(R Z2645 u123 123),(R Z3927 u76 76)⟩,⟨Z520,(R Z1658 u92 92),Z2910,Z4007⟩,⟨Z819,(R u37 Z1970 37),Z3517,Z4093⟩,⟨(R u21 Z1144 21),(R u106 Z2368 106),Z3774,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1548 u90 90) u126 126),(R u37 (R u21 Z2719 21) 37),Z3946⟩,⟨(R u44 Z578 44),(R Z1787 u36 36),(R (R Z3180 u58 58) u64 64),(R Z4029 u20 20)⟩,⟨(R (R Z934 u90 90) u114 114),(R Z2034 u36 36),Z3574,(R Z4133 u114 114)⟩,⟨Z1213,Z2411,Z3825,Z1213⟩⟩,⟨⟨(R Z272 u5 5),Z1577,Z2812,Z3965⟩,⟨Z697,(R (R u100 Z1869 100) u108 108),Z3300,Z4050⟩,⟨(R Z1037 u92 92),(R u122 (R u106 Z2163 106) 122),Z3639,(R Z4152 u126 126)⟩,⟨(R u57 Z1245 57),Z2435,Z3863,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z434 65),Z1603,Z2860,Z3985⟩,⟨Z783,(R u37 Z1906 37),Z3341,(R Z4071 u114 114)⟩,⟨(R u21 Z1077 21),(R u37 Z2287 37),Z3703,(R u21 Z1077 21)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2542,Z3886,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
