import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2710841 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737953558581) (lf 1053968771944571074) (lf 125354929586206)) (node (lf 46731190509573) (lf 55531042086981) (lf 1007715) (lf 136353669906516)) (node (lf 10671579287) (lf 15906480269) (lf 8389599297) (lf 10671579287)) (node (lf 8707709976289488437388) (lf 66526426882133) (lf 3318163) (lf 8707709976289488437388))) (node (node (lf 11074117765) (lf 106115557187765) (lf 108203214755541699262988326) (lf 15436415078)) (node (lf 7822230220957885309074) (lf 47834058006599) (lf 8121131109) (lf 1032299)) (node (lf 811043) (lf 1712335) (lf 3211543) (lf 811043)) (node (lf 8781505959783715618958) (lf 119311307448473) (lf 3359091) (lf 8781505959783715618958))) (node (node (lf 1188959098322862084) (lf 69823350956087) (lf 1958123) (lf 126456051843126)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 7986667575) (lf 118209782161559)) (node (lf 56628540203047) (lf 14430134419) (lf 3359031) (lf 56628540203047)) (node (lf 12550840499) (lf 139103053766869) (lf 136349106503696) (lf 12550840499))) (node (node (lf 43432789811215) (lf 12953575613) (lf 16040911023) (lf 14228676692)) (node (lf 50029859676187) (lf 1794253) (lf 8523833435) (lf 50029859676187)) (node (lf 792726454291169416) (lf 52232641372183) (lf 3342667) (lf 792726454291169416)) (node (lf 1499191) (lf 14967070935) (lf 1245291) (lf 1499191)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 107598678058756990325784612) (lf 10604232734)) (node (lf 117108257235091) (lf 125907840344261) (lf 111830139851395718072385586) (lf 15772336214)) (node (lf 12953313437) (lf 6375989319) (lf 3227907) (lf 12953313437)) (node (lf 3154436111) (lf 119311441764553) (lf 3391845) (lf 3154436111))) (node (node (lf 13221798021) (lf 106115557138605) (lf 1071983720075411622) (lf 1376382)) (node (lf 47830836371475) (lf 56630687948871) (lf 7852564565) (lf 16912466044)) (node (lf 99517413531813) (lf 14027432081) (lf 3440927) (lf 99517413531813)) (node (lf 12953460911) (lf 136903761928345) (lf 3408249) (lf 12953460911))) (node (node (lf 110512261111943) (lf 69823216672799) (lf 16980484325) (lf 12885450816)) (node (lf 100615985488007) (lf 99135754527523827993837576) (lf 16577781975) (lf 100615985488007)) (node (lf 100617059377319) (lf 102762974726248130400632900) (lf 3375425) (lf 100617059377319)) (node (lf 837769598330101906) (lf 16980353229) (lf 1245219) (lf 837769598330101906))) (node (node (lf 11879456905) (lf 565315) (lf 16040960209) (lf 16643981379)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 8389501021) (lf 981871590655615122)) (node (lf 10994736881380318609442) (lf 103367511405016791359471638) (lf 3473749) (lf 10994736881380318609442)) (node (lf 93696104730989123407757334) (lf 14966972575) (lf 1245310) (lf 93696104730989123407757334)))) (node (node (node (lf 106662426886276) (lf 9224227824150620029082) (lf 125909249589412) (lf 12080971828)) (node (lf 99516071190661) (lf 125908377247941) (lf 2023603) (lf 126459138850916)) (node (lf 1286297) (lf 16040714439) (lf 3326211) (lf 1286297)) (node (lf 11879702695) (lf 14564384921) (lf 3408231) (lf 11879702695))) (node (node (lf 4764917767) (lf 139100905971885) (lf 66527500755045) (lf 126455917625396)) (node (lf 47832446984199) (lf 113812943986823) (lf 8121147495) (lf 47832446984199)) (node (lf 125906229469349) (lf 1728595) (lf 3309863) (lf 125906229469349)) (node (lf 12953460909) (lf 1810525) (lf 3539321) (lf 12953460909))) (node (node (lf 110512261243017) (lf 106115691372703) (lf 139104127590605) (lf 117660629778496)) (node (lf 6715326495144419672198) (lf 936859236700815496) (lf 2039929) (lf 6715326495144419672198)) (node (lf 127005875314855) (lf 102762974726248130400518164) (lf 3408201) (lf 127005875314855)) (node (lf 93091568007182266614972436) (lf 139103053652125) (lf 12886147136) (lf 93091568007182266614972436))) (node (node (lf 10134659219) (lf 1614019) (lf 15973843120) (lf 1597566)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 139105000063196) (lf 10478164998020038606868)) (node (lf 128655344124076) (lf 9076798002144061571270) (lf 3408215) (lf 128655344124076)) (node (lf 105015642742935) (lf 1827025) (lf 109961632350236) (lf 105015642742935)))) (node (node (node (lf 9463472261) (lf 35738221977629) (lf 57731273482279) (lf 13423149128)) (node (lf 117110136348821) (lf 7822338331541218279556) (lf 1859795) (lf 136354877866086)) (node (lf 1581201) (lf 1712209) (lf 3547567) (lf 1581201)) (node (lf 11745419407) (lf 14564368585) (lf 3244399) (lf 11745419407))) (node (node (lf 13355786375) (lf 9298010295745849426076) (lf 893035) (lf 13087719478)) (node (lf 100615985504407) (lf 127008023109831) (lf 8523800663) (lf 100615985504407)) (node (lf 810742502202318980) (lf 14430150867) (lf 3375413) (lf 810742502202318980)) (node (lf 3691421747) (lf 68725718556701) (lf 3441021) (lf 3691421747))) (node (node (lf 42333143965709) (lf 1581121) (lf 69826438291535) (lf 15772155968)) (node (lf 10268876937) (lf 647245) (lf 16712122584) (lf 10268876937)) (node (lf 1035927981531652230) (lf 972894631594852500) (lf 3195211) (lf 1035927981531652230)) (node (lf 103366241173668) (lf 69825364418639) (lf 14228324436) (lf 103366241173668))) (node (node (lf 7748434236364146507923) (lf 1613893) (lf 958547) (lf 136352864600136)) (node (lf 1302559) (lf 15906513101) (lf 115457101795695841518534718) (lf 1302559)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 3539287) (lf 12684992677)) (node (lf 1107989974220161174) (lf 1859683) (lf 100066161770526) (lf 1107989974220161174))))) (node (node (node (node (lf 9518817198302440767492) (lf 66524279136309) (lf 1876069) (lf 126454441230366)) (node (lf 46732801187861) (lf 55531042021381) (lf 811091) (lf 138552693194836)) (node (lf 10671579279) (lf 1695823) (lf 3162371) (lf 10671579279)) (node (lf 1433647) (lf 66526426882121) (lf 3514795) (lf 1433647))) (node (node (lf 13221601413) (lf 139101174472891) (lf 131407143297191) (lf 1925288)) (node (lf 7822230220957683957892) (lf 56630151028807) (lf 8121131093) (lf 1925246)) (node (lf 1351717) (lf 14027432137) (lf 3277079) (lf 1351717)) (node (lf 1450033) (lf 16711885001) (lf 3391859) (lf 1450033))) (node (node (lf 110510650499207) (lf 69823350956079) (lf 1925347) (lf 136351656640566)) (node (lf 100615985488019) (lf 8486466157489704943750) (lf 16712130791) (lf 100615985488019)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 3408183) (lf 56628540137479)) (node (lf 12148170899) (lf 14832804045) (lf 9664708624) (lf 12148170899))) (node (node (lf 96216999387271) (lf 12953575601) (lf 16040714415) (lf 14362894422)) (node (lf 120409073901723) (lf 1695939) (lf 16980599003) (lf 120409073901723)) (node (lf 92919873962120) (lf 103367511432038939215151174) (lf 3375445) (lf 92919873962120)) (node (lf 93696104730989123407855654) (lf 14967070879) (lf 1925272) (lf 93696104730989123407855654)))) (node (node (node (lf 1204359) (lf 12685107379) (lf 107598678076773038304034852) (lf 12885426211)) (node (lf 117108525670547) (lf 112713432342661) (lf 2056439) (lf 136353804124246)) (node (lf 1302685) (lf 14027448519) (lf 3252619) (lf 1302685)) (node (lf 7449468967) (lf 136903762043093) (lf 3457381) (lf 7449468967))) (node (node (lf 7231862348606289805445) (lf 139101174472885) (lf 1108012517094375590) (lf 105565196386356)) (node (lf 47832446984211) (lf 56630687883271) (lf 7852564533) (lf 47832446984211)) (node (lf 95119098552453) (lf 1712329) (lf 3522847) (lf 95119098552453)) (node (lf 11879702673) (lf 6376104027) (lf 3449251) (lf 11879702673))) (node (node (lf 92919001325701) (lf 69823216607263) (lf 16980484301) (lf 13087801408)) (node (lf 118208171532423) (lf 114912455598217) (lf 16577781943) (lf 118208171532423)) (node (lf 96218610196615) (lf 102762089264516544363790356) (lf 3408193) (lf 96218610196615)) (node (lf 1482805) (lf 16980353181) (lf 1376408) (lf 1482805))) (node (node (lf 7674638247921714299016) (lf 581699) (lf 16040730801) (lf 16644595832)) (node (lf 981886983952629915) (lf 1679437) (lf 114852565098911132447113276) (lf 981886983952629915)) (node (lf 1433773) (lf 103367511432038939215052822) (lf 3490133) (lf 1433773)) (node (lf 93696104730988573316399126) (lf 1004422578034032798) (lf 86871887822876) (lf 93696104730988573316399126)))) (node (node (node (lf 1089541) (lf 1548349) (lf 1062975421309026468) (lf 12215189558)) (node (lf 117108257235077) (lf 125907840311429) (lf 2056419) (lf 15772450916)) (node (lf 1581213) (lf 13893165199) (lf 3350935) (lf 1581213)) (node (lf 12819243183) (lf 136903762043081) (lf 3457383) (lf 12819243183))) (node (node (lf 4765048839) (lf 139100905971869) (lf 57731273498697) (lf 136351522422836)) (node (lf 10256632915856606773254) (lf 127008023060679) (lf 8121147479) (lf 10256632915856606773254)) (node (lf 125905424130181) (lf 5839167571) (lf 3162411) (lf 125905424130181)) (node (lf 11879686289) (lf 51133398294557) (lf 3187075) (lf 11879686289))) (node (node (lf 7379382255801213173892) (lf 105015911309471) (lf 139104127590573) (lf 125357211287616)) (node (lf 7896026205551422750854) (lf 972888033719779464) (lf 113643491687329514818043960) (lf 7896026205551422750854)) (node (lf 127004935774343) (lf 121510330671253) (lf 3457353) (lf 127004935774343)) (node (lf 93091568025196665124454420) (lf 1826911) (lf 1245251) (lf 93091568025196665124454420))) (node (node (lf 10403094675) (lf 1630403) (lf 130857723101360) (lf 116561655005256)) (node (lf 10478164998020038557708) (lf 6241755205) (lf 139105000063164) (lf 10478164998020038557708)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 3424599) (lf 7315234853)) (node (lf 135801968320663) (lf 1810649) (lf 136349911810076) (lf 135801968320663)))) (node (node (node (lf 10000343173) (lf 68723839311925) (lf 61029808365607) (lf 14228455508)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 1859763) (lf 15436071014)) (node (lf 864778000343957648) (lf 44535388905489) (lf 3383707) (lf 864778000343957648)) (node (lf 16040452263) (lf 16711885013) (lf 3285391) (lf 16040452263))) (node (node (lf 11208417415) (lf 1564735) (lf 909419) (lf 109963377180726)) (node (lf 118208171548823) (lf 118211393151111) (lf 8523800631) (lf 118208171548823)) (node (lf 1026915284316102788) (lf 14698586323) (lf 3391797) (lf 1026915284316102788)) (node (lf 3557187603) (lf 12839492372788972978204) (lf 3383707) (lf 3557187603))) (node (node (lf 918828892453732493) (lf 4362592313) (lf 69826438291503) (lf 136352327729216)) (node (lf 972861642219094152) (lf 12175328519692063703106) (lf 16712122584) (lf 972861642219094152)) (node (lf 97318121824421) (lf 990909030104334484) (lf 3244363) (lf 97318121824421)) (node (lf 103366241173652) (lf 52232641437727) (lf 14362542166) (lf 103366241173652))) (node (node (lf 1220629) (lf 46734412161093) (lf 958515) (lf 13422805064)) (node (lf 10551816850382935736334) (lf 14832738501) (lf 8523849849) (lf 10551816850382935736334)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 3178845) (lf 15906218149)) (node (lf 1107986125593821334) (lf 6913040483) (lf 105563719991326) (lf 1107986125593821334))))) (node (node (node (node (lf 1106053) (lf 66524816023607) (lf 107598678076773038304280644) (lf 136350046027806)) (node (lf 46732801122309) (lf 97926681079912863791333380) (lf 811059) (lf 14228111444)) (node (lf 12819095707) (lf 5436465223) (lf 3187075) (lf 12819095707)) (node (lf 4228259887) (lf 66526426865737) (lf 3342691) (lf 4228259887))) (node (node (lf 11074183301) (lf 139100906021045) (lf 1108016365720846534) (lf 16644374648)) (node (lf 7822230220957885309060) (lf 56630687899719) (lf 8121131061) (lf 138555109113976)) (node (lf 55528894275589) (lf 14027432137) (lf 3490077) (lf 55528894275589)) (node (lf 106114751783081) (lf 14564270233) (lf 3252619) (lf 106114751783081))) (node (node (lf 92919001325703) (lf 69823350956063) (lf 1941613) (lf 138550679928886)) (node (lf 118208171532435) (lf 1646665) (lf 16712130775) (lf 118208171532435)) (node (lf 10846928735012479320070) (lf 1744981) (lf 3506487) (lf 10846928735012479320070)) (node (lf 12550856883) (lf 16980353237) (lf 10470227996) (lf 12550856883))) (node (node (lf 783713206245908614) (lf 12953559217) (lf 131407143362735) (lf 15302418532)) (node (lf 120409073868947) (lf 1794255) (lf 16980598971) (lf 120409073868947)) (node (lf 96768366002312) (lf 103366625961301253300994070) (lf 3391829) (lf 96768366002312)) (node (lf 93696104730989123407855638) (lf 14967038159) (lf 16644243576) (lf 93696104730989123407855638)))) (node (node (node (lf 1597575) (lf 12685107355) (lf 129757741859012) (lf 16643981347)) (node (lf 117110136283283) (lf 117111478853765) (lf 2023651) (lf 138552827412566)) (node (lf 1302681) (lf 16040730831) (lf 3260675) (lf 1302681)) (node (lf 4228243471) (lf 14564384969) (lf 3506533) (lf 4228243471))) (node (node (lf 1105927) (lf 139101174472877) (lf 1108016365720617126) (lf 109963242962996)) (node (lf 47830836371463) (lf 118211393167559) (lf 7852433461) (lf 47830836371463)) (node (lf 125905692598437) (lf 14027399313) (lf 3178789) (lf 125905692598437)) (node (lf 106114751766697) (lf 6376087579) (lf 3473785) (lf 106114751766697))) (node (node (lf 110512261111941) (lf 106115691405495) (lf 16980484269) (lf 109964048269376)) (node (lf 118209782210711) (lf 972891882211819716) (lf 16577650871) (lf 118209782210711)) (node (lf 127005338443943) (lf 102762974726248130400632852) (lf 3547567) (lf 127005338443943)) (node (lf 93089501971846011145191444) (lf 139103053717709) (lf 12080840756) (lf 93089501971846011145191444))) (node (node (lf 1812127763) (lf 680003) (lf 15906513073) (lf 16913031292)) (node (lf 981886983818403986) (lf 5436448837) (lf 139105067180253) (lf 981886983818403986)) (node (lf 1532077) (lf 103367511432038389123694614) (lf 3539285) (lf 1532077)) (node (lf 105015642841239) (lf 1827037) (lf 11275567132) (lf 105015642841239)))) (node (node (node (lf 2483101701) (lf 33539064504349) (lf 129757741613220) (lf 12886278208)) (node (lf 117110136316053) (lf 125908377182341) (lf 2056403) (lf 136354743648356)) (node (lf 1253521) (lf 16040845519) (lf 3416479) (lf 1253521)) (node (lf 16040468655) (lf 119311441666201) (lf 3506535) (lf 16040468655))) (node (node (lf 10134560903) (lf 139100905906333) (lf 66527500755017) (lf 12080627764)) (node (lf 100615582834835) (lf 118210990497927) (lf 8121147447) (lf 100615582834835)) (node (lf 125906229502117) (lf 6107603027) (lf 3309867) (lf 125906229502117)) (node (lf 12953460905) (lf 68725718556749) (lf 3219847) (lf 12953460905))) (node (node (lf 15944059559941) (lf 105015642808479) (lf 139104127393965) (lf 126456722931776)) (node (lf 10268893333) (lf 972891882211819656) (lf 16712122584) (lf 10268893333)) (node (lf 127005875364007) (lf 990910679573217476) (lf 3490121) (lf 127005875364007)) (node (lf 93091568025198314593222676) (lf 69825364451415) (lf 1597592) (lf 93091568025198314593222676))) (node (node (lf 10403111059) (lf 1728707) (lf 15973613744) (lf 125357748158536)) (node (lf 12684861595) (lf 7315628109) (lf 139104999932092) (lf 12684861595)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 3473751) (lf 12685025453)) (node (lf 855784546461073558) (lf 1810641) (lf 10470015004) (lf 855784546461073558)))) (node (node (node (lf 11074084997) (lf 33538661785629) (lf 108203214782563847118798918) (lf 14362673238)) (node (lf 6641530511650192507012) (lf 8412670172895966150788) (lf 1728691) (lf 16643981419)) (node (lf 303139) (lf 14027448521) (lf 3178761) (lf 303139)) (node (lf 16040583343) (lf 14564368537) (lf 3309935) (lf 16040583343))) (node (node (lf 13355901063) (lf 35738356211759) (lf 876643) (lf 116560447045686)) (node (lf 100615582834823) (lf 127008023044231) (lf 7986798679) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 14295916691) (lf 3506485) (lf 1026919682631049348)) (node (lf 3691405331) (lf 14832853205) (lf 3506559) (lf 3691405331))) (node (node (lf 918828892453707908) (lf 4362575929) (lf 13503584176538449985582) (lf 138551351017536)) (node (lf 17044376608787) (lf 1695949) (lf 2040024) (lf 17044376608787)) (node (lf 792726454291169416) (lf 990910679573102740) (lf 3260747) (lf 792726454291169416)) (node (lf 99517749035156) (lf 69825364418591) (lf 15302066276) (lf 99517749035156))) (node (node (lf 46731190509587) (lf 55531042054213) (lf 974931) (lf 117661971955796)) (node (lf 10551960982613777399830) (lf 15906480325) (lf 8523849793) (lf 10551960982613777399830)) (node (lf 15906349229) (lf 1777753) (lf 3277149) (lf 15906349229)) (node (lf 1107989974220062870) (lf 106993846205060452603936802) (lf 13087522846) (lf 1107989974220062870))))) (node (node (node (node (lf 1204357) (lf 66524816023605) (lf 107598678076773038304280612) (lf 138549069316126)) (node (lf 99516071190675) (lf 117111747322053) (lf 679987) (lf 125358687682646)) (node (lf 8191210140077751713934) (lf 7449747535) (lf 3195139) (lf 8191210140077751713934)) (node (lf 7449485359) (lf 14564384981) (lf 3375461) (lf 7449485359))) (node (node (lf 13221666949) (lf 139100906021021) (lf 1108016365720846502) (lf 16912810108)) (node (lf 1237015) (lf 47833655336967) (lf 8389566549) (lf 16644030584)) (node (lf 10773348923200854310916) (lf 1712333) (lf 3522845) (lf 10773348923200854310916)) (node (lf 11879702697) (lf 16711884953) (lf 3375481) (lf 11879702697))) (node (node (lf 110511187370119) (lf 69823216672815) (lf 13429788191944845393964) (lf 12214845494)) (node (lf 118209782145171) (lf 99135754527527676485877828) (lf 16712130743) (lf 118209782145171)) (node (lf 10847144907794593103878) (lf 51132995510293) (lf 3522871) (lf 10847144907794593103878)) (node (lf 12282388627) (lf 14832803997) (lf 10604445726) (lf 12282388627))) (node (node (lf 927837191354310790) (lf 106115624304816) (lf 1076488969238724782) (lf 15436636262)) (node (lf 837756402579759250) (lf 1794243) (lf 2072701) (lf 837756402579759250)) (node (lf 96768365985928) (lf 103367511432038939215151126) (lf 3424597) (lf 96768365985928)) (node (lf 93696104703966975552176150) (lf 14967038111) (lf 16912679036) (lf 93696104703966975552176150)))) (node (node (node (lf 1597587) (lf 16845873339) (lf 129757741858980) (lf 1032227)) (node (lf 99516339658901) (lf 125907571875973) (lf 2023635) (lf 14362329174)) (node (lf 1581215) (lf 14966972615) (lf 3293443) (lf 1581215)) (node (lf 91277957943850287122137102) (lf 16711885015) (lf 3359079) (lf 91277957943850287122137102))) (node (node (lf 2617434119) (lf 139101174472861) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 47832447049751) (lf 127007486189767) (lf 8523817079) (lf 47832447049751)) (node (lf 99517145063557) (lf 1712273) (lf 3227943) (lf 99517145063557)) (node (lf 11879686313) (lf 9224371956933029675162) (lf 3506553) (lf 11879686313))) (node (node (lf 110512261177481) (lf 106115691372719) (lf 15906480301) (lf 116561118134336)) (node (lf 118209782145159) (lf 7969930299079227113608) (lf 1117028512710705334) (lf 118209782145159)) (node (lf 100616656707719) (lf 102762974708232082422267924) (lf 3260741) (lf 100616656707719)) (node (lf 93091568025198314593337364) (lf 139103053717661) (lf 12215058486) (lf 93091568025198314593337364))) (node (node (lf 82814444134824463330082835) (lf 811075) (lf 15973843152) (lf 1032259)) (node (lf 51129237069845) (lf 6241787981) (lf 139104127525053) (lf 51129237069845)) (node (lf 1532079) (lf 135804653068439) (lf 3359063) (lf 1532079)) (node (lf 100617327796375) (lf 1827033) (lf 105563585773596) (lf 100617327796375)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 1892455) (lf 1597608)) (node (lf 117108525670533) (lf 8412670172896167502018) (lf 2056371) (lf 15301853284)) (node (lf 1581209) (lf 8781650092566125265038) (lf 3514795) (lf 1581209)) (node (lf 12819226791) (lf 136903762043033) (lf 3178861) (lf 12819226791))) (node (node (lf 11208302727) (lf 7084401006900703232156) (lf 66527500738633) (lf 105565330604086)) (node (lf 118207768879251) (lf 127007083520135) (lf 8523800679) (lf 118207768879251)) (node (lf 125906229436549) (lf 5704933395) (lf 3457327) (lf 125906229436549)) (node (lf 11879653521) (lf 51132995575837) (lf 3416479) (lf 11879653521))) (node (node (lf 24740957921293) (lf 864796144299262110) (lf 1957999) (lf 12885778496)) (node (lf 10268893321) (lf 972891882211803272) (lf 2040054) (lf 10268893321)) (node (lf 1035923583082487942) (lf 990910679573217428) (lf 3162443) (lf 1035923583082487942)) (node (lf 103915996881045) (lf 52232909938719) (lf 13423018056) (lf 103915996881045))) (node (node (lf 12013756563) (lf 1859779) (lf 15839396016) (lf 126457259802696)) (node (lf 12684861589) (lf 14027432133) (lf 139104060407996) (lf 12684861589)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 3490135) (lf 15906250925)) (node (lf 1107989974220161190) (lf 122060556402896) (lf 11275583518) (lf 1107989974220161190)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 108203214782563847118798886) (lf 15302197348)) (node (lf 7822122132367603810436) (lf 1630279) (lf 1126035161941164210) (lf 16644923512)) (node (lf 319523) (lf 14027448521) (lf 3522835) (lf 319523)) (node (lf 16040452239) (lf 136903762026697) (lf 3482023) (lf 16040452239))) (node (node (lf 13356032135) (lf 35738356211743) (lf 1941739) (lf 125356540198966)) (node (lf 118207768879239) (lf 7896134315035445444742) (lf 7986798647) (lf 118207768879239)) (node (lf 1368103) (lf 14698602707) (lf 3522869) (lf 1368103)) (node (lf 12282405043) (lf 16980353243) (lf 10201726992) (lf 12282405043))) (node (node (lf 17043571204103) (lf 11806208975238779568176) (lf 16040911055) (lf 12885934144)) (node (lf 32437673631771) (lf 1679555) (lf 8523849851) (lf 32437673631771)) (node (lf 96768366002340) (lf 1761367) (lf 3293515) (lf 96768366002340)) (node (lf 103366241058964) (lf 12913288357382577569822) (lf 15436284006) (lf 103366241058964))) (node (node (lf 46732801122323) (lf 46734143692805) (lf 974899) (lf 15772319828)) (node (lf 10551960982613777367054) (lf 13758931085) (lf 8523817025) (lf 10551960982613777367054)) (node (lf 15906218125) (lf 48934106603593) (lf 3211615) (lf 15906218125)) (node (lf 9076653868811560468630) (lf 15504023779) (lf 109961766567966) (lf 9076653868811560468630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f2355c2050c25 0x7e20fac1f50922 0xccc1b341fd837e 0x1abe2db85888d5b) (w 0xd961b5847d06c9 0x15021b5c5bb0add 0x14b4093447d8b76 0x150600185030a0a)) (q (w 0x1ac6248849b084d 0xd5c22480270535 0xcec27184f106aa 0x11fc24383668d67) (w 0x13c424a835688ff 0x1ade0dc81e48d6b 0xdfc1a646b9815e 0x2bc1b446bb8666))) (q (q (w 0x1af619984c106fe 0xdce1b9848f06f1 0xd621bcc3e5055a 0x122c27846bf851a) (w 0x1b0e08786068d83 0x1b161d383a50cf1 0x1b142f283a30bad 0x1b2604a83568d8f)) (q (w 0x1b2e2b785bb0ac5 0x1b3619983630696 0xfda367c5b70a95 0x1b2c1a746d18656) (w 0x128c1c086d386c6 0x168424446d58666 0x434302451b8a36 0x1b5e08685fa8b43)))) (q (q (q (w 0x167c2ba46d9822e 0x11f429c46db8b26 0x190a36fc1e30dbb 0x120c20446e189ba) (w 0x1b962db85648dc7 0x14ea373c20303a1 0x7e2367c25f0d9e 0xacc1bb46e9899a)) (q (w 0x159e2d585668dd7 0x1932376c28706a9 0xe9433d46ef874a 0x1bce15a83728de3) (w 0x2ca36ac4b30da9 0x11f42a445218a42 0x6b60d681708a93 0x6260c6818903c5))) (q (q (w 0x7320c6c1b90dcd 0x136a0e6c1d508f6 0x112427b41d5898e 0x136e28b852488f7) (w 0xb6c29a85810abd 0x131426c451782d2 0x14d60a781fa8a4b 0xd42373c22b09e9)) (q (w 0x6321a5c34b08f2 0x16a21a8c2030dbe 0xd4223cc53b0b6e 0x58a1a8c1b9096a) (w 0x53c0fa46df807e 0x13d237bc2510deb 0x12e435346f98466 0x1bf627281708df7))))) (q (q (q (q (w 0xb5237fc3cf06ad 0x14ea380c2d305ee 0x19ac00847038b6e 0x1c1622584f68cd7) (w 0x160c29e470787a2 0xd3c0e887098ad6 0x1c2e25681b90402 0x1c362c5859f0ad1)) (q (w 0x42387c409069e 0x8cc0ed4711838e 0x1c560a481f48e27 0x18aa2b5c5830ad5) (w 0x45c3284717822e 0x1c6e22284f68e33 0xdca38ec3e10de5 0x16ec2c7471f87ce))) (q (q (w 0x11ba390c5870b1f 0x12740fd47238892 0x1c842104725891e 0x1c9e27183ae8e43) (w 0xd3a394c3c907ed 0x54c0b2472b890e 0x1cbe1e586f88e5b 0x7ea398c31108cd)) (q (w 0x54426582b70e22 0x1cce1e585c48e23 0x1cd622681af08ed 0x14ec0f285150a85) (w 0x12940c682030372 0x17f4008453b896a 0x1c4e0df87128bfb 0x1cde05e80b50021)))) (q (q (q (w 0x191a39cc1b502c9 0x78a39bc6710e6e 0xdf426e473b8482 0x121e24381ce8e7b) (w 0x5c239fc5a50a11 0x156a3a0c2250462 0x1cfe16d80030e7e 0x78a3a1c1bf03b9)) (q (w 0x12ec10087458372 0x89c11a81708e8f 0x14462898510846b 0x16241a484830809) (w 0x5c2289c5150aca 0x7740ed825302f2 0x15da28ac1bf03fa 0x1d262a285898b06))) (q (q (w 0x135a3a3c2410e8d 0x9f4326474b8986 0x13041b1474d8ca6 0xe2c26a474f8666) (w 0x1d463a483648717 0x155235cc4c10d71 0x9f41a445558b06 0x159e2b385b88ea7)) (q (w 0x142628585090005 0x142e0cb819104cd 0x18ea18cc31908dd 0x7622dcc63f04fa) (w 0x14642a3463f837e 0x1d560a681708a8f 0x78a28cc5190a7d 0x54431d453f890a)))))) (q (q (q (q (q (w 0x156c16d47578c32 0x88611081708ab7 0x154a0bcc17903b5 0x114c20745538b3e) (w 0x141428180028eb3 0x14160a886148a07 0x7a6260823f03d1 0xd723adc2950821)) (q (w 0x141431b475d852a 0x101c386834c8a0b 0x1d8619c83748ebf 0xda23b1c0a706d1) (w 0x7ae26081eb0e92 0x1372110c2290441 0x1b740e74765874e 0xe8e1d184dc8dbb))) (q (q (w 0x13e23b3c5bb0b0d 0x1492240c41d0902 0xee41a64525871e 0x37c07085168ed3) (w 0x5ac0b6825681bf 0x1dae1f2837081c3 0x1db619f83e106e1 0x1334063834106ed)) (q (w 0xdec1f783768edf 0x1ab4365834c87df 0x1dce254834e8ee3 0x7623bac6530e9a) (w 0x5b60b681c10276 0x7ea2c8c5b70b21 0x4ea3bbc03d007e 0x1b2c1b447798052)))) (q (q (q (w 0x12f4152837f0d76 0x1654210477b8666 0x7ac2bb84850b06 0x13aa2bbc4bd06d2) (w 0x1c3420244eb8ace 0x160e22284f28acf 0x15922c9c59f0b25 0x167c2c545658b22)) (q (w 0x164624b81da8b17 0xd3c1d8807b09ea 0x160c205477d8692 0x77c0ed8123092e) (w 0x1dfe1b585a68b07 0x1d823c0c3f306e9 0x11242794761870e 0x10243b3856e8f07))) (q (q (w 0xa9413e83690ecf 0x126c0ec478587f6 0x1e2624d81dc8f0f 0xa3c5c32b08e9) (w 0x15c06f45118a22 0xdca02bc0f101e6 0x82412b40df87c2 0x1e3e09b81dc8f1b)) (q (w 0xd243c8c0ef01f9 0x16ac2b18529069e 0xd9c2b785730b76 0x12a4199837f04fa) (w 0x7f40cb81fa8a53 0x13940b88197837e 0xfec20f456f8916 0x7f40cb878c8ae7))))) (q (q (q (q (w 0x5e60bc81dc8b57 0x34e003800501a5 0x10821b6c58906d9 0x1e3615285bb87f6) (w 0x76c0cb85150b55 0x12f43c64515837e 0x1e3619582d48b57 0x1e4e0058005013d)) (q (w 0xd5a3cac37f0d59 0x88c0b84797878a 0x20c3b44799845a 0x5bc11c4769895a) (w 0xffc212423982d6 0x1dc619987708f37 0x7d23cec2a506c5 0x1534295479f84a2))) (q (q (w 0x1bee25986fa8a57 0x1134224877903b9 0x1b241ae86b5093a 0x1de604a839d078a) (w 0x119a209c4930825 0x9cc16144678882 0xb0613982c08587 0xafa200c2770801)) (q (w 0x9c414b42bf84e6 0xd0e13a8342852f 0xa6214ec2710539 0x9c414d429984e2) (w 0xde61c683788537 0xe2a398c4410e61 0x131c26b438b898a 0x111e21c84468f43)))) (q (q (q (w 0x51a0a2c11f0289 0x9a4142411f823e 0xa1621d845c828f 0x49a1fec43d07f9) (w 0x12940c64127823a 0x10ee06486f6831b 0x16aa22ec0490e59 0x12941a845ab8866)) (q (w 0x1bde25d873a86a3 0x1aca0f4c0af03d1 0x9cc38846b385ce 0x120625b84808e23) (w 0x1502396c4bd0f09 0x143c001411d823a 0x141e28380028a1f 0x1ba001c50d0005))) (q (q (w 0x14cc0b4406f8a3e 0x63e29b818e82d3 0xb6a286c55705b5 0x157416d451f8ab2) (w 0x14de2af82da8a67 0xff216dc56105b5 0x168c24443fd8b0a 0x167c0c744898b6e)) (q (w 0x149e2a68526831f 0x5a2037c54d00dd 0x16cc28641698b66 0x141e2da85068a1b) (w 0x14ba28fc5b50a3d 0x166c2a7452f8b4a 0xe2cd80028a83 0x143a299c59b0a65))))))) (q (q (q (q (q (q (w 0x160429b450f8b02 0xb8e17180108a6f 0x4213ac2750021 0x9cc008427184e2) (w 0x9de13b801084e7 0x4216fc2df0021 0x185c00842e785ce 0x153e33280108a9b)) (q (w 0x422abc6610021 0x19b400845598c96 0x157e33880108abb 0x422b0c6630021) (w 0x199c00845818c72 0x462ea80108b0b 0xba2007c00f05d1 0x3417440098012))) (q (q (w 0x48609083fc801b 0x1cb2174c2e10d65 0x2d42ac43fd8866 0x152412f459b817a) (w 0x4ea2a4c23f0d72 0x167e0ee8179003a 0x24006800f0cd5 0x2d433545a38d3e)) (q (w 0x2bc0f245a5817a 0x132c21545b3847e 0x151c0f245b582a2 0x13940d782368b6f) (w 0x112427b84f108ee 0x92410186b88bab 0xf6c1eb85368c2f 0x1a5c13e867a8a6f)))) (q (q (q (w 0x91411f86468c73 0x6fc09781dc8c97 0x19ec21b86968cc3 0x199627f86a88cc7) (w 0xe0435646678a02 0xc841fb466d8966 0x17fc11f863a8ce3 0x1284252862e8bff)) (q (w 0x86410085488c5f 0x6e436e86b88a93 0x1532359c23f0402 0x109a05ac0bd016a) (w 0x940ec454d82a2 0x5b60b681c10dbb 0x1cb619b83350e7d 0x1c0c372872b039d))) (q (q (w 0x13d40bb86fc8e77 0x5ec09d417789ee 0x125c0ec81db004a 0x76a37ec4f709ea) (w 0xdda0b6c1c102da 0x6f40f2473f892a 0x1e1627284f4837b 0x1bb23d1c2ff00b9)) (q (w 0x26c1ab43cd879a 0x3400785588f4b 0x342af47a78012 0x1bca3d4c6a30012) (w 0x1ec1ab46f38196 0x14342cb84468f57 0x6fc0ed44478872 0x11040cd87408b2f))))) (q (q (q (q (w 0x1ebe01884208f5b 0x1eba3d8c22b0b2d 0xfec202402f805e 0x1ece115863e8f5f) (w 0x1ed625883fb005d 0x13c22ddc4b10b75 0xa413847b7888a 0x7fe0aa81fe8f73)) (q (w 0x153a3ddc44d0275 0x153e004800f001a 0x1bae19c83890dd5 0x7f22b9c4b10ae5) (w 0x19643d341fd899a 0xbb417885128f4f 0x10e421e840485db 0x10e6007827285e3))) (q (q (w 0x5562308155084d 0x3c004800d0ac1 0x93c133443d8d12 0x19e033806a8d13) (w 0x133415a80cf06ed 0x1efe19a83488f7b 0x10ac212819b02e1 0x13d4226849309ca)) (q (w 0xacc16a47c189ee 0xc7c19285a28f87 0xd6417d829a8f8b 0x1f1e003808d06ae) (w 0x10b23e4c4e509e5 0x343dc47cb88c2 0x1f36004829a8f73 0x1ea23e7c6e5069d)))) (q (q (q (w 0x5c23d4c6a3001e 0x10123e8c1b10352 0xad421c47d38d5e 0x110c2004439855a) (w 0xb5400f82cc8803 0x1f5614e82cc8887 0x9d236ec6dd03b5 0x1eec0ec47d78682)) (q (w 0x122c24884f30dba 0x1f6617e829a8f77 0xd223edc12302c1 0x78a2c6c58d0ad6) (w 0x8f625f823d0282 0x10723eec14303cd 0x7da182c307060a 0x128c3b843078292))) (q (q (w 0x13141cb84d88fbf 0x1f8627f8628872f 0x18541d187e38c4a 0x140431247e5822e) (w 0x1fa61f684f48fcf 0x4ea3f5c4ff0c49 0x7e23f6c17b0892 0x122c272819704ae)) (q (w 0x1fb42794257837e 0x18fc36e80d504ae 0x45c08681bf03b6 0xf7425c852884af) (w 0x3043c7861d0c3e 0x6fc05380d5016a 0x65c26387ea816b 0x186c3148245016a)))))) (q (q (q (q (q (w 0x185412b87410ef2 0x44408b85f70bda 0x1f9430c8623021a 0x7561d381d4816b) (w 0x13c212bc3c506b9 0x45c30a45ed8892 0x75431282070ef3 0x189205ac0b50c22)) (q (w 0x45c30a86ab0eca 0x1d943f340b5816a 0x2d431381170c2a 0x1aae18582be816b) (w 0xdd23c7c48f09b1 0x2bc33647e58182 0x186421a86208fcf 0x1fb63c484108fd7))) (q (q (w 0x1e523f7c0af0f29 0x12a43a947f186d6 0x1fce1ff840e8ea7 0x111a3fac33906ed) (w 0x1b0426b417382e6 0x12e43b847f78892 0x41c08480ec8ff3 0x41e1cd84dc81db)) (q (w 0x13da084c3a30c31 0xcac23b47fb878a 0x1ffe2b3834e8ffb 0xfda05ac0b50b95) (w 0x169a400c3e5063a 0x9c1ab480388fa 0x1c240e7480586aa 0x20261ce86c8900f)))) (q (q (q (w 0x202e04b828d06b9 0x77a406c4ff0cdd 0x2034324480f8262 0x203604181ce8c93) (w 0xdda324c1170c91 0x8bc27b48118992 0x1f5622187d49027 0x15e2324c6490ba5)) (q (w 0xc3c1bb45b78b6e 0x14e40e7481586ea 0x122c26b451b8a36 0x20660db8164902f) (w 0x19a240dc32505ad 0x174e2e986490eca 0x19261b8803d06e9 0x103a40ec2bb06e5))) (q (q (w 0x112c14d481f8892 0x1140b248218892 0xce41c483cc9047 0x39c10684f48713) (w 0x122c24a8648904b 0x20a607a84f4904f 0x1bca415c1b90911 0x6e40e746f387ce)) (q (w 0xc8c14482ce905b 0x20c619c8808905f 0x1c761bc871d0019 0x1f22419c0350f19) (w 0x2fc40e47c98892 0x1c7241ac3e5103b 0x11c05f82b5105e 0x128c1c084d2808f))))) (q (q (q (q (w 0x20be1ff84108e3b 0xd3a393c3e10e4d 0x118c23a4807900e 0x20e63248272906f) (w 0x20ee1aa849509e1 0x136241ec24103c9 0x167a1c9c4c50726 0xc34238483f80a2)) (q (w 0x118c238430d88ee 0x210e19f83749083 0x58a422c32b05ad 0x14416b484782a2) (w 0xf141aa48498656 0x21360a881fa9097 0x7e00f802701b5 0x213e098808703b9))) (q (q (w 0x1d0a41fc83f01b5 0xbf414e47438262 0x155a428c2cd0886 0x19fc0068009001e) (w 0xdd415e87d68aaf 0x76233fc4c906e6 0x6b23ebc1310382 0x69c23841ad834a)) (q (w 0x214e27b823508c2 0x21560a681a702c9 0xa7242bc4cb03ed 0xafa42cc02706a6) (w 0x216e21384290992 0x4e2375c4c90dd5 0x8cc2f741398052 0x59c0c8816290bb)))) (q (q (q (w 0x10840c5814490bf 0xffc2da4145883a 0x1fc04285108843 0x34007801090c3) (w 0x1c9a431c5e30012 0x32393c3bf067e 0x792432c31d0646 0x8240b8486788fe)) (q (w 0x21a627a84f102fa 0x66010801902b9 0x86060839106e5 0xda2376c3c30dd9) (w 0x151c1b581e70066 0x79e05885b10b4e 0x2bc2a285890f29 0xff23cac4c10d72))) (q (q (w 0x1b6c1b243fd8666 0x5721b2c2a50b56 0x93c183486b82ea 0x14d6067853490db) (w 0x183a330c0910cc1 0x6c0b1460f89fe 0x183c306486f825e 0x183e1e288308c1b)) (q (w 0x772438c4490fe5 0x4c440f4873893a 0x21de09a875890eb 0x172243cc2fd0531) (w 0x5343e5487b8eca 0x10a4185885a8f97 0x21f610184d290b7 0x21fe02883a51089)))))))) (q (q (q (q (q (q (q (w 0x1832440c4e10911 0x182e08b860b10f6 0x13da306c0290531 0xc9c23b487b889a) (w 0x182c2e448838896 0xce41c387968b93 0x8be11787068c17 0x2162090c26f0241)) (q (w 0xe34379426f85f6 0x16ee21885ba8de7 0x1ed22b9c4310ae5 0x12cc38e47078862) (w 0x14d626685348e3b 0x16ca174c3c105d1 0xe5402343c18982 0xe561c68800808f))) (q (q (w 0x1cea1fec37f07f9 0x12a428945b3895a 0xbb625482ec8a27 0x79a39dc4b30fbd) (w 0x1c05241e78982 0x123421640a18142 0x70c42740a58852 0x10b619e87c68853)) (q (w 0xbb21fec4a907f9 0xe0439d42ed85de 0x1894024866a85df 0x1ed609487b28e77) (w 0x1be23dcc00f0f71 0xf3c04c82330b22 0xf3e2d985a88133 0x17ba2d9c12503a1)))) (q (q (q (w 0xbf427b46f98796 0x1f7e17d860c8f8f 0x11243fb840d081e 0x20063b285d08fef) (w 0x61c0c2853f083d 0x12cc25e8698830b 0x1076152841c830f 0x1a4c2a7441f87f6)) (q (w 0x113411884f68a7f 0xcac1cc83f68a9f 0x1140a781628d27 0x2c00280a2909f) (w 0x147c2bf83de8147 0x12f4152836887bf 0x19b43bf871c8a3f 0x12bc25a86468aff))) (q (q (w 0x21661c3884a8eff 0x221601a803906e5 0x221e26482b30ed9 0x140a02bc5c900ad) (w 0x172400145038b92 0x141e2e485068007 0x1442396c5c90e59 0x172428445118b92)) (q (w 0x143e2e4850e8a13 0x145a0b4c5c902d1 0x172443045178b92 0x21863d085ce8b93) (w 0x47e2878531023d 0xb6a2a6c3ff0a99 0x5240b848898b92 0x122c24b84e503f6))))) (q (q (q (q (w 0x223628882da9117 0xd0426680c706e9 0xcac2248476911f 0x224e27d85e71123) (w 0x21f23e3c2fb0f8d 0x740af487d896a 0xe0c1b1401d82ca 0x225e24b84f0912b)) (q (w 0x12c625784b10d35 0xdca44cc7550149 0x225233fc67f0582 0x12be25783d90542) (w 0x8da283c5070a41 0x16a290c16b02de 0x864406405b82fe 0x9ec446417f895a))) (q (q (w 0x2136265884c912b 0xa3404983a106b9 0x188e0da86228127 0xafa2a6c4cb0a99) (w 0x3040fd489b8072 0x227e3728348913b 0x1ce013807304e5 0x188c32c84ff0d45)) (q (w 0x196619c88588c47 0x1a8e1e283391009 0x7d2392c72506e9 0xe9c2f148598172) (w 0x1a7c26e86230d3e 0x12440ec45e38c46 0x1a7e01f82c08c47 0x178c21f844108e1)))) (q (q (q (w 0x101c091815e887f 0xf601e82be880f 0x204a019c0330a21 0x25c3ae44418796) (w 0x178e028878c812f 0x1b8a3aec13f0fb5 0x15f41dd46e384fa 0x8ac42e45338a66)) (q (w 0x1ecc012809e8fb7 0x8ac37e48138f62 0x22863f0861490bb 0x1c4a451c32b0599) (w 0xa84446408f811e 0x23c323471384fe 0x10fc2b748a58bea 0x93412781708adf))) (q (q (w 0x2232453c43f03f2 0x20604083b3076e 0x22a627f84fb0cb9 0x1ec62e687b10b9d) (w 0x14342a082a1028d 0xbcc1dd857b0afa 0x14362248414828f 0x174432686ef1145)) (q (w 0x15f608785c68a83 0x1c4e13d82a70e25 0x17122f5c10d0bd5 0x6ec28848ab8226) (w 0x22be08885ee915b 0xc241ed80b306d1 0x172400182db0a46 0x1fc04285d30666)))))) (q (q (q (q (q (w 0x1fe188846e8007 0x202059c4930819 0x2ac0de407d80fa 0x148e1ff840c837b) (w 0x8d20b8c43f02e1 0x10fc1104235887e 0x172621f87988443 0x14523a0c43f0e81)) (q (w 0x10fc0044515887e 0x5de21f81768013 0x3a006c43f0019 0x10fc3e0400f887e) (w 0x1f0621f87cc8f33 0x10e23e6c43f0fa1 0x10fc0234439887e 0x1f4621f8868808f))) (q (q (w 0x214a0d6c43f0359 0x10fc4324853887e 0x1ee621f87b890cb 0x1d52434c43f1131) (w 0x10fc4454755887e 0x15f608b857c887f 0x1612445c07d069d 0x1616004800f001a)) (q (w 0x174244cc10d0c11 0x43c2fc48b18afa 0x1be06e806e9167 0x79e0dc820303cd) (w 0x17a2365c6cb0a3d 0x9e442448b5822e 0x1d4c1a4864d0dde 0x36c14f87628ddf)))) (q (q (q (w 0x1d8e1d280510f1a 0xcac422826f07ed 0x212645a865e908b 0x17d23f6c1310fd9) (w 0xcc1b448b78226 0x8fc05781e9037a 0x2122019c3df05b6 0xe942f141bd8cce)) (q (w 0x22e6153836883d3 0x17dc1ed83d70065 0x169c2a3836b021a 0x2d4309871d0b62) (w 0x21241c084b30666 0xb5a45dc5e90ba6 0xe9402886d107ea 0x22621fac2790b72))) (q (q (w 0xf5c44c48bd87b6 0x151c1b588bd0066 0x81438e85b10b4e 0xe04259833307ea) (w 0x22ec2e9884907a6 0x17a420182810506 0x22661fd840887eb 0x1422422c3a51089)) (q (w 0xeb42ad83df01ba 0x1c741028646875b 0xfd41a486e50b52 0x21241c084a30666) (w 0x52e0a5816287bf 0x9e431487ed0d2d 0x1b941a6834900f6 0x191c102871d0b52))))) (q (q (q (q (w 0xe04251833307be 0x1bc441f43df9092 0x1a5c1a487530c72 0x10243b1863887eb) (w 0x158c2b4836b0b16 0x48c34b83fb07ea 0x128c19981dd0e86 0x213434d83810966)) (q (w 0x1b428343f5837e 0xeb418483db06d2 0x4542e1805500b2 0x1c7412e80f101e6) (w 0xb4293836b0b52 0x157c2b685630dca 0xfd403d8087069a 0x18a433088a50e6e))) (q (q (w 0x17a42e983df03c2 0xe0425984a30666 0x1732016c1bd1092 0x22e202ac5c50106) (w 0x4442f5406d8162 0x20c08885f481e3 0x16a4372834d04bb 0x17a431a82070e3a)) (q (w 0x128c1998849005a 0xe9406d402d8702 0xa7c0f4430980a2 0x1f413f834e875b) (w 0x8141d584a30066 0xccc259838100da 0x17c07d4033876e 0x3be03e80ef015a)))) (q (q (q (w 0x5c207dc0bd0de9 0x5841efc1a7035e 0x141e08585c682c3 0x44c2e845278b8a) (w 0x22ba37ac5c50bd7 0x2b445c4763822e 0x73c13f88ac907f 0xccc41f8003069e)) (q (w 0xb6c1c084b30946 0x18fa001c5d307b6 0xee445b463f8262 0x94c0b848ad805a) (w 0xfec0a2425384aa 0x22b4280865e84ab 0x22be210869a915b 0x19ea45bc1170cbd))) (q (q (w 0x1ec03e8309107e 0x19bc1c084b30666 0x1444228308907f 0x10742b2834e908b) (w 0xa14422867b0c72 0x1d0434b818307f6 0x153c21f84f50bda 0x12cc2518333107e)) (q (w 0x1a6c1d883d30702 0x6fc3308737109a 0x16741ed86470c52 0xedc08686090a6e) (w 0x17a445686a9114a 0x18e220ec66f005a 0x10fc1a785ed108a 0x1c7412d854f01de))))))) (q (q (q (q (q (q (w 0xdac29586e50b4e 0xf6c20e85790ae2 0x43408a86090b86 0xf4c1c084a30666) (w 0xb445b866f0762 0x191c3308737114a 0x17a431488ad0d52 0x1bc4368867a81df)) (q (w 0x17d41db82190006 0xf4c08681110c12 0x16c428c83ab0762 0x169c1b585a90dca) (w 0x3bc31a82070e3a 0xe01685e9116e 0x1bc433d829f0bc5 0x1b941b5803306d2))) (q (q (w 0x16c42d485a70a8e 0x8141ed80af0e3a 0x44432f86090bea 0x12cc1998117021a) (w 0x19bc314802d0702 0x1432001c5e90006 0x45c31b402d8262 0x1fb437786528067)) (q (w 0x52a077c34904f2 0x17da0a5c74103ae 0x9e443f425b821a 0xa84389888a8757) (w 0xecc1c084a30666 0x1be0dd806e883b 0x17120ddc0830de9 0x71c42645378216)))) (q (q (q (w 0x1d8a2b2c5590caa 0x7a4326459d8106 0x178e12681708b87 0x6d42fbc2670d12) (w 0x2232344c7b50456 0x126c2da46ef8506 0x22bc31c45b5909a 0x1bc614f82c5054a)) (q (w 0x17a237ac1bf1099 0x2bc3048713821a 0xc42482050afe 0x1cdc03d83f48fdb) (w 0x17a431486470cc2 0x1e7433d43f58fda 0x10242c3830906d6 0x1a6c1fd83f5068e))) (q (q (w 0x1a5c39b81230dea 0x6fc3a1866103ba 0xccc03d87ed0c8e 0xc1c084b30946) (w 0x1cda1fac6290bd2 0x191c31485878cc2 0xeb61d683628e6f 0x19ec1c084b30666)) (q (w 0x20fe00185e90c52 0x15c437283ab069d 0x128c199867b107e 0x17a41fa86290702) (w 0x4c42868666907f 0xa9436a82790c72 0x1bd434d883f058a 0xfd43f686470e6e))))) (q (q (q (q (w 0x17a442486290006 0x18d412e85e887eb 0x18a239bc3f504bb 0xd8c14f85e903d2) (w 0x81c38e85a706d6 0xe0442483f50c6a 0x19ec00183330966 0x63409184108fdb)) (q (w 0x18e434d864707fe 0x1fb416282a50de2 0xd8c39b834f04f2 0x169c28c86e506d6) (w 0x81c38e85b10b52 0x18a442483f50c6a 0x12cc25183330006 0x1de42e540038702))) (q (q (w 0x17443d885e687eb 0x1bc627d80028c53 0x174400183dd0af9 0x1ec603d86288e6f) (w 0x175c28580490e71 0x4bc29481710022 0x7040e185dd0252 0x77c12480af0b8a)) (q (w 0x15f408981db101e 0x1bc43d885e70456 0x1cdc00184b300f6 0x1644373404987ea) (w 0x11143af45918456 0x1b9c27983fb0762 0x177437a843f0bbe 0x204c31f812300e2)))) (q (q (q (w 0x8ac08987b30f6a 0x18a41a285e70b9e 0xfd41c084a30666 0x1772314c0490de2) (w 0x18402f86ef8dde 0x3fc1a7847b01ba 0xec41db83b301fa 0x15c43fc852b0dca)) (q (w 0x1f9c12480af0af2 0x8ac2be85bf0b8a 0x174c2f381190226 0xccc02486f10c52) (w 0x1cdc00183810946 0x1d0412987148093 0x1242e8405f8462 0x18608b80498b9a))) (q (q (w 0xb613c802d0e99 0xf7402480610dad 0x93c2f140dd8006 0x13d41d880ee81fb) (w 0x17ec3f385710dca 0x76c31b8497021a 0xe0425183330b2e 0x8ec294864c81ff)) (q (w 0x166c38a86530612 0xb2294c6610e86 0xd3a016c27910fe 0x1b9412480ef0f22) (w 0x15e42b886370a56 0x128c19986ad0a52 0x3be01683810966 0xa941fd876706c5)))))) (q (q (q (q (q (w 0x77432986550246 0x19340df87430dea 0x29c05783090c6e 0x4342fd802d01de) (w 0xccc07f87db0e82 0xc1c084b30946 0xa9437a865481df 0x7a43f3864d0c6e)) (q (w 0x1b542b1829f06d6 0x128c199802d0efa 0x156436c814b0702 0x21c04880d901aa) (w 0x1bc432e80ef00f6 0x18406e804907ea 0x2252016c0490e2e 0x1c1c12a404984fe))) (q (q (w 0x165a030c5dd0bbe 0x94c42c40d98e82 0x1d040c9815c81bb 0x3fe090888081df) (w 0xb600184ff0059 0x74a0a5c1170bf5 0x102c2428447043a 0x162c2b685190e1e)) (q (w 0x19520aec34f0ad2 0x13fc36c4255821e 0x152205c00307ba 0x22c2223c1cb0a0e) (w 0x102c00183dd09fe 0xa942da82548817 0x43c2e84255853e 0x141e27f814a890b)))) (q (q (q (w 0xc27f859d0059 0x132c3e587d08a53 0x22a432a80e1087e 0x13fc3b1452b89fe) (w 0x14ac07d85648b3b 0x1424009811709fe 0x16741db83b30ab6 0xa84152814b0152)) (q (w 0x13fc2e983b104aa 0x4e01880a7053e 0x4c0a5c1170b85 0xa7c1b5866d0027) (w 0x14a41a786d50ac6 0xe04251833309fe 0xca294c40b0006 0x14a4001803389fe))) (q (q (w 0x14ae2f580548a53 0x224c2ee812502b9 0xecc2eb855b0a12 0x2a415282a9076e) (w 0x6d42e385df0b8a 0x174424285b50226 0xdac33680a70062 0x1b542b1826b053e)) (q (w 0xccc27f81bb069e 0xb400183810946 0x173c29486f10816 0x2e412a415d8a52) (w 0x1d8c20e806f0a0e 0xd1c1348333054e 0x15c4372814b09fe 0xe0425986ad0af2))))) (q (q (q (q (w 0xa7c009829f09fe 0x1124059401389fe 0x22a43ba80b38bda 0x9e4162811709fe) (w 0x95643f864c8173 0x15c437280b9022e 0xccc27f801306c6 0xb400183810966)) (q (w 0xd1c13c83b10816 0xaa4377401382ba 0x1ff42ef80a90892 0x12140da85b50b8e) (w 0x29c13485e70bae 0x1772018c031053e 0x9f405cc5e70166 0x177a135c2790762))) (q (q (w 0xd1e09f81510ae6 0x141e00e813d02bd 0x100c39a8457068e 0x164c0da832b0f16) (w 0x179c2eb85d10172 0xe0425986ad0aea 0x1c442da45098396 0xd1c030801d0a53)) (q (w 0xd8c29885750b26 0x2b4018850f08ae 0x100c141878b0152 0x2e40da85c70766) (w 0xccc2eb84851156 0xbcc13483810966 0x9e428485d1014e 0x13fc135802d0762)))) (q (q (q (w 0x1bc40ae80130006 0x2cc2dc40138816 0x57413c83b1058a 0xc637880130c8a) (w 0xc431d83ab02b9 0x43c31b40318026 0x4c01885ce80c3 0xc62da86548027)) (q (w 0xa940a540b9822e 0x29c14f82070172 0x16a433683630e3a 0xccc2b186e506d6) (w 0x102c01683810966 0xd34041859c8173 0x4c00184a30172 0x2e61998381005a))) (q (q (w 0x11141a383fb080d 0x224c3fe84570bba 0x177c15285d70f16 0x162c1b1829f0b6a) (w 0x15a4053836b0b1e 0x6ec1a682ef0ac6 0x2e427f85d1036a 0x4c20580030946)) (q (w 0xccc2598381005a 0x4c01985ce8027 0x13fc3bc40138006 0x4e00180130b96) (w 0x9f4024851101fd 0x3c4295403384fe 0x3c422340b98106 0x1074019834f01e3))))))))) (q (q (q (q (q (q (q (q (w 0x6e425984af054a 0x1b942e9833303ce 0x16c42a386170b52 0x169c1b5874f0006) (w 0x2ac1c084a310fa 0xb4101840b0afe 0x72c05c40338026 0x9e42be85408173)) (q (w 0x1b9419980b9069e 0x185c2d48033053e 0xc27f85b10a8e 0x21f42d3836b0e9e) (w 0xb420583810946 0x2e41a640338026 0x1b9430b84ff0066 0x21f42d885a90a8e))) (q (q (w 0xccc001802d0026 0x1782001c3810946 0xb632b8013822e 0xc350800309fe) (w 0xee410f84ea8007 0x30c33540338ed2 0x1b6c2d540b98192 0x1d2c34d40c38a3e)) (q (w 0x3fe43682208193 0x52e094886b0c45 0xd3a077c1d701dd 0x6fc07f415d8092) (w 0x6ee44d816481ff 0x7d20aec6e502b9 0x58c0c9873b00e2 0x4c43a1886f02be)))) (q (q (q (w 0x19e431f87410292 0x1d620ebc6a50d2a 0x13c40c41e7825a 0xbbe230842684d7) (w 0x168a179c10d0bc9 0xa04299434787d2 0xff43ae80c28503 0x69c19988550d32)) (q (w 0x21a435584748187 0x48c1fe869908c2 0x19ac0e1808703ba 0x69c061804b008a) (w 0x19e41af8741044a 0x69c23184728187 0x5921fec74109de 0x69c028878b0f5a))) (q (q (w 0x1d4a061c7410186 0x19aa203c3330d96 0x114c0b84037806e 0x10763ac81708817) (w 0x109e02886df03d1 0xa7418782e107d5 0x21fc0f4832b07ee 0x111c1e4829c888f)) (q (w 0x1e1c20e444790fe 0x59c0c887410fae 0x4c4028841d82c6 0x160c386877c88a7) (w 0x163420444858952 0x4c420e44098952 0x12be25487fe883b 0x107c16384570631))))) (q (q (q (q (w 0x150c0f24319854a 0x103c013887888af 0x12440ee80278822 0x50c2bb4411891a) (w 0x4a40b842ab8556 0x13ae0ed81df0382 0xd22284c8170dcd 0x118c3c5450f8ace)) (q (w 0x112c1ef81710b46 0x13d427b84e509c6 0xa62295c32b0e6a 0x4442f945318266) (w 0x12022a0c3b90a67 0x15d42c485930b7a 0xaa41ec845906c6 0x20402484ae8553))) (q (q (w 0x21fc05480ad0cf2 0x1a5414e83fb0186 0x13c42f684450896 0x153c302856f09ea) (w 0x1a6435382a9021a 0x16941d986f5030e 0x1a9404786610be6 0xccc1a283b10a82)) (q (w 0x13f4353408f8006 0x196a0c3c0030153 0xc0c3829d822e 0xfec13e840888b3) (w 0x1d0c0ee86950246 0x9f43664409837e 0x181431f83dd0d2a 0x7ec0a580dd01de)))) (q (q (q (w 0x19ac07d814f008a 0xa94204807b010e 0x1bd434c81bf0666 0x37600186610b4a) (w 0x4343638403088d 0x1a9c06e81d70cf2 0x116435286610df6 0xd1432185e5011e)) (q (w 0x23e2e9800306be 0x36206ec76510c1 0x16943358715010e 0x3ec22c86a50cc2) (w 0x190c2f2808f0476 0x196a047c00301ba 0xc841fe40d98152 0x4c420884d681df))) (q (q (w 0x1984229844681f7 0x45c32d80a90d4a 0x190c2f28679021a 0x136426386e08297) (w 0x23c1be837f0296 0x23e001835f068a 0x143a0a5c4e90fa5 0x9f41fd8319088a)) (q (w 0x15a42a985630b1e 0x1a9a0a7c3330ea6 0x45c2f241d787ba 0x61c18cc65b0477) (w 0x8c406141878006 0x15c4372877d0187 0x43430283dd0d5a 0x1682118c4a90666)))))) (q (q (q (q (q (w 0x102611883fd815e 0x1a94260845984fa 0x11413b44c78006 0x10a420e881f0096) (w 0x131c353441d8262 0xc352841d0d2a 0x10a600186790bca 0x30c295826f0909)) (q (w 0x9e434a8605015e 0xccc43f841d021a 0x1a9421485e50006 0x34c00f40c38006) (w 0x10740868429888e 0x1794242c67910fe 0xd14061837d06fe 0xc35281e106be))) (q (q (w 0x1e2a061c08f030e 0x13f42f34187834e 0x52c2b844c78eca 0x1d9426385e88297) (w 0x13663b280c2898f 0xaac2b8807d0f9d 0x1714154814f0a3e 0x174c26083330bbe)) (q (w 0x1f6120827d0952 0x2041d887b7095d 0x171415483fb029e 0x1f405580b10bbe) (w 0x174c260833304fa 0x1d2c2eb84a90482 0x122c26e872f06fa 0x21d41d185dd09ae)))) (q (q (q (w 0x131c26c84d7091a 0x17a203ec08f0186 0x22aa03ec07d09b2 0x53c2f385d10772) (w 0x177426084a90bbe 0xd141d180fb0bae 0x1d9426e837d0e96 0x20603e80c3011e)) (q (w 0x137440083f30a11 0x1f6061807d0102 0x18cc040c7650b99 0x147a03ec07d0006) (w 0x23e1fd84070296 0x13940b8875505dd 0xf7c0dd40c38926 0x16d40e286b10622))) (q (q (w 0x1c2a0a5c151109a 0xc2c1614125824a 0x10520ddc2d305ae 0x6ea169c133051e) (w 0x2f4099828f108e 0x14ca05ec0510b4a 0x16ac34c41bb8106 0x9ca203c13f02a2)) (q (w 0x1c240bf44158eee 0x5660c88158895f 0xc0c8c4fd0d49 0x131e001865b0d4e) (w 0x6e410084af0ed1 0x13662568806895f 0xa7c15285b50d31 0xc11d44e986c6))))) (q (q (q (q (w 0x44c2f944c7898e 0xc9423b45098772 0x143e05486a4864b 0x147e2e884fd0bd1) (w 0x147a299c4fd0ba1 0x5fa28fc4c70eca 0x147c2f345418e06 0xf0228fc4c70eca)) (q (w 0x177a2adc6bd0e92 0xee40a745658eca 0x12b408b81130b8a 0x159e36384dc829f) (w 0x53c2b7c74b0ac9 0x15ba0a7c0030ace 0x173a0a7c14f097a 0x1374263456f8eca))) (q (q (w 0x147c0a7807c8ae7 0x7409e414f898e 0x15fe3b285dc8aef 0x1464207812303a5) (w 0x87c019856d088a 0x44c02a85c50ed2 0xccc3b285cf0372 0x12343d084ad0396)) (q (w 0x1d942f4403389ae 0x15fc01984df03a7 0x53c263851f00fa 0x53e3b285e68067) (w 0x15ca019c033098e 0xb22019c03306fa 0x85c2a9811d002a 0x1c2c1a784d90ad2)))) (q (q (q (w 0x5610081b9095a 0x1b4a08ec5410a85 0xd3210bc29f04f2 0x1b940bf834f0502) (w 0x51a10fc4ad0e06 0xd3c1a68369002e 0x1b942c4817f03a2 0x7942a185450e06)) (q (w 0x51e0dc84ad0666 0x1ab2092c2830249 0x75c30241e58b6e 0x87c22b41d7821a) (w 0xccc1ec83d50482 0x1f2140c2010372 0xda600185e50376 0x115e1df83c90b45))) (q (q (w 0x75e00181d70bc9 0x20f2263c0030375 0x19e228fc1b90402 0xd3c13c827d10fe) (w 0x1bec35685710dca 0x1f425680030666 0xc2f281d706d2 0x6ee0dd85e48a83)) (q (w 0xd3c2b1836b09d1 0x13a637d833304fa 0xd3c2b1836b0759 0x1bec03e84ad0666) (w 0x12b427486790756 0xeae00180a700fa 0x190c05782f30c09 0xc0eb85e50756))))))) (q (q (q (q (q (q (w 0x5c21b4c3690a82 0xeb627b83ab889a 0x13041ea8241028d 0xec405941478402) (w 0xd3c1a6854184f2 0x207a2a2c5710dca 0xd3a2a9c5ed0926 0x1b9426387710a82)) (q (w 0xccc25c86ad0ae2 0xc2f286a7095a 0x154c096843e898f 0x19e2096c44909e2) (w 0x7a434c8363054a 0x158c188845f06d6 0x20c190834d08de 0xefc1e485f30b46))) (q (q (w 0x112409683b10796 0xc25683330972 0x190c26380a70d4e 0x1682096c0030bca) (w 0x6e426081e5047e 0x75c09683fd0402 0xda434a85e500fa 0x179414e80030066)) (q (w 0xf7c420412d8006 0xc320ebc227046a 0x11240eb87c907be 0xc8419387b883af) (w 0x154c2ea80b309c6 0x11342fb42278bda 0xc3627b829d836a 0x3c20a3c281028d)))) (q (q (q (w 0xa0603e83dd0106 0x9040f280af01e1 0x1e842b781b90402 0x1f404184b9025a) (w 0xc6c02040f18502 0x147416d82c9058e 0x87c28185110aa2 0x174c0248015024a)) (q (w 0xd8400ac2010372 0xf540a380b10156 0x139c03e833307b2 0x174c07884b90066) (w 0x13e420d87468083 0x13842a385bd0912 0x542bc85710b12 0x51e15282a90e9e))) (q (q (w 0x15ba10fc7650259 0x10609687a10082 0x84c10c87330f31 0x54024829f09b2) (w 0x5610081b909ce 0x9fc13e85110241 0x48625684d90a36 0x138409082190a6d)) (q (w 0x5c281857a8243 0x7441a7834d0776 0x15c428c86e502fe 0xb64150874f0af2) (w 0x177c2618121002a 0xcc27384ad0666 0x2ac058812d01e2 0x171c25c81b903ca))))) (q (q (q (q (w 0x1f410082410f2a 0x79405880ab028e 0x15bc0dc82010482 0x1f425683330f42) (w 0x174c07884b909ce 0x10410f8033025a 0x4b40018566802b 0x20c2fa4015802a)) (q (w 0x4b400a81d2802f 0xce2688566802b 0x15c41d9806f02b9 0x1dec15582a90af2) (w 0x171c05782490d7a 0xccc2e28055021e 0x174c03e84ad0396 0x1d2c2ef82a50982))) (q (q (w 0xcc2e881130bd2 0x1372020c76501ba 0x45c2e5406f8752 0x10430a804100fb) (w 0x1e0c3dd86108083 0xfcc37e40b18916 0x9a402440f18456 0xf7412481e48093)) (q (w 0x51e28c81cc8243 0x1020aec4ad1055 0x10cc2b3402d805a 0x130c01684d10aca) (w 0xb143fb402d89ae 0xb42bf84dd0d8e 0x135c24684d1068a 0x10622f846e805b)))) (q (q (q (w 0x1f1a090c0af0241 0xa409c8299045a 0xffc224840d081e 0x4860dc81208273) (w 0xb4001812d0c49 0x746016823a839b 0x4dc10fc7c70531 0x9a610181208483)) (q (w 0x11842e4829d0b9e 0x6d42be87fd0f16 0x12cc134427f8966 0x175c13f85ca84d3) (w 0x9fe2f481d10bbe 0xa243dc831f08ed 0x103c20684e30f9a 0x9fe08b827e8503))) (q (q (w 0x52a150c4610f15 0x5440b2805101ae 0xaae0d681648553 0x1e0c3e484930501) (w 0x1c5c2e642818892 0x13941df86e68593 0x117c230817110c6 0xcac441878b0e6a)) (q (w 0xb2408b81b50bae 0x177a13fc07d04fe 0x9fe13f82c9822e 0x103c206822b0481) (w 0x187c1ff84490272 0x87c20641398fd6 0xffc40f84490266 0x87c08b85dc843f)))))) (q (q (q (q (q (w 0x10dc09c82c9068a 0xafa120c345058a 0x112418585dd1046 0x118423a847110d2) (w 0x8b43aa81b50b92 0x1902164c35f0446 0xaac13480d703ea 0x11c40cd819d0d36)) (q (w 0x4342e484490c06 0x177c3488631036a 0x904111822b0592 0x9fc16284370272) (w 0x4e60e881cd068a 0x7361478133105d 0x1772009c0130271 0x10c408b85d70502))) (q (q (w 0x4e600981d10006 0x172c2ee81ad1125 0x4e411181170bae 0x4c0e880030862) (w 0x3cc02c80568273 0x16609c88b480af 0x1640e884350005 0x43c30040138026)) (q (w 0x3ce0a385b080b3 0x1f3209cc1490a0d 0x4342e841478f92 0x18ac13481d18bf6) (w 0x88e009802d0cb6 0x6bc09e802904a9 0x19540a8884702ca 0x14400184030862)))) (q (q (q (w 0xf7c44842418c9a 0x185412086530f92 0x88c31b85d10c9a 0x906009802d0cb6) (w 0x10d4329821f0ca9 0xd1412082c5086e 0xb432d80030c2a 0x82442b421f8026)) (q (w 0x594105c3df0416 0x14411186370a0a 0x193410f86150ba2 0x196c00184310caa) (w 0xc2120c013005a 0x592018c6550e22 0x8d40d382558292 0xcac398846e84d3))) (q (q (w 0x9a4290864d0b86 0x18dc2cd8031082e 0x87c22482d30446 0x174402882410ca6) (w 0xc6009864d0c2a 0xbdc17d88530ba9 0x207c20681330532 0x194c32a844907fe)) (q (w 0x18541628437086a 0x88e101882c843f 0xc10f80310cbd 0x4c1a2802d0cb6) (w 0x5dc13782d08063 0x54c22e80a508d6 0x2440438559056e 0x1744028885509d6))))) (q (q (q (q (w 0x112c23b41538c2a 0x19542018152843f 0x10dc32680310862 0x4c016865b0006) (w 0x1d04230818682a7 0x193430a803102a6 0xc2188655086e 0x54e009802d0cb6)) (q (w 0x11dc3d682cb02c1 0x10d40d3864d08e2 0x1e0c32a8741044a 0x1434207849307fe) (w 0x194c22486150262 0x4c32d800302a6 0x1ea2009c031005a 0x5541d6402d88be))) (q (q (w 0xc627a849309ca 0x11ba0a9c44b0f51 0x424312416188c6 0x13940aa8170830f) (w 0x1f1c30641558926 0x1e0c249840d081e 0x7542e542418892 0xa942ad825a84d3)) (q (w 0x6e42e5874b0c42 0x184400982690c26 0x2d63128187016a 0x61e18e83e907ed) (w 0x13c212dc4e50815 0x13da134c45107a2 0x96e11a84f504b6 0x8da137c4bd0f39)))) (q (q (q (w 0x6e40bf42378412 0x96e1e5825a84ff 0x16a011c0230f45 0xe34443405b8602) (w 0xa3e1c386a28503 0x147a155c4a510f9 0x129411142b78976 0x9b6136872c8447)) (q (w 0x107a164c4ab0b65 0x133439242cb897a 0x1b6260806c85a3 0x612090c4b90241) (w 0x13040f241858282 0xb4e1d2844683cb 0x612165c4330595 0x9f43b94185897e))) (q (q (w 0x135c24687f685b3 0x8cc1e586fc85b7 0xf8c1df83f68467 0xc6e3b285ca8603) (w 0x13d427b84e50755 0x521a7c235063f 0x10cc00a42f185e2 0x159c00986a10192)) (q (w 0xb6c34b40c98636 0x3242b382c5068a 0x60c1e5834e8193 0x2ac0bf811f0b8a) (w 0x1b40dc8201024a 0xdac2e682b70e8e 0x158c3b285470a32 0xccc16c84330ada)))))))) (q (q (q (q (q (q (q (w 0x1b606e85d30026 0x15ac05983b10d75 0x73c26c853d04f2 0x80425682410426) (w 0xd142e685dd0372 0x1b416280130666 0x3743b285e1002a 0x4c18d85670192)) (q (w 0xbc421985de80db 0x12a416c85690b16 0x1774009833304fa 0x1b407d87650e96) (w 0xd1418d8567058a 0x2ae1df87a880db 0x175a036c73d00d9 0xf8c1a340c98746))) (q (q (w 0x47e03685e481bb 0x85c43f4125821a 0x1fc20c1c33303d2 0xb642748563014e) (w 0x19e210bc6fb0666 0x12b432182170306 0x1bec05a811f0c66 0x49430286a707ba)) (q (w 0x804090424180da 0x52c188803c85e3 0x9ba01ec54d0842 0x19e401e86990a8a) (w 0x12b4199835f0306 0x47c32183dd0df6 0xbc41208695016a 0x4c09286050d4e)))) (q (q (q (w 0x79201ec06d0c66 0x6e411f80af0402 0x52e2548216824b 0x2e20f2c06d0c49) (w 0x17c0a481a7003a 0x60c312405f8e82 0x47c179860507ba 0x1b437d86a70952)) (q (w 0x5c42498876842f 0x6543a087c90f06 0x1a54448844908de 0xf4036832b042e) (w 0x2e402f86dc842f 0x1a641ee86f50c0a 0x1a7409684330296 0xf40df806d0d4e))) (q (q (w 0x85c33c86430c4a 0x3bc22b405f80da 0x794098863f0aa6 0x190c01e805f0d2a) (w 0xc74004405f80da 0x107431240b98646 0x1024312414b8d2a 0x1bec353803d04fa)) (q (w 0x47c10b867900be 0x47c01e814b00da 0x116434a403d80da 0xd0c24f405f883a) (w 0x7cc0b882e509ca 0x217c20082c303de 0x1400f884702c6 0xb4c39a8029000e))))) (q (q (q (q (w 0x1443c6832b10fe 0x196c10c86b30c86 0x181408881170be6 0xdf41a2835f05e6) (w 0x17941bf867903ca 0x1b431984ad007a 0x734294401f8806 0x112403f82c2823f)) (q (w 0x28c08f878d0656 0x1acc32180bd0612 0x18142f9865b0432 0x1a540868111022e) (w 0xd7c31984ad003e 0x794028837d068a 0xf42f2837f0cf2 0x10a443f401f80da))) (q (q (w 0x1212051c10d00ff 0xd7c1a2837d06fe 0x79401e85e5003e 0x198416940bd80da) (w 0x7c229810d017a 0x19e42f2834506be 0x794036803d06fe 0x4ec08680d2803f)) (q (w 0x167c0ee817901b6 0xe9c0ea84d50922 0x7c03d835f0b96 0x1bc16d403d816a) (w 0xf61a2803d0b96 0x1b62f880830c59 0x17ba037c0170c69 0x42205ac62b0106)))) (q (q (q (w 0xf6312803d06fe 0x42c2f481210b8d 0x1734009820100aa 0x1cf400f87a10b9e) (w 0x178400a40bd8eca 0x1d942ef85dd0866 0xe8c1a280fb0026 0xcc01e80bd0e96)) (q (w 0xf7c12a40158e7a 0xce2cb82250e82 0x7a05ec4550011 0x5431980150376) (w 0x144019807e81a7 0x107433c810d0d8e 0x190c05386f48067 0x1a9c37d805f0462))) (q (q (w 0xcc219869904fa 0x4b41af834500f6 0xf420e86950d3a 0x54069801f0bca) (w 0x20c019863280bf 0xdfc2f281110be6 0x1ec01e801500be 0x561a2835f003e)) (q (w 0x7e30c84370c3d 0x541c087e10025 0xf60c185e88067 0xfdc157828b0155) (w 0xe940f4887f05a6 0x1c4c01e83d30bd2 0xd7c331832b04ba 0x128c00184b3068a)))))) (q (q (q (q (q (w 0xf600a83810066 0x17e34b84310d35 0x13fc00a8003007a 0xf600a83810026) (w 0x214a03fc4ff0c69 0x102055c4490796 0xf2414c87b90656 0x4cc0558227077e)) (q (w 0xd141ff87f3081a 0x541c0801304b2 0x10601e84490066 0x69c39881e90bd1) (w 0x19ec195889108de 0x10434d84350892 0x540018033007a 0x541c0801309fe))) (q (q (w 0x1060f08586807b 0x2ae2ee84310bbd 0x554129872f0235 0x198c195826b0e6a) (w 0xc265815110ae 0x541c0801304b2 0x17c01e81bf0066 0x1bd402080150006)) (q (w 0xcc00a800300be 0x1e140b84041807a 0x13fc020405f8e82 0x10600a83810026) (w 0x34e21b84310ced 0x34c33a84350d21 0x4c27f85e881a7 0x7a206dc0150702)))) (q (q (q (w 0xf2433187a9055e 0xcc00a8003077e 0x11435540fb81b6 0x2154434878b08ea) (w 0x17c0b781a708c2 0x36c1af80fb0a9e 0x4c27f803d0066 0x28a009c0150702)) (q (w 0x4c06940a3874a 0xd7c02080db0146 0xcc00a8003068a 0x3c00482768007) (w 0x124c3c180ef001a 0x154c40f83bf0792 0xcc01e80030262 0x4e24984f48007))) (q (q (w 0x1bfa00ac04504e1 0xd72019c08b067a 0xf242ab4025804a 0x5ec09e403d877e) (w 0x5c2020c15f003a 0xf342d140a38326 0x1f1206dc49509c6 0x13440282d70676)) (q (w 0xbdc14d404d851a 0x34007827081df 0xd6a07dc2950522 0x243e0800f04ea) (w 0xf742fd4109801a 0xaa208fc1170cbe 0xf140a880310416 0xa6c42540318996))))) (q (q (q (q (w 0x59404480148243 0x561aa880506ae 0xd9c0e783310f55 0x1d441e0412d88fe) (w 0x4ce0dc8201015e 0x169c2a3836b10cd 0x4ee25984d30b62 0x171a094c12903b1)) (q (w 0x2741ad414b815e 0x3c004800d04ea 0xd920aac45101f6 0x7dc0fc813f014e) (w 0x60e249878282f3 0x17b405984e301f5 0x6ee27185ec8327 0x22820e6c49506a9))) (q (q (w 0x4ea03ec62500fa 0x4ee05783dd0492 0x24007810f0bf9 0x18c03541d5801a) (w 0x37408d81ab0086 0xf141aa8023079a 0xf141cc86930656 0x10e2e4831e8047)) (q (w 0x5c2031c2030275 0x13940f383df1082 0x20da09dc4490926 0x53405241e58642) (w 0x72415f849f099e 0x1014003800507f2 0x1ec1ad82790536 0x13d42228213039e)))) (q (q (q (w 0xb84271833b09e2 0x11ca0e4c16f078a 0x7240ea844b064e 0x13c20e4c1b50f16) (w 0x1061e284e30082 0x66c020888303a9 0x16a428c86af0392 0x80c0dc82ab0b62)) (q (w 0x10c0da835f00c6 0x7260f0862f078a 0x1620eac1170b99 0x18bc0ea80630392) (w 0xfac0cd804080b3 0x175c07c86930f16 0xd7c02c83830afa 0xf140218117036a))) (q (q (w 0x16608b85ce8083 0x3e60b581b50271 0x10c07c804100b1 0xa842eb4041878a) (w 0x6d408b84370156 0x10c02081170bba 0x10603e88b5078a 0x1fec271844b10c5)) (q (w 0x45c020822b0dce 0xf1402181e5078a 0x10611d807d036a 0x42202cc1530ff5) (w 0x2ae17486b50896 0x1c0c2d4866309a5 0x84c055807b0446 0xf141ce82e900b2))))))) (q (q (q (q (q (q (w 0x12cc2f482030c5e 0x197c099860880b3 0xf4c08681e9053e 0x1642f483c50d26) (w 0x8643d586b280b3 0x1ea42fa86090676 0x43443f82870cbe 0x19ec2f483c50222)) (q (w 0x18bc02c837d0706 0xc9c1fb40598c6a 0x1ea4099c3eb0213 0xf141ce810d05d2) (w 0xc442782c28273 0x24c39a813d0c8e 0x17a409c832b03d2 0x1661e2835f00b2))) (q (q (w 0xf141ce80950155 0xcec40485e88157 0x17c0d388830f52 0x16602c83c50a9e) (w 0x43417481330f4d 0xd7c2e883c5073a 0x22421382728267 0xfac09e833b06ae)) (q (w 0xe6408681e90126 0x1a4c39a85d10273 0xf141af81330656 0x4cc05585d08267) (w 0x2024135811a8157 0x66c3d3833b0602 0xe64195878b1106 0x153c02f81a70156)))) (q (q (q (w 0x16427f81330132 0x14bc2cc4059878a 0x16ac0a2818b050a 0x1a6c1fd82a50596) (w 0x2bc05686470062 0x14641b5858f025a 0xe0c26985b10b4e 0x18d41e98219040e)) (q (w 0x1a5c32f867b0cc6 0x4441fb86090bea 0xf141af839d021a 0x18bc19083030966) (w 0x69c41b40998bd2 0x153c19080ab80be 0x46a04cc3c50132 0x6dc0bb80ad846a))) (q (q (w 0xc3c3c581e9034e 0xe643498187062a 0x2661e28099015f 0x52427a84950029) (w 0x48200ac1a70a42 0x5e2090c3c5100a 0x123c24a849d0fa2 0xc432a80150242)) (q (w 0x17ec08f80630c6e 0xd7c1ce810d0222 0x10dc1c184a1078a 0x174431586530c9a) (w 0x2aa00ac09905ba 0xf1400a80318a9e 0x16404c84ff0642 0x561e28059015e))))) (q (q (q (q (w 0xba41f581090b45 0x17941e2839d021a 0x10403e801506be 0x6dc027806680b3) (w 0x148404e811b0016 0x13e07b832b0272 0x202404680230cd5 0x3dc02e804f00be)) (q (w 0x168c06e833b06ae 0x13439a84f10896 0xcac295869301b6 0xf141af80590732) (w 0x8e03e8041002a 0x101c053836d0b29 0xa9432181f703f2 0x10940d186990a92))) (q (q (w 0x13d4226823708ea 0x1274198849909e2 0x4842f9848f092a 0x1a541e2839d0222) (w 0x179431986790cb6 0xfa418a830f0c0a 0x1bec19082dd07a6 0xfdc1ce85e4809b)) (q (w 0x8c19083c5009a 0xc403e8041002a 0x8c190807d078a 0x69c0db80ac8063) (w 0xc54187878b03d2 0xe642958693030e 0x10400a80230062 0x64a00ac3c500fa)))) (q (q (q (w 0x54011c5ed0276 0x27200ac07d078a 0x1254090403180e2 0x3ec0aa883a8083) (w 0x3413a404d878a 0xcc04b849504d2 0xf1407d804d1096 0x5608380148067)) (q (w 0xc026c1170bb1 0x5434284ff0c9e 0xc00a86810006 0x1662a7805e809f) (w 0x5402ec7650bb1 0x5c200ac04f0006 0x73427a404f8356 0x19e004827480c7))) (q (q (w 0x1f634d84350cf5 0x123c2e48261060d 0xf140114097893a 0x2660b780588047) (w 0x2ae19c838706e1 0xd32057c45f0f35 0x3cc26940db890e 0x37625282070432)) (q (w 0x3ce25d83dd0fdd 0x1d410680f501cd 0xcac17440f58202 0x47e1df86d08213) (w 0x132434f81a102e1 0x176c172884306e6 0x40c08f846d08d2 0x540718101020a)))))) (q (q (q (q (w 0x13d40be83f7021a 0x38e27183bf09e2 0x5407187270bb5 0x2c16040e3821a) (w 0x83407a80e706e6 0x198c06e410189ea 0x197c2fa806f0c6a 0x18ac124835080df)) (q (w 0x13fc2fd80b50c6e 0x14ec316406f80de 0x19342ff875700da 0xe143bf806e80db) (w 0xac09f812300da 0x16c23482e710b6 0x39c00984f70132 0x3d406080d501ae))) (q (q (w 0x210c32480a700ea 0xcfc39381010992 0xa5c088811701c6 0xb941fb81150bda) (w 0xd1417083bf09c6 0x13fc3474013823e 0x45c009802b8ca2 0x20a439340138006)) (q (w 0x176a02dc3bf09c6 0x46c02d806d8006 0xfdc197801301c6 0xe142eb406f877e) (w 0x13dc14e85ca8133 0x192403a80f501a2 0x1c9c08084c91086 0x38c17285db067e)))) (q (q (w 0x44c271811f0006 0x4e00983bf00de 0x13dc126846d04cd 0x1d407a80d101ce) (w 0x40426488430c92 0x138c172833f0e4e 0xefc08980e307ee 0xefc1fb832f0236)) (w 0x2dc05b01c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,83572682702980),(9,9335052420825329115221),(10,2072663),(11,702630816807034901),(12,792726454290980997),(14,96768366002309),(15,1026930677478531177),(16,999917328065290393),(17,139103590588585),(18,8117540287062857785477),(19,8449626715836416032917),(21,117660630065238),(22,1076487319165960318),(23,108203214755541699262603271),(24,6641530511650326749316),(25,626466878925328667387899576472),(27,9150337241971252297848),(30,1139532215988371540),(32,76473819383089774087209160),(33,139102986444974),(35,1031442525657964679),(36,262470492295739760873408970758),(38,14228660308),(39,102266461061265),(42,810733705034899477),(43,386578382959305066761281567924922548912145),(44,139102986346670),(45,76472749431401102421065880),(46,16711843924),(47,1139531664151920812),(48,100066228961334),(49,9335043411976606220476),(51,8043730788922128744582),(54,139102583455829),(57,896324638145159302),(62,1035937873914699881),(63,98964167204916),(64,16711581748),(71,1393954483208468545276599381456186535232176150),(73,990909029500002437),(75,9335002866933965447337),(76,900803496478711893),(80,954862087519273109),(81,105015844151468),(82,130857387475110),(84,136347831435329),(85,1108007568553976006),(86,76471642491625597457072272),(87,1108012517295775942),(88,1139546508028608564),(89,139103590645956),(92,119860794826885),(94,9335119974269313196165),(97,9335183040058936885417),(100,16711352392),(105,1035953272043544681),(108,136352327770232),(109,56498437090246746967971531993240739860),(111,986407080079966358),(112,105565935476894),(113,1139532766214029471),(118,4503234732205480656826965045690510),(119,1026935627428962436),(120,9335079441322038698152),(121,103367843441905418388299807),(122,12684845207),(124,8412584592957033013417),(125,1031444175731146949),(126,106115691372716),(127,9076667382909313130665),(128,2821384588200852884374980965770332882724946075),(131,2040021),(132,1139531116745236689),(142,93997118714294714619019293),(143,1139532766214029513),(144,76472970778817538450620616),(146,232759326963799324054486687775),(147,1315106069726666756),(148,846776247694762153),(163,1139536612759666865),(165,711652309847171095),(167,16913473660),(172,1035927981732978822),(174,1032478869355378396349382189109),(176,129756332417199),(180,1751958533056086060),(182,1026924081684324520),(184,12483674284),(185,37480722203628425615786021),(191,93090424349583742737989661),(193,139103590703292),(194,886458763716739079472035536943),(196,93696104703966975552249871),(198,11363739315200122454036),(199,128452426897000134244352014),(200,1135043454063018049),(203,1107986125795221654),(214,106115355779241),(221,139103590645979),(222,16912466041),(232,12885426206),(233,2039934),(234,12953485364),(235,1139536613699035293),(245,1785067471473744778998824801976342),(250,104465886920854),(254,968378385771700374),(255,74357461157846294518423702),(271,139102181236912),(272,106115557138606),(273,11363739317949035880468),(279,139101979811997),(281,1139536062198382749),(283,7084410015749225414812),(284,1135011022027219100),(285,16644579448),(286,93695551342177711003418671),(299,1139529467276329108),(301,139103590269085),(310,32039670540121858879045636),(312,108311694327940),(313,109411205955716),(314,116008275722372),(319,93090424349583742872231965),(320,127008291610825),(327,139102651064453),(332,954875284611965060),(334,9335119960524209971369),(341,13872496536165005320245),(347,11437553318590417379350),(352,1035941177416278150),(356,93091014604860055328292869),(360,8191327264456335212694),(364,102762421305909871135760404),(367,112709740839044),(369,113809252466820),(371,120406322233476),(374,126034354072504369630814285),(375,1108012517094187174),(386,108203214755541699263078479),(390,9335043399330544672937),(396,16643981376),(397,2039976),(402,129756131041456),(421,12544200349672429617172),(441,999917878962077846),(444,118211393167510),(452,1139528917520589001),(453,16711868629),(457,16711868617),(458,120960709157065),(459,16711868569),(465,2040009),(487,933433389125461019410175533076),(503,1108003719927611542),(506,1376320),(520,9113723013288842141860),(521,1130533264211607716),(522,9076694401208206639236),(534,8412688192242479177875),(540,8043748802220925706372),(541,869295344739147911),(542,981902380337037398),(544,139104060186781),(545,972891882211819653),(555,1139547059999326328),(563,131407076245678),(572,3088693),(573,139103590645948),(574,3383607),(576,7748766872050519959116362566647870),(599,309511609325692414004512071709),(600,15436030071),(621,3514653),(642,1040437078246555702),(644,9150454324015550668885),(645,106115489980583),(647,138555109081153),(649,1032474637598514425730978979908),(650,9076662876011016405140),(651,262470492037476332793191841836),(652,3547445),(656,864795044384989340),(657,129757876101316),(658,2040023),(659,10200793116),(664,69218825511269061470003365),(665,105563317854333),(666,968374537145360519),(669,36572293687334791498874900),(671,1026940575633997924),(675,3547447),(681,139103590645924),(682,3514697),(683,981901280825409620),(684,864771401797632064),(685,1764780107389852886432211284672543),(686,1134987379439861884),(687,80273342496894),(688,963850593599782998),(699,68915413338628502156787877),(703,16711975012),(704,819735405523927094),(706,1035947774888738918),(708,3514711),(711,3383655),(712,1139531664957284500),(713,3481959),(721,1117012568181407864),(733,13208413748962578186278),(740,139101174472878),(745,67),(758,139105000005852),(773,139102651064468),(774,954875284611965093),(775,1139528917520392345),(796,1026930674659663941),(799,1031427681043259561),(804,9076798002144061571207),(805,100059920719903),(812,139102651064516),(817,1026930674659958889),(818,138546787590209),(819,16912425025),(821,1116972980930379896),(824,122060556402895),(831,549710667369995835210221011076),(836,1139516820879220905),(841,122060556378313),(847,1035941177416278183),(855,3416421),(857,287228385649131817761157406740),(858,9335115471769868869780),(859,93696104730989123407880214),(860,93694961032856553415680031),(863,7969952822025367224453),(864,139104798736604),(865,138551418126366),(866,119307280253000),(868,8117540287063797440665),(871,11400380605617169432624),(878,103366241173637),(881,881448370657337257603008897060),(882,3416405),(883,1139548159443738805),(884,968378385771675798),(885,1040449725718405270),(886,972894631594926281),(889,118210990170247),(891,93696436785893249061896230),(892,1139532214645030940),(896,972890232944377992),(897,3416373),(898,139102986543292),(906,855784546259771542),(908,117658012532800),(909,139102986403949),(911,972895730300870806),(912,107900983300638041969311782),(913,139104194699472),(915,139102919516314),(916,1139532766012637389),(917,102762974708232081482604564),(920,131407076188334),(926,2039897),(927,9261373529272213880982),(928,139100905971886),(930,93696104730989123407880230),(933,2040039),(934,8412616123095850721344),(941,1031448573777313925),(944,1108007568553975958),(945,10268180508),(946,2039961),(949,9076770979996205965510),(950,1108005919353659590),(951,972895730301067411),(960,9076798004892840640662),(961,139105000005820),(964,124806717800596),(967,16711876819),(969,954848893111279751),(971,1139529467276443796),(975,869295344537821334),(976,2039991),(978,8117540287063797440645),(979,981897982156210240),(980,119860593524862),(983,107598678076773038438522948),(985,1139516820879220900),(986,9334921796642577686697),(990,7969961829224622252167),(991,102762974726249779869425732),(992,8412697195593711812805),(993,8523368657784785150088),(995,139101979844796),(996,139103590383803),(998,12953534641),(1002,68916741666351189388239046),(1004,1067478469435760772),(1006,767558491468895913001336619015),(1007,995412079304810661),(1009,16644374593),(1010,74357129233564152391721113),(1012,139104999956668),(1018,9076770979996407218326),(1021,139104060350652),(1022,15839338672),(1025,3088695),(1026,990910679573217413),(1029,8117540287063193264261),(1030,762606126184779812882075762717),(1032,8523368657784919343254),(1033,626461740068109465145184551058),(1034,9076770979996205965462),(1037,972890232944361608),(1038,8191327264457945718919),(1039,139103590695076),(1040,1139541011276013700),(1042,76473782453540939986329746),(1043,1130525566757953671),(1048,990910129817165977),(1049,972888033719410823),(1050,972895730904801415),(1052,609133602681357536394053042308),(1056,129756265054383),(1057,9076798003793396162710),(1062,1040432131183288470),(1064,71637267500358471861739718),(1067,1040435979809603750),(1070,9335079442971306139816),(1072,16711352374),(1073,119860593524888),(1074,119860794826887),(1080,139103724937380),(1081,116010624778388),(1085,139102986404013),(1089,16980222128),(1090,999917878961578119),(1092,2150158272886700134584118252052486),(1095,999917878961954963),(1096,139103590490288),(1099,139104060407987),(1100,107598678058758090038738980),(1102,9076766458802244731033),(1103,126034796753829742013726788),(1105,118760746303684),(1107,9076667379610442629270),(1108,138551351042169),(1113,106115086336030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710841,get4 s2710841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc02d84dd0d15 0xefc1fb832b0026 0x2d63b2868a80df 0x6e4100811d056d) (w 0x3d427a40d58c86 0x37608084c91086 0x44408f80b50e4e 0xb94001801300de)) (q (w 0x4e07183bf09c6 0x1c9c02d811101b9 0x38c1df84e305ca 0x42400a867c80b7) (w 0x16c00983bf07ee 0x16e00a86508027 0xefc1fb832b0025 0x1be27188248027))) (q (q (w 0x37607e81ff02e1 0xb0406e822d10f5 0x1d4072807706f6 0x43c089806f0016) (w 0x133439383bf05ca 0xf84009838d067e 0x1d611684f680df 0x13d42e485ed01f1)) (q (w 0x1de27183bf0dce 0x1bc03b80150c39 0x1a2407c804280df 0x6b41334077878a) (w 0x3f40a3826681bb 0x38e3d9822b026a 0xfb433e888f1025 0x8cc42e80f1078a)))) (q (q (q (w 0x1f62071c01501c6 0x186c32c87fb0dd6 0x7ec0b5822d02ae 0x1c26680c7114e) (w 0x5430e81c70016 0x39e156837081cb 0xe1c147809d0f2d 0x186c089861d0672)) (q (w 0x396071801501ca 0xf94055888f1071 0xce41c3828f0066 0x186c037861d099a) (w 0x2ae00a80e301ca 0x1dc05540e38046 0x31c453407781c6 0x2ae0df87b51026))) (q (q (w 0x2aa03bc0770bb1 0x93407540ab899a 0xd0406381f900f2 0x13da03cc4cd038e) (w 0xddc1f68273017a 0x2f61c6837906ea 0xf941ba83f30619 0x1bc05e83ef0d3e)) (q (w 0xa7427940bd899a 0x7ec13080bd092a 0x14d442681f9114e 0x44c0878079099a) (w 0x1c542e440bd80de 0x1e0427a40e384c2 0x125c24e80e30fd2 0x37205ec4cd017a))))) (q (q (q (q (w 0x6b206ec1c503da 0x57a071c2670422 0x3f413181f102f6 0x44c07484f301c6) (w 0x37606e806f021e 0x9cc09580190301 0xfb41f984ed06e2 0x3f40f88043092a)) (q (w 0x13940d68267049e 0x1e406784cd01ba 0x2f4037810f0226 0xc4c18881a08033) (w 0xfcc1b882730012 0x2206ec3c907da 0xdc41fb830b05f2 0xf94225800881c7))) (q (q (w 0xfc416640e381c6 0x9cc0b2837100a6 0x38e06e80e304e2 0x7600e805302c9) (w 0x72072c27d0f5d 0x37444b80e3071a 0x172404b814903ee 0x33c00c826104ca)) (q (w 0x2ac0508079017a 0x1bc089810f0232 0x176c2668077068a 0x39a00cc0770006) (w 0x13da00ec3e5071a 0x642e5406f84ca 0x9c421c88a28033 0xe34006800f0012)))) (q (q (q (w 0x112c037888280ef 0x45c00c406f8792 0x10f400185568033 0xdc424c842e80f3) (w 0x200c3a240978992 0xc2c00682c08143 0x2f613886588157 0x342009c3e10025)) (q (w 0xe3445140dd87ce 0xe34009843904e2 0xf9444282d481c7 0x10e40718865001a) (w 0x1c02071c38d0026 0x39e15a838d006a 0x13c4074c48b0e7d 0xe341e4844b01d7))) (q (q (w 0x38c16f80e7056a 0x342071c00f0012 0x31c13840e7800a 0x94437440f1819e) (w 0x4dc3c4875a81eb 0x124424e837081f3 0x9cc13a83708203 0x41627f855e8207)) (q (w 0xb1a084c4ff0ab1 0x1ada08ec3050546 0x1c6c202411f8406 0x84c1a584830762) (w 0x2ec38f412b85b2 0xe1c1aa40bb8722 0x4ce1e38354825b 0x192209ac39f06a9)))))) (q (q (q (q (q (w 0xf84324413787ca 0x5fc041872a8273 0xd2209dc6e50e06 0x12a437286af0dc6) (w 0x2be15c80ae827b 0x157a012c0290049 0x5c2014c0c50196 0xdca062c8a7038a)) (q (w 0x1daa065c311062a 0x197a0a2c4c90572 0x14c429141538cce 0xf84421415590e2) (w 0x5be15988a282af 0x5de19e808d06ad 0x5e611f82010d71 0x220bdc44f0649))) (q (q (w 0x5c20bfc439055a 0x5fc1bb4181833a 0x62e194821e830f 0x602002c0050139) (w 0x82423b847502fa 0x1334066876082fb 0x6a42e481468303 0x2be26480ae828f)) (q (w 0x1f720c9c4cd0fc9 0x7bc1bd402f805e 0x220c0bf419b893a 0x68615e8810833b) (w 0x13340e380c703f5 0x1600580048353 0x1ce1aa8073075d 0xb04172831301d9)))) (q (q (q (w 0x3d40a881c5038e 0x3b63cf82510876 0x28e10481750145 0x17620bac8a90d51) (w 0xc345406d80da 0xa1c40d41ab8d02 0x1d622a8074838f 0x112429187df10e1)) (q (w 0xf61e2803c8393 0x4a20c0c3e70301 0x26c07c41298452 0x7361cc86ec81f3) (w 0x4e207ac0cd01e9 0xe6c0994139867e 0x5be1c6816e8267 0x3920f2c0190d85))) (q (q (w 0x122c06140e58952 0x28e051817c8187 0x4f20aac44902a9 0x12fc017413d84fa) (w 0x54e4548152805f 0x5f600181171151 0xc0be84fb0bcd 0x17a20bec003037a)) (q (w 0xc5a0dec5e709f6 0x6d400f41e78642 0xa041448076803f 0x194203bc16f015e) (w 0x7a632d864f02fa 0x7b622484130f05 0x7be251838509a5 0xb020f8c3e50ce1))))) (q (q (q (q (w 0xfdc41383710646 0x7ce24a848b05ba 0x7de16682fb0fa9 0x1a920fdc3c71015) (w 0x142a0ffc14f02fa 0x5d435242098472 0x10520bac117029e 0x6fe0df8091010e)) (q (w 0xd3419a83370091 0xbd413640498696 0x82e13e834b05b2 0x18aa027c1b3009d) (w 0x754040863300fe 0x51c0b687cc80ff 0x2242040c1b50456 0x88403f416d828e))) (q (q (w 0x28605082aa8367 0x176a0ddc3bf0375 0x1b3c0e741d5822e 0x73e04181b90432) (w 0x1fa015c1d50055 0x5d42f3420d8456 0x4e409b800c82eb 0x8462478514826f)) (q (w 0x1b120d0c0bf0341 0x1a0a10bc4dd09a2 0x63a10fc68d03fe 0x62422d8141030a) (w 0x8240624141848e 0x3f426681fd03ea 0x3f61598442818b 0x6f20bdc1b102f5)))) (q (q (q (w 0xb320c2c019022e 0x33c06380f104e6 0x3c613882cc819f 0x31c3b7815702fd) (w 0x312063c4cd071a 0x64089817b019e 0x3b2062c38d0656 0x540ea40cf819a)) (q (w 0x6e00d82e281db 0x220bdc0150d0d 0xae405241898526 0x6940af40a588be) (w 0xa9c444418f829a 0x156c35983d707b6 0x8040dc85d3024a 0xed413d889e824b))) (q (q (w 0xccc0bc81250a86 0x2e42214125894e 0x26c01288728173 0x3403340258f4a) (w 0x26e372804880cf 0x5340d28577031d 0x13143b6416b82d6 0x63e07d835482f3)) (q (w 0x69626283390039 0x1ca20d8c6dd00fd 0xc6c3f141f5864e 0x70c03f41fd87ea) (w 0x7660ec807e8387 0x1fa0eec1dd00fd 0x25403f41db83b6 0x77e0ef807e812b))))))) (q (q (q (q (q (q (w 0x1fa04ec1cb0139 0x23403f4087810e 0x246048807e811b 0x1fa097c12f00fd) (w 0x89403f41c18382 0x4c6098807e8413 0x1fa110c6c900fd 0x65c03f42258e82)) (q (w 0x89e216807e832f 0x1fa114c6e700fd 0x20c403f422b8c1e 0x8c60e58520845b) (w 0x15207fc0ff00fd 0x18fc03f40558396 0x8d62c8807e8467 0x1fa11cc41100fd))) (q (q (w 0x72c11b405f80be 0x4a6094807e846f 0x1fa019c1cb0065 0x3e403f405980b2) (w 0xc60e5803081f3 0x120bbc17700fd 0x6fc03f40058396 0x846108807e837f)) (q (w 0x1fa040c08100fd 0x72c0b54025804a 0xa0c39582c880ff 0x72e015868a82d7) (w 0x1f0a11fc1b91019 0xce40c74241871a 0x13ec32f418f870e 0x197414381350cb6)))) (q (q (q (w 0x312126c3390712 0x201433540c5800e 0x1ef40c287a10672 0x31a0c2c38d0672) (w 0x143a062c185018a 0xa1c12681350cce 0x31419c80c70712 0x9341c48664818f)) (q (w 0x3141268501018a 0xa1c12681350a1e 0x4d606283390712 0xf841fb832d0235) (w 0x6040fd80930012 0xce4266801d071a 0x1572062c135018a 0x19ac27d80bd817a))) (q (q (w 0x1ef4062855f0726 0x316063838d0672 0x3a063c3390399 0x2741bc837300e6) (w 0xe3424588050062 0x61a039c0c70672 0xe3409b80d102ae 0xde406f800c826b)) (q (w 0x1a4a06fc2b5071a 0x9c40abc0df06de 0xe3409a880506aa 0x61606380c50672) (w 0x3c1f080731085 0x2c0bb807106f2 0x1a4a005c0c7071a 0x2e005818507ce))))) (q (q (q (q (w 0xd5413880bf01bd 0xce41c680930112 0x31c0ab4073818e 0x157c0898108817f) (w 0x202c26280bf0cd6 0x1cc005808b071a 0x2fc0858134817f 0xce4039800b0116)) (q (w 0x157a005c0c7018a 0x2c1ab407389f6 0x1792005c339071a 0x6d43fe408b837a) (w 0x2dc0d2808a817f 0xf0c1de800f06f2 0x6a045c00b078a 0x6e1a982cf110a))) (q (q (w 0xde4045883301a1 0x74266838d055a 0x1afc171401d8672 0x6e15683390036) (w 0x2c1c6801d0de6 0x761f2832b0116 0xf9400e881d0035 0xcac045800b071a)) (q (w 0x2413980f08037 0x22c195801b001a 0xe3400583bd0786 0xefc1e4817e8017) (w 0xa3c41086588037 0x191200ec00b0ff6 0x1a0c303868d0302 0x17ec0c0805a8117)))) (q (q (q (w 0x17e202dc0190c9e 0x16e045805b00c2 0x5432281e50cb9 0xc0ff405b80b6) (w 0xdd41c680ce80c3 0x1e7c07a849d0336 0x189c1f380cd099a 0x87c32e86070c8a)) (q (w 0x64459408b868a 0x91c0e8805b0116 0x77202dc2430496 0x304108408b8202) (w 0x1b9406d40c58326 0x76a063c4ad0e06 0xcec03340cd8386 0x2340ee4067867a))) (q (q (w 0x33e0b08224811b 0x64a06dc0150d15 0x4e416040df8722 0x3c6262838f02f2) (w 0xdc41fb81f30155 0x13f403040ab892a 0x1d2c17280f081eb 0x216042816a81e3)) (q (w 0x632084c3c90e09 0x176a085c2ab08f2 0x67442841358e32 0x4c00580bf036a) (w 0x7f40b6832b071a 0x9943e340bf81da 0x4e60b7844b0ffa 0x38e1c6801301c5)))))) (q (q (q (q (q (w 0xdca003c00701cd 0xfdc1ab830b0062 0xa3c19c83870226 0x45c00a85db07ca) (w 0x7c403640e7878a 0x17720abc0e7022e 0xd2c109827d03da 0x150c09186e5018e)) (q (w 0x17a4124811f0a76 0x78405380070532 0xe1410184b505ba 0x47e2e385d70bb2) (w 0x16a404dc1430135 0x92421a81ef0142 0xdcc15c85e90bbe 0xe1408785c7023e))) (q (q (w 0x1b42ec83e500aa 0xc0c05f85d70bc2 0x80c25284b501ce 0x45c0ab83cb0762) (w 0x82c2208054823f 0x214072802f088a 0x145a017c1b907f6 0x402483b3076e)) (q (w 0x8740b4852d024e 0x15411f810b042a 0x178425285d30b8a 0x16a437285b10a32) (w 0x625a820303de 0x50401785dd03ae 0x178425283030372 0x1b942d885190a8e)))) (q (q (q (w 0x169c2c785a90d5e 0x7bc2f481fd0b5a 0x175c07385d90406 0xdf408b84b5017e) (w 0x16c000402f823e 0x119409f825b03c6 0x17741ff84250856 0x151c18181b909ce)) (q (w 0x12d410181ef0b62 0x154095823e8003 0x126089827d0b8a 0x177c26482b90002) (w 0x1b9435785e9005e 0x7bc2d885a90a32 0x175c10184a5096a 0x45c03685d9017e))) (q (q (w 0x6073811f06fa 0x10d42ee80af0bbd 0x175c0368001086e 0x607380bf022e) (w 0x1b4017c5250bc9 0x608b800101ce 0x220a02dc5250d29 0x45c2eb401f803e)) (q (w 0x1fc0214085817e 0x10dc29f83bf0087 0x2140fe81b51106 0x220c05f81550002) (w 0x161203fc1fd036a 0x220c03f80d30376 0x10d400080bf036a 0x5ea03fc08503fa))))) (q (q (q (q (w 0x7c3e040238046 0x19641c380130066 0x7f403f8023022e 0x21400080bf086e) (w 0x1a6406181fc803f 0x1f6403a843309e2 0x4c01985a30d2a 0x196414783870716)) (q (w 0x1612011c117078a 0x1a6203ac5a30e96 0x1d41df80f10086 0x4042801f0866) (w 0x7f40da8883017e 0xa62021c01f00b6 0x2cc27188830312 0x112422b84f1028e))) (q (q (w 0x7c01180430a4a 0x8e05f8001010a 0x10e3b2810700d9 0x7c01180db0046) (w 0x8e05a85da803f 0xf842d1405b802a 0x16c292823a80eb 0x1fe1c285d880b7)) (q (w 0x1fe03f80990ce5 0x84c11180550bb1 0xf24225822f09ee 0x1fc26985b10a32) (w 0x129425a8203017e 0x177202ac05b003e 0xefc27185ed0092 0x405f85d710c6)))) (q (q (q (w 0x1abc37285b10a32 0x12d410184d30b52 0x176402d801f094a 0x16c05f807f00aa) (w 0x1bc090401f822e 0xce41c380130066 0x7c00a811703aa 0x9c2000c001017e)) (q (w 0xe1c3e38177026e 0x12540768659051e 0x1341e282290916 0x2aa00fc001041a) (w 0x125424583e5028a 0x40c06e80e88067 0x4dc004800f04e6 0x122c24a80330896))) (q (q (w 0x2fc0f0822909ee 0x4c0008117041a 0x19fa024c3ed0067 0x34004800f01a2) (w 0x70c10681da809b 0x834058837480ab 0x16c0da847480b7 0xd0402a80710196)) (q (w 0x12402683210002 0x45c00980330792 0x76a02ac1e1017e 0x27c17182bb0202) (w 0xd14000820d00aa 0x12402683cb003e 0x45c00980330792 0x77a02ac1e1017e)))))))) (q (q (q (q (q (q (q (w 0x20423a405b825e 0xc8402a80070196 0x2fc0f08049009a 0xf240098001022e) (w 0x592003c10f0066 0x6b402f80530a16 0x125c27281290362 0xfcc11a82290f26)) (q (w 0xd1410681130232 0x2fc08b801f0002 0xd1403681fd000e 0x102000c117003e) (w 0xf1403184f50f8e 0x7e11981fc800f 0x392019c15103f9 0x134401140418866))) (q (q (w 0x59c0fe40498396 0x14e02d81fc809b 0x7f2022c04503f9 0x70c0ee40558262) (w 0x21c066405b810e 0x18e060819680bf 0x7f2036c14d03f9 0x1064240406f81fe)) (q (w 0x5742c985bd0836 0x1c62b885750b12 0x160203fc16303f9 0x1572040c0190002) (w 0x2f42b04085802a 0x4142ac4085810a 0x2062ae8081010f 0x1e404085250b45)))) (q (q (q (w 0xb7c2ae82e7010a 0x80413f407985c6 0x21608b80c48103 0x28204cc4ad0275) (w 0x8040e7409f896a 0x2ae27780ce8143 0x23a057c12500c1 0x129c219833306fe)) (q (w 0x7f2047c27d00c2 0x6d40fe40b1835e 0x2d60db81fc8167 0x7f205ec15b03f9) (w 0x1440fe40bf834e 0x12e02581fc80a3 0x7f2061c14903f9 0x5940fe40c582be))) (q (q (w 0x21e08b8086819b 0x19aa039c07300f1 0x1d9433540cf8a02 0x1cc3354087810e) (w 0x3463c7835880e7 0x44c04e807304e2 0x34433540d3810e 0x9c403c809d0a02)) (q (w 0x2760698559010e 0x9c404e878f0265 0x1e40698559019e 0x1e41cd807280f3) (w 0x46043801080e7 0x227203cc32b0481 0x2fc0b84087899a 0x14416a409d8162))))) (q (q (q (q (w 0x1d61f280748163 0x21a067c3390259 0x201401840d18066 0x3340e2809c8063) (w 0x24402940cd810e 0xd401c87f480a7 0x1340ac807e8073 0x34e09f80868123)) (q (w 0x10444c811d02e5 0x1b417740dd87f6 0x34007801080db 0xf241df80098012) (w 0x207c441860c801b 0x83c249809d081a 0x3e224847b0bda 0x724258807d03dd))) (q (q (w 0x81c00b80c70b52 0x2743e482090426 0xf2c006832108ee 0x19ec1c2800f0762) (w 0x5e22484ff0d0a 0x2e405880290235 0x119c398825b06f2 0x4c39180b5017e)) (q (w 0xe3419580771122 0x96400a802b002e 0xecc3df401789fe 0x1abc2c7855501ba) (w 0x16a42d385af0dca 0x191c03180588053 0xa40f78205040e 0x112c36081110bea)))) (q (q (q (w 0xe4400987a905d6 0x19bc00a802b09ce 0x13fc34d83850946 0x17a41c881f10962) (w 0x18e27f80150056 0xb1c03d829f0115 0x1554176834b0246 0xa4372813d0132)) (q (w 0x128c0f785a90b5e 0x6fc0424029870a 0x81c32384cd0042 0x139c1c88029040a) (w 0xec4258869b0cde 0xf9427f83cb0bea 0x17a400a802b001a 0x18e434b806309fe))) (q (q (w 0xa627f867b0cc6 0x152c12f80d10c95 0x8242fa82070132 0x68c04e81110c12) (w 0x220c109889707ce 0x1ea4084844b03ea 0x5401583910026 0x17a41c881f109fe)) (q (w 0x54015838509fe 0xaaa031c4ff0cf6 0x144c0ec86470b52 0x13bc24d8033017a) (w 0x109423a80a5088a 0xae41d884c908de 0x25c0cc806480ef 0xe4408a881d0176)))))) (q (q (q (q (q (w 0x1961f282b903ce 0x34016832100ed 0xa403183c9077e 0x19ec31c8663070a) (w 0x13fc34b80150056 0x11bc05f84668053 0x18e225802d864a 0x4c19583950f52)) (q (w 0xac3428029071a 0x1de27f8017002a 0x1dc1e4801b0fa9 0x5c014832b071a) (w 0x5401584ff0d0a 0xf9c06b80ac80ef 0x11bc0fa80eb08c2 0x1f540fb806909ee))) (q (q (w 0xacc03c885108ee 0xa41c6832b00ee 0x96427f8685002e 0x18f200bc0150056) (w 0xa632780010032 0x112c118846708dd 0x4443d38109064e 0xac08b83910026)) (q (w 0x220a034c017002a 0x1e9c0348059017e 0xe4408b801303e2 0x1a600b80150056) (w 0x174203bc09d08e5 0x173a03dc069002e 0x216000807d8032 0x27a034c06900f6)))) (q (q (q (w 0xaac12485a90136 0x10d41c284a30406 0x34190872280f7 0x194c06985ba8117) (w 0xd342b1808b0b1e 0x127419880cb053e 0x18dc06f80c10042 0xec4251808300f6)) (q (w 0x195c32f83e50606 0x17ec01483850df2 0xac0068391021a 0x156203dc017002a) (w 0x1ec055805300be 0xc841f28391103a 0x540158069001a 0x1a600b864d0caa))) (q (q (w 0x1540558183103d 0x5c03485d080f7 0x408b807c80d3 0xaaa034c06900fb) (w 0x215a045c203079e 0x22c31b80a30a0a 0x3c329874d086e 0x19341c280690106)) (q (w 0x84c19387630052 0x1e9c22588970212 0xe44009801703e2 0x1b2007c0150056) (w 0x3c02c84f10926 0x4c0f887a70896 0xac03484c90722 0x5c2e88017002a))))) (q (q (q (q (w 0x2142e8400f80fa 0x3422f8065002e 0x540158069001e 0x156405b85d0801f) (w 0x1e407e80eb006a 0x1e9c225832b0566 0xb41c68013072a 0x4c00b87a70896)) (q (w 0x54015838d072a 0x18a014c00f0656 0xe5401480e30272 0x3c19580150056) (w 0xcac1c680b08053 0xac007801b0ba2 0x1f40148017002a 0x4401c806a801f))) (q (q (w 0x65411582270236 0x1dc233819f0462 0x13c41f380f709ca 0x3bc0fa82ff0d82) (w 0x7c407d81210fb2 0xf143058339003a 0x4c32c828f0016 0x54015800f070e)) (q (w 0x6840448104802f 0x62a00dc3870672 0x48400d811b009e 0x3dc3ec84f109ca) (w 0xfdc1f3860b000e 0x5c0a280fb01de 0xa3c00580130672 0x3c1e283870cb2)))) (q (q (q (w 0x1ca003c0150056 0x174411681a10112 0x182c19c8017000e 0x3c1478387078a) (w 0x1e03e80150056 0x6f2007c11702a6 0x42003c00f000e 0x242007c0450096)) (q (w 0xb4200ac07f007e 0x71a00bc3910182 0x6a4007401b80a2 0x42007c033019a) (w 0x7619c80890342 0x8da014c111005d 0x7c4004402b81c2 0xd5a016c1f50026))) (q (q (w 0x119c03b40318062 0xa3c278801d09ca 0xfc41f286810c16 0xe4401680750896) (w 0x11cc0d180a0803b 0x12b437484670c86 0x28404386428067 0x11dc23781a30846)) (q (w 0x112c44b80eb0066 0x30406a4033895a 0x740198035814e 0x42412282310056) (w 0xf9c03a83f10c0a 0x17cc12c802d07ca 0xa41d8801d8722 0x14940c88525005e))))))) (q (q (q (q (q (q (w 0x190a014c5250d4e 0x63a000c0010032 0x19fa00cc3e107ca 0x20141ab8031000a) (w 0x1a041c381f10672 0x1a941d885f30772 0x44c014865b0002 0x1616280290cb6)) (q (w 0x1a0423b82fd019d 0x1a941d885f30772 0xa432d80b30002 0x44c0028075064e) (w 0x1a02002c0290cb6 0x4352800b0a12 0x400286788003 0x629280290cb6))) (q (q (w 0xe5c014865b022e 0x6401640018002 0x1a9a002c387078a 0x662f283c5003a) (w 0x15c30240298a1e 0xc0c08a810d0b82 0x4353801d08ae 0x17cc10c86690d3a)) (q (w 0x136c11e850f0bca 0x20429c853d08fa 0x17cc01486810106 0x1a6418c82010372) (w 0x10cc39080408003 0x13cc34a844507f6 0x4fc0fc802b0f06 0x43424a849d053e)))) (q (q (q (w 0xf9440a8021002e 0x1a0425b801d08ae 0x96433c80190d4e 0x30426686990632) (w 0x179400086430722 0x642000c3190a1e 0x5e35383190032 0x29400cc4570039)) (q (w 0x1bdc27e813f0d4a 0x1a04040853908fa 0x1a9c0dc8201002e 0x1794000800f0c86) (w 0x62000c5f30632 0x17cc2f2803506f2 0x644000800b0d02 0x6353823b0cb6))) (q (q (w 0x1792005c3911069 0x629280010222 0x8ec06c400f81b6 0x6aa007c00f0d4a) (w 0x41c0074017878a 0x7aa00cc00f00ba 0xf7412480f300e2 0x137c2e3814b0372)) (q (w 0x1e840e9810f0b9e 0x12f400c833300c2 0x8c3a585df054a 0x3c00087650ba2) (w 0x12bc0578526803b 0x3c3b285e10666 0x64030801d0436 0x1d9443080010046))))) (q (q (q (q (w 0x1d9400780c9001e 0x1c007873d001e 0x1c1c586a48003 0x1542a94005800a) (w 0x1406d400f8002 0x53c00cc0070d4a 0x640028042803b 0x1c2f24005803a)) (q (w 0x40e1808c8033 0x13401b80c4803b 0x15400e80b301f2 0x1200ec65b0002) (w 0x1c00e80070152 0x141cd84dd000b 0x440258090800b 0x86002805c803b))) (q (q (w 0x1401080070d01 0x34190807a8043 0x772014c001001e 0x40e0402b8002) (w 0xce00082208063 0x89201ac0010365 0x411c40378002 0xfe00081768073)) (q (w 0x92020c0010129 0x402a40258002 0x12e000805e8087 0x7a027c00100b5) (w 0x4029401f8002 0x14e000807a80a3 0x72000c00100dd 0x11e021804f008e)))) (q (q (q (w 0xfba02ac02902e9 0x11c01c80270932 0x1fc01d8015000a 0x10c027801d008a) (w 0x7a40be80a8802b 0xac3b280150092 0x114026809d0062 0x1408b804f003a)) (q (w 0x6200ac043082e 0x8402a80150a4a 0x135c1d18038803b 0x742ed817d0bca) (w 0x840028043002a 0x1d94054401580aa 0x1d9432d800700aa 0x6200ec117000e))) (q (q (w 0x5400e85df0e96 0xf41908052802b 0x3e0028683001e 0x149401480070d49) (w 0x1c353401989fa 0x662928019003b 0x87c0248003001d 0x135a001c4fd000a)) (q (w 0x3e02180050072 0x1a9a001c0190005 0x3c35340198746 0xe00380030032) (w 0x19e2007c3a3001d 0x196a00cc5d7042e 0x30c0624021800e 0x82013c0b3006a)))))) (q (q (q (w 0x7c26680010a4a 0x7a2000c003002a 0x10c002800f004e 0x40018015003e) (w 0xe27e81748003 0xfc03382b10021 0x6c04980b10066 0x42bf40058742)) (q (w 0x3e00080070d2a 0x12c004800b0021 0xe44009810900a2 0x3427788408013) (w 0x220c03a400b806e 0xdc05f800b005a 0x5d41c885250012 0x1c011802f09fa))) (q (q (w 0x45c1cb865a8013 0x2409a8007005e 0x1f6419580048013 0x5c12b86b5004a) (w 0xc0008041073a 0x179408b865b06be 0x407a86808003 0x1c2f281170cb6)) (q (w 0x43c29940018012 0x173c04780610296 0x3c2ef85d90032 0x1d94268874b0012) (w 0x1e8426e839b0746 0x1d9400e80018002 0x10bd2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2710841 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1395,(R Z2537 u81 81),Z3973⟩,⟨Z477,Z1729,(R u57 Z2923 57),Z4121⟩,⟨(R u80 Z751 80),(R u101 Z1941 101),(R u64 Z3277 64),(R u80 Z751 80)⟩,⟨Z1128,Z2226,Z3756,Z1128⟩⟩,⟨⟨(R u65 Z67 65),Z1527,Z2618,(R Z4027 u20 20)⟩,⟨Z508,Z1770,(R u57 Z2948 57),(R Z4160 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 (R u112 Z2045 112) 120),Z3424,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1180,Z2264,Z3833,Z1180⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1560,(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨Z548,Z1814,(R u57 Z3015 57),Z548⟩,⟨Z954,(R u121 Z2106 121),Z3572,Z954⟩,⟨(R u121 Z1268 121),Z2361,Z3915,(R u121 Z1268 121)⟩⟩,⟨⟨Z309,(R u80 Z1635 80),(R u120 Z2839 120),Z4082⟩,⟨Z622,(R u101 Z1891 101),(R u57 Z3117 57),Z622⟩,⟨(R Z1038 u116 116),Z2188,Z3670,(R Z1038 u116 116)⟩,⟨Z1341,(R u112 Z2409 112),(R Z3934 u12 12),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2565,(R Z3980 u127 127)⟩,⟨Z489,Z1750,(R u57 Z2929 57),Z4128⟩,⟨(R u80 Z806 80),(R u37 Z1969 37),Z3321,(R u80 Z806 80)⟩,⟨(R u21 Z1141 21),Z2251,Z3776,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1537,(R Z2643 u116 116),(R (R Z4033 u20 20) u127 127)⟩,⟨Z525,Z1782,(R u57 Z2954 57),(R Z4167 u127 127)⟩,⟨Z920,(R u120 Z2053 120),Z3463,Z920⟩,⟨(R u120 Z1217 120),Z2269,Z3859,(R u120 Z1217 120)⟩⟩,⟨⟨Z177,Z1572,(R u120 Z2790 120),Z4065⟩,⟨Z555,Z1842,(R u121 Z3039 121),Z555⟩,⟨Z967,Z2138,Z3614,Z967⟩,⟨(R Z1282 u81 81),(R u112 Z2369 112),(R Z3920 u12 12),(R Z1282 u81 81)⟩⟩,⟨⟨(R u80 Z396 80),(R u37 (R u1 Z1666 1) 37),(R u120 Z2888 120),Z4097⟩,⟨(R Z666 u69 69),(R u101 (R Z1904 u69 69) 101),(R u64 Z3172 64),(R Z666 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2194,Z3712,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1366,(R u112 Z2417 112),(R (R Z3939 u12 12) u127 127),Z1366⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1496,(R (R Z2591 u116 116) u122 122),(R Z4017 u20 20)⟩,⟨Z499,Z1755,(R u121 Z2938 121),Z4141⟩,⟨(R u112 (R u80 Z816 80) 112),(R u101 Z1996 101),Z3327,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u85 Z1156 85),(R u112 Z2256 112),Z3786,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,Z2649,Z4043⟩,⟨Z532,Z1798,(R u57 Z3001 57),Z532⟩,⟨Z924,Z2064,Z3505,Z924⟩,⟨(R u120 Z1223 120),Z2329,Z3864,(R u120 Z1223 120)⟩⟩,⟨⟨Z187,Z1585,Z2796,Z4069⟩,⟨Z559,(R Z1867 u116 116),Z3052,Z559⟩,⟨Z971,Z2143,Z3653,Z971⟩,⟨Z1312,Z2375,(R Z3925 u12 12),Z1312⟩⟩,⟨⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4102 u127 127)⟩,⟨(R Z694 u16 16),(R u37 Z1908 37),(R (R Z3205 u122 122) u128 128),(R Z694 u16 16)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2217,Z3718,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1384,(R u112 (R u80 Z2470 80) 112),Z3949,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1512,Z2598,(R Z4022 u20 20)⟩,⟨Z504,Z1760,(R u121 Z2942 121),Z4151⟩,⟨(R u112 (R u80 Z823 80) 112),Z2011,Z3339,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u85 Z1167 85),(R u112 Z2260 112),Z3821,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1551,(R u37 (R u21 Z2710 21) 37),Z4052⟩,⟨Z544,Z1808,(R u57 Z3011 57),Z544⟩,⟨(R Z930 u81 81),(R u121 Z2093 121),Z3563,(R Z930 u81 81)⟩,⟨(R u57 Z1239 57),Z2348,Z3876,(R u57 Z1239 57)⟩⟩,⟨⟨Z262,Z1606,Z2823,Z4074⟩,⟨(R u80 Z602 80),(R u37 Z1873 37),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u80 Z602 80)⟩,⟨(R Z988 u81 81),(R Z2167 u122 122),Z3663,(R Z988 u81 81)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2399,(R Z3929 u12 12),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z455,Z1712,(R u57 Z2917 57),Z4111⟩,⟨Z724,(R u101 Z1934 101),Z3237,Z724⟩,⟨(R u85 Z1107 85),Z2221,Z3724,(R u85 Z1107 85)⟩,⟨(R Z1390 u92 92),Z2488,Z3965,(R Z1390 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1398,Z2541,Z3974⟩,⟨Z478,Z1732,(R u57 Z2926 57),Z4122⟩,⟨(R u80 Z752 80),Z1958,Z3317,(R u80 Z752 80)⟩,⟨Z1129,Z2231,Z3763,Z1129⟩⟩,⟨⟨(R u65 Z68 65),Z1530,Z2639,(R Z4029 u20 20)⟩,⟨Z510,Z1771,(R u57 Z2949 57),(R Z4161 u127 127)⟩,⟨Z883,(R u112 Z2048 112),Z3427,Z883⟩,⟨Z1182,(R u112 Z2266 112),Z3835,Z1182⟩⟩,⟨⟨Z174,Z1562,(R u101 (R u85 Z2745 85) 101),Z4062⟩,⟨Z550,Z1817,(R u121 Z3027 121),Z550⟩,⟨Z956,Z2112,Z3574,Z956⟩,⟨(R u121 Z1271 121),(R u112 Z2366 112),(R Z3917 u127 127),(R u121 Z1271 121)⟩⟩,⟨⟨Z332,(R u80 Z1640 80),(R u120 Z2842 120),Z4084⟩,⟨Z660,(R u101 Z1894 101),(R u121 Z3137 121),Z660⟩,⟨(R (R Z1039 u92 92) u116 116),Z2191,Z3707,(R (R Z1039 u92 92) u116 116)⟩,⟨Z1363,(R u112 Z2412 112),(R Z3935 u12 12),Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1478 85),Z2567,Z3987⟩,⟨Z492,Z1751,(R u121 Z2935 121),Z4130⟩,⟨(R u112 (R u80 Z807 80) 112),(R u101 Z1985 101),Z3322,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u21 Z1142 21),Z2252,Z3780,(R u21 Z1142 21)⟩⟩,⟨⟨Z87,Z1539,(R Z2644 u116 116),Z4035⟩,⟨Z528,Z1785,(R u57 Z2955 57),Z528⟩,⟨Z921,(R u120 (R u112 Z2054 112) 120),Z3467,Z921⟩,⟨(R u120 Z1218 120),(R u37 Z2278 37),Z3861,(R u120 Z1218 120)⟩⟩,⟨⟨Z181,Z1573,(R u120 Z2793 120),Z4066⟩,⟨Z556,Z1857,(R u121 Z3040 121),Z556⟩,⟨Z968,Z2139,Z3615,Z968⟩,⟨Z1288,(R u112 Z2371 112),(R (R Z3922 u12 12) u20 20),Z1288⟩⟩,⟨⟨Z402,(R u37 (R u1 Z1672 1) 37),(R u120 Z2895 120),Z4098⟩,⟨(R Z668 u69 69),Z1905,Z3183,(R Z668 u69 69)⟩,⟨(R u85 Z1060 85),Z2195,Z3713,(R u85 Z1060 85)⟩,⟨Z1367,(R Z2434 u127 127),Z3940,Z1367⟩⟩⟩,⟨⟨⟨Z35,Z1500,(R Z2592 u122 122),(R Z4018 u20 20)⟩,⟨Z500,Z1757,(R u121 Z2939 121),Z4143⟩,⟨(R u112 (R u80 Z819 80) 112),(R u101 Z1997 101),Z3328,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u85 Z1157 85),Z2257,Z3789,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1545,Z2650,Z4047⟩,⟨(R Z533 u12 12),Z1799,(R u57 Z3002 57),(R Z533 u12 12)⟩,⟨Z925,(R u57 Z2067 57),Z3517,Z925⟩,⟨(R u120 Z1224 120),Z2336,Z3866,(R u120 Z1224 120)⟩⟩,⟨⟨Z189,Z1591,Z2797,Z4071⟩,⟨Z564,(R Z1868 u116 116),Z3076,Z564⟩,⟨Z972,Z2161,Z3656,Z972⟩,⟨Z1313,Z2382,(R Z3926 u12 12),Z1313⟩⟩,⟨⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2909 120) u128 128),Z4103⟩,⟨(R Z697 u16 16),(R u37 Z1910 37),(R (R Z3206 u122 122) u128 128),(R Z697 u16 16)⟩,⟨(R u21 Z1083 21),Z2218,Z3719,(R u21 Z1083 21)⟩,⟨Z1387,(R u112 (R u80 Z2474 80) 112),Z3958,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1513,Z2607,(R Z4023 u20 20)⟩,⟨Z505,Z1761,(R u121 Z2943 121),(R Z4153 u127 127)⟩,⟨(R u80 Z824 80),Z2024,Z3341,(R u80 Z824 80)⟩,⟨(R u85 Z1168 85),(R u112 Z2261 112),Z3823,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R u37 (R u21 Z2716 21) 37),Z4053⟩,⟨Z545,Z1809,(R u57 Z3012 57),Z545⟩,⟨(R Z932 u81 81),(R u121 Z2096 121),Z3564,(R Z932 u81 81)⟩,⟨(R u57 Z1245 57),(R Z2353 u48 48),Z3881,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z297 u69 69),(R u64 Z1613 64),Z2824,Z4076⟩,⟨(R Z615 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3102 u92 92) u116 116) u122 122),(R Z615 u92 92)⟩,⟨Z1016,(R Z2168 u122 122),Z3665,Z1016⟩,⟨(R (R Z1337 u92 92) u122 122),Z2400,(R Z3930 u12 12),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z459,Z1723,(R u57 Z2918 57),(R Z4113 u127 127)⟩,⟨(R Z745 u16 16),(R u101 Z1936 101),(R u64 Z3265 64),(R Z745 u16 16)⟩,⟨(R u85 Z1109 85),Z2222,Z3742,(R u85 Z1109 85)⟩,⟨(R Z1391 u92 92),(R u57 Z2490 57),Z3966,(R Z1391 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1401,Z2562,Z3978⟩,⟨Z479,Z1735,(R u57 Z2927 57),(R Z4123 u127 127)⟩,⟨(R u80 Z753 80),(R u37 Z1959 37),Z3318,(R u80 Z753 80)⟩,⟨(R u21 Z1131 21),Z2237,Z3774,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1533,(R Z2641 u116 116),(R Z4031 u20 20)⟩,⟨Z511,Z1773,(R u57 Z2950 57),Z4165⟩,⟨Z903,(R u120 Z2049 120),Z3456,Z903⟩,⟨Z1213,(R u112 Z2267 112),Z3854,Z1213⟩⟩,⟨⟨Z175,Z1563,Z2753,Z4063⟩,⟨Z551,Z1818,(R u121 Z3028 121),Z551⟩,⟨(R Z957 u20 20),Z2117,Z3578,(R Z957 u20 20)⟩,⟨(R u121 Z1274 121),(R u112 Z2367 112),(R Z3918 u12 12),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z347 u69 69),(R u80 Z1646 80),Z2851,Z4088⟩,⟨Z663,(R u101 Z1895 101),(R u121 Z3138 121),Z663⟩,⟨(R (R Z1040 u92 92) u116 116),Z2192,Z3708,(R (R Z1040 u92 92) u116 116)⟩,⟨Z1364,(R u112 Z2413 112),(R Z3937 u12 12),Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1481 85),(R (R Z2588 u116 116) u122 122),Z4011⟩,⟨Z495,Z1753,(R u121 Z2936 121),Z4131⟩,⟨(R u112 (R u80 Z810 80) 112),(R u101 Z1987 101),Z3323,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u21 Z1143 21),(R u112 Z2254 112),Z3782,(R u21 Z1143 21)⟩⟩,⟨⟨Z88,Z1541,(R Z2645 u116 116),Z4038⟩,⟨Z530,Z1796,(R u57 Z2956 57),Z530⟩,⟨Z922,(R u112 Z2055 112),Z3488,Z922⟩,⟨Z1219,(R u37 Z2291 37),Z3862,Z1219⟩⟩,⟨⟨Z183,Z1580,(R u120 Z2794 120),Z4067⟩,⟨Z557,(R Z1865 u116 116),(R u121 Z3041 121),Z557⟩,⟨Z969,Z2140,Z3620,Z969⟩,⟨Z1309,Z2372,(R Z3923 u12 12),Z1309⟩⟩,⟨⟨(R u1 Z417 1),(R u37 (R u1 Z1677 1) 37),(R u120 Z2901 120),Z4100⟩,⟨(R Z669 u69 69),(R u37 Z1906 37),Z3192,(R Z669 u69 69)⟩,⟨(R u85 Z1062 85),Z2196,Z3715,(R u85 Z1062 85)⟩,⟨Z1379,(R u112 (R u80 Z2465 80) 112),(R Z3943 u20 20),Z1379⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1506,(R (R Z2593 u116 116) u122 122),(R Z4019 u20 20)⟩,⟨Z501,Z1758,(R u121 Z2940 121),Z4145⟩,⟨(R u112 (R u80 Z821 80) 112),(R u101 Z1998 101),Z3331,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u85 Z1159 85),Z2258,Z3791,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1546,Z2655,(R Z4049 u127 127)⟩,⟨Z541,Z1800,(R u57 Z3003 57),Z541⟩,⟨Z927,(R u57 Z2070 57),Z3524,Z927⟩,⟨(R u120 Z1226 120),Z2346,Z3868,(R u120 Z1226 120)⟩⟩,⟨⟨Z258,Z1596,Z2799,Z4072⟩,⟨(R u80 Z592 80),(R Z1869 u116 116),(R (R (R Z3099 u116 116) u122 122) u128 128),(R u80 Z592 80)⟩,⟨Z980,(R Z2164 u122 122),Z3658,Z980⟩,⟨Z1314,Z2394,(R Z3927 u12 12),Z1314⟩⟩,⟨⟨(R u65 Z443 65),(R u101 (R u65 Z1703 65) 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4106⟩,⟨(R u80 Z700 80),(R u37 Z1913 37),(R (R Z3207 u122 122) u128 128),(R u80 Z700 80)⟩,⟨(R u85 Z1104 85),Z2219,Z3721,(R u85 Z1104 85)⟩,⟨(R Z1388 u92 92),(R u112 (R u80 Z2476 80) 112),(R Z3960 u127 127),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1517,Z2615,(R Z4024 u20 20)⟩,⟨Z506,Z1763,(R u121 Z2944 121),Z4156⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2042 112),Z3351,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1170 85),(R u112 Z2262 112),Z3824,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1558,(R u37 (R u21 Z2719 21) 37),Z4054⟩,⟨Z546,Z1811,(R u57 Z3013 57),Z546⟩,⟨(R Z934 u81 81),(R u121 Z2100 121),Z3569,(R Z934 u81 81)⟩,⟨(R u57 Z1251 57),(R u112 Z2356 112),Z3885,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z298 u69 69),(R u64 Z1619 64),(R Z2830 u56 56),Z4077⟩,⟨Z619,(R u101 Z1889 101),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z619⟩,⟨(R Z1036 u92 92),(R Z2169 u122 122),Z3666,(R Z1036 u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2401,(R Z3932 u12 12),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z466,Z1726,(R u57 Z2921 57),Z4114⟩,⟨(R Z747 u16 16),(R u101 Z1937 101),(R u64 Z3268 64),(R Z747 u16 16)⟩,⟨(R u85 Z1111 85),Z2223,Z3746,(R u85 Z1111 85)⟩,⟨(R Z1392 u92 92),Z2511,Z3968,(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1407,Z2563,Z3979⟩,⟨Z488,Z1749,(R u57 Z2928 57),Z4125⟩,⟨Z776,(R u37 Z1961 37),Z3319,Z776⟩,⟨(R u21 Z1133 21),(R u112 Z2250 112),Z3775,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1536,(R Z2642 u116 116),(R Z4032 u20 20)⟩,⟨Z512,Z1774,(R u57 Z2952 57),(R Z4166 u127 127)⟩,⟨(R Z906 u20 20),(R u120 (R u112 Z2051 112) 120),Z3458,(R Z906 u20 20)⟩,⟨(R u120 Z1215 120),(R u112 Z2268 112),Z3858,(R u120 Z1215 120)⟩⟩,⟨⟨Z176,Z1571,(R Z2777 u56 56),(R Z4064 u127 127)⟩,⟨Z554,Z1839,(R u121 Z3029 121),Z554⟩,⟨(R Z959 u20 20),Z2135,Z3579,(R Z959 u20 20)⟩,⟨(R u121 Z1277 121),(R u112 Z2368 112),(R Z3919 u12 12),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z1654 u92 92) u128 128),(R Z2858 u127 127),Z4090⟩,⟨(R Z665 u69 69),(R u101 Z1898 101),Z3158,(R Z665 u69 69)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2193,Z3710,(R (R Z1041 u92 92) u116 116)⟩,⟨Z1365,(R u112 Z2415 112),(R Z3938 u12 12),Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1482 85),(R (R Z2589 u116 116) u122 122),(R Z4015 u127 127)⟩,⟨Z497,Z1754,(R u121 Z2937 121),(R Z4132 u127 127)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u101 Z1995 101),Z3325,(R u112 (R u80 Z813 80) 112)⟩,⟨Z1154,(R u112 Z2255 112),Z3784,Z1154⟩⟩,⟨⟨(R u1 Z102 1),Z1542,Z2646,Z4042⟩,⟨Z531,Z1797,(R u57 Z3000 57),Z531⟩,⟨Z923,(R u120 (R u112 Z2057 112) 120),Z3501,Z923⟩,⟨(R u120 Z1221 120),Z2325,Z3863,(R u120 Z1221 120)⟩⟩,⟨⟨Z186,Z1584,(R u120 Z2795 120),Z4068⟩,⟨Z558,Z1866,(R Z3050 u127 127),Z558⟩,⟨Z970,Z2141,Z3637,Z970⟩,⟨Z1311,Z2374,(R Z3924 u12 12),Z1311⟩⟩,⟨⟨Z429,(R u37 (R u1 Z1678 1) 37),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4101 u127 127)⟩,⟨Z678,(R u37 Z1907 37),Z3204,Z678⟩,⟨(R u85 Z1066 85),Z2215,Z3716,(R u85 Z1066 85)⟩,⟨Z1381,(R u112 (R u80 Z2468 80) 112),Z3946,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,Z2594,(R Z4021 u20 20)⟩,⟨Z503,Z1759,(R u121 Z2941 121),(R Z4147 u127 127)⟩,⟨(R u112 (R u80 Z822 80) 112),Z2009,Z3337,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u85 Z1166 85),Z2259,Z3810,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1547,Z2661,Z4050⟩,⟨Z542,Z1801,(R u57 Z3010 57),Z542⟩,⟨Z929,(R u57 Z2074 57),Z3540,Z929⟩,⟨(R u120 Z1227 120),Z2347,Z3875,(R u120 Z1227 120)⟩⟩,⟨⟨Z261,(R Z1603 u127 127),Z2806,Z4073⟩,⟨(R u80 Z596 80),(R Z1870 u116 116),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),(R u80 Z596 80)⟩,⟨(R Z985 u81 81),(R Z2166 u122 122),Z3661,(R Z985 u81 81)⟩,⟨Z1331,Z2395,(R Z3928 u12 12),Z1331⟩⟩,⟨⟨(R u65 Z449 65),(R u101 (R u65 Z1704 65) 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4107⟩,⟨(R u80 Z709 80),(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128),(R u80 Z709 80)⟩,⟨(R u85 Z1106 85),Z2220,Z3722,(R u85 Z1106 85)⟩,⟨(R Z1389 u92 92),(R (R u112 Z2482 112) u128 128),(R Z3963 u20 20),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,Z2616,(R Z4026 u20 20)⟩,⟨Z507,Z1765,(R (R u121 Z2945 121) u122 122),Z4157⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2043 120),Z3410,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),Z2263,Z3830,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1559,(R u101 (R u85 Z2736 85) 101),Z4057⟩,⟨Z547,Z1813,(R u57 Z3014 57),Z547⟩,⟨Z936,(R u121 Z2102 121),Z3570,Z936⟩,⟨(R u121 Z1265 121),(R u112 Z2358 112),(R Z3895 u12 12),(R u121 Z1265 121)⟩⟩,⟨⟨Z305,(R Z1627 u16 16),(R u120 Z2838 120),(R Z4078 u127 127)⟩,⟨Z621,(R u101 Z1890 101),(R u57 Z3106 57),Z621⟩,⟨(R (R Z1037 u92 92) u116 116),Z2170,Z3668,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2406 u48 48),(R Z3933 u12 12),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z469,Z1727,(R u57 Z2922 57),Z4119⟩,⟨(R Z749 u16 16),(R u101 Z1938 101),(R u64 Z3271 64),(R Z749 u16 16)⟩,⟨(R u85 Z1112 85),Z2225,Z3752,(R u85 Z1112 85)⟩,⟨Z1393,(R u121 Z2516 121),Z3969,Z1393⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
