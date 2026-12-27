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
private def s2722820 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98966650126366) (lf 548869) (lf 548869)) (lf 7315365933) (lf 15906513101) (lf 811059)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 1499191) (lf 990910679573217476) (lf 139105067180253)) (node (node (lf 118208171532423) (lf 138553766936676) (lf 118208171532423) (lf 118208171532423)) (lf 1564735) (lf 139103053766813) (lf 3473717)) (node (lf 12953297041) (lf 56630687899719) (lf 131407143526599) (lf 3539303))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 14027448463) (lf 8121131093)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 1107989974220161174) (lf 9076798002144061571270) (lf 8523849793)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 69825364353055) (lf 3260741)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 1007723) (lf 3506553))) (node (node (node (lf 4764803079) (lf 1597608) (lf 4764803079) (lf 4764803079)) (lf 106114751766697) (lf 14027432137) (lf 7986798679)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 12685107379) (lf 8120901705) (lf 3547567)) (node (lf 51129237069845) (lf 1614019) (lf 1859683) (lf 3539279)) (node (lf 96218610196615) (lf 114912455614661) (lf 139104127393965) (lf 3309953))) (node (node (node (lf 4899020805) (lf 116560312827956) (lf 4899020805) (lf 4899020805)) (lf 12282388627) (lf 14698586323) (lf 16712122584)) (node (node (lf 3691175955) (lf 14227955796) (lf 3691175955) (lf 3691175955)) (lf 106115557187765) (lf 14832853147) (lf 3408159)) (node (lf 10551960965571011592206) (lf 112713432342661) (lf 107598678058756990325784612) (lf 3277149)) (node (lf 92919873962120) (lf 1679555) (lf 15973843120) (lf 11275567132)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 15906611405) (lf 2023651)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 93694038668630720082395158) (lf 990910679573102740) (lf 139105000063164)) (node (node (lf 963857191810515078) (lf 136354877866086) (lf 963857191810515078) (lf 963857191810515078)) (lf 69823350956079) (lf 16980353229) (lf 3408183)) (node (lf 105563720745104) (lf 56630687883271) (lf 1108016365720846502) (lf 3244399))) (node (node (node (lf 11074084997) (lf 14227767331) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 16040845519) (lf 8389566517)) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (lf 35737953558581) (lf 9076798002144061472918) (lf 211114689265728)) (node (lf 102814874558611) (lf 1581121) (lf 14967038159) (lf 3375433)) (node (lf 99517413499013) (lf 48933166964805) (lf 2056427) (lf 3375485))) (node (node (node (lf 10134560903) (lf 15302197348) (lf 10134560903) (lf 10134560903)) (lf 106114751733905) (lf 14027432081) (lf 16712130775)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 16845889723) (lf 14564384969) (lf 3522835)) (node (lf 10478164998020038557708) (lf 1613893) (lf 1053968771944571074) (lf 3424597)) (node (lf 127004935774343) (lf 119311039013061) (lf 69826438094895) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 12080472116) (lf 110510650499205) (lf 110510650499205)) (lf 29140480991253) (lf 1744981) (lf 8523849851)) (node (node (lf 5838725143) (lf 14228111444) (lf 5838725143) (lf 5838725143)) (lf 139100906021021) (lf 16846119067) (lf 3178789)) (node (lf 86441664369572064459407374) (lf 125908377247941) (lf 125909316706469) (lf 3514795)) (node (lf 10994736881380318609442) (lf 1794243) (lf 15839396016) (lf 10469531676)))) (node (node (node (node (lf 106662426886276) (lf 125354929586206) (lf 106662426886276) (lf 106662426886276)) (lf 15906349229) (lf 5436465223) (lf 2056403)) (node (node (lf 11879456905) (lf 109964048269376) (lf 11879456905) (lf 11879456905)) (lf 93696104730989123407757334) (lf 103366625961301253300994070) (lf 8523833439)) (node (node (lf 1261056277933637652) (lf 16644923512) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 34638307647519) (lf 139103053652125) (lf 3211577)) (node (lf 811043) (lf 113812943986823) (lf 9076870067985174806694) (lf 3391859))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 1712209) (lf 2023543)) (node (node (lf 1946329107) (lf 15301640259) (lf 1946329107) (lf 1946329107)) (lf 8120639543) (lf 66526426882133) (lf 3227907)) (node (lf 120409073901723) (lf 12953575601) (lf 1827037) (lf 3162443)) (node (lf 1026915284316102788) (lf 57729259986953) (lf 16980484325) (lf 3506557))) (node (node (node (lf 11208417415) (lf 16644374648) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 1712273) (lf 16577650871)) (node (node (lf 117110136348821) (lf 13422649416) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 16711885013) (lf 3473689)) (node (lf 121506572230805) (lf 46734143692805) (lf 59930162520101) (lf 3359063)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 16040911023) (lf 116557896908816))) (node (node (node (lf 900799099506311300) (lf 12080627764) (lf 900799099506311300) (lf 900799099506311300)) (lf 93091568025196665124454420) (lf 102762974726248130400632852) (lf 16846119099)) (node (node (lf 47830836371475) (lf 15772336214) (lf 47830836371475) (lf 47830836371475)) (lf 139101174472877) (lf 68725718605853) (lf 3309863)) (node (lf 122606218076311) (lf 8412670172896167502018) (lf 1062975421309026468) (lf 3424613)) (node (lf 1925295) (lf 7315529805) (lf 958515) (lf 125354795368476)))) (node (node (node (node (lf 2483101701) (lf 138549069316126) (lf 2483101701) (lf 2483101701)) (lf 3288719375) (lf 7449862223) (lf 1728691)) (node (node (lf 82814444134824463330082835) (lf 126456722931776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 135802505322663) (lf 103367511432038389123694614) (lf 69827243532351)) (node (node (lf 1269787) (lf 1925246) (lf 1269787) (lf 1269787)) (lf 106115691405471) (lf 69825364451359) (lf 3522881)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 66527500738633) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 12080971828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106114751783081) (lf 14027448521) (lf 8121147447)) (node (node (lf 5704491029) (lf 1925187) (lf 5704491029) (lf 5704491029)) (lf 8120705081) (lf 8120901719) (lf 3350935)) (node (lf 981886983952629915) (lf 565315) (lf 1810649) (lf 3293515)) (node (lf 56628540137479) (lf 99135754491495030974873608) (lf 16980484269) (lf 3408255))) (node (node (node (lf 1140924423) (lf 105565196386356) (lf 1140924423) (lf 1140924423)) (lf 12282405043) (lf 5704933395) (lf 8121032761)) (node (node (lf 954862087519248530) (lf 13422805064) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723839311925) (lf 6376087635) (lf 3391773)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3490135)) (node (lf 97318121808009) (lf 630851) (lf 16040960177) (lf 138548129792016))) (node (node (node (lf 42333143965709) (lf 109963377180726) (lf 42333143965709) (lf 42333143965709)) (lf 103366241173652) (lf 121510330785989) (lf 8389615677)) (node (node (lf 100615985488019) (lf 126459138850916) (lf 100615985488019) (lf 100615985488019)) (lf 139100905971869) (lf 12839492372788972978204) (lf 3326251)) (node (lf 1302685) (lf 1630279) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 7315267629) (lf 7315496973) (lf 1007715) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066161770526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234829) (lf 14832738501) (lf 679987)) (node (node (lf 17043571204103) (lf 12214689846) (lf 17043571204103) (lf 17043571204103)) (lf 31339772796967) (lf 990910679573217428) (lf 139105067049149)) (node (node (lf 118209782210711) (lf 15301853284) (lf 118209782210711) (lf 118209782210711)) (lf 69823350956091) (lf 14832804045) (lf 3506485)) (node (lf 1286289) (lf 47833655336967) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 78582687194285503361908741) (lf 12885426211) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 14966972615) (lf 8121131061)) (node (node (lf 10403111059) (lf 12885934144) (lf 10403111059) (lf 10403111059)) (lf 1107986125593821334) (lf 8191327264458147414166) (lf 8523817025)) (node (lf 10404369013426501148690) (lf 105015642808479) (lf 12913288357382577569822) (lf 3342661)) (node (lf 99517145063557) (lf 8486466154191170060422) (lf 1941739) (lf 3539321))) (node (node (node (lf 2617434119) (lf 13423149128) (lf 2617434119) (lf 2617434119)) (lf 11879686313) (lf 14027432137) (lf 7986798647)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (lf 12685107355) (lf 14564384981) (lf 3383707)) (node (lf 51131384569883) (lf 1630403) (lf 6913040483) (lf 3293521)) (node (lf 127005338443943) (lf 110514274869385) (lf 9298226494919463764140) (lf 85771570872336))) (node (node (node (lf 4899086345) (lf 117659824472116) (lf 4899086345) (lf 4899086345)) (lf 12550824083) (lf 14295916691) (lf 16712122584)) (node (node (lf 5838659603) (lf 15772319828) (lf 5838659603) (lf 5838659603)) (lf 139101174472891) (lf 16846151899) (lf 3440927)) (node (lf 10551960982613777399830) (lf 125908377215173) (lf 107598678076771388835266596) (lf 3342685)) (node (lf 96768366002312) (lf 1794253) (lf 130857723101360) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 109961766567966) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 15906480269) (lf 2023635)) (node (node (lf 927837190414786694) (lf 12214845494) (lf 927837190414786694) (lf 927837190414786694)) (lf 93696104730989123407855654) (lf 1761367) (lf 139104999932092)) (node (node (lf 3825393673) (lf 138553901154406) (lf 3825393673) (lf 3825393673)) (lf 69823350956063) (lf 16980353181) (lf 3473719)) (node (lf 303139) (lf 98531217785703672605851654) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 14966972559) (lf 7852564565)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 3825655861) (lf 9076798001593970114710) (lf 3162371)) (node (lf 120407060603027) (lf 4362592317) (lf 14967038111) (lf 3408201)) (node (lf 125906229502117) (lf 57729259987013) (lf 1941613) (lf 3391869))) (node (node (node (lf 11208302727) (lf 15436415078) (lf 11208302727) (lf 11208302727)) (lf 12953460905) (lf 1712329) (lf 16712130743)) (node (node (lf 117110136283283) (lf 117661166649416) (lf 117110136283283) (lf 117110136283283)) (lf 12550824091) (lf 16711885015) (lf 3375385)) (node (lf 12684861595) (lf 46734412161093) (lf 1876069) (lf 3473749)) (node (lf 127005875364007) (lf 114912455598217) (lf 13503516619794991923246) (lf 100065222246416))) (node (node (node (lf 110512261111941) (lf 15772057652) (lf 110512261111941) (lf 110512261111941)) (lf 93089501971846011145191444) (lf 51132995510293) (lf 8389615707)) (node (node (lf 3691175943) (lf 125358687682646) (lf 3691175943) (lf 3691175943)) (lf 106115557138605) (lf 9224371956933029675162) (lf 3227941)) (node (lf 10671579287) (lf 117111747289221) (lf 129757741859012) (lf 3342691)) (node (lf 1433773) (lf 1053962173398220994) (lf 974965) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 126454441230366) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 6376005711) (lf 2056371)) (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (lf 93696104730988573316399126) (lf 103367511432038939215151126) (lf 8523735135)) (node (node (lf 10330573028832359645192) (lf 16912449643) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 69823216672799) (lf 1826911) (lf 3350935)) (node (lf 1351717) (lf 127008023060679) (lf 66527500755045) (lf 3506547))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 44535523123217) (lf 8523817079)) (node (node (lf 5704425491) (lf 15302418532) (lf 5704425491) (lf 5704425491)) (lf 4362543157) (lf 5973401685) (lf 3252619)) (node (lf 120409073868947) (lf 12953559217) (lf 1827033) (lf 3195211)) (node (lf 1026919682631049348) (lf 57729259970569) (lf 15906676941) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16912810108) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 1728595) (lf 1117028512710705334)) (node (node (lf 117110136283269) (lf 15772221512) (lf 117110136283269) (lf 117110136283269)) (lf 35738222026805) (lf 136903762026697) (lf 3490073)) (node (lf 121508719730843) (lf 55530236715013) (lf 55531981545509) (lf 3408215)) (node (lf 1035927981531652230) (lf 972888033719779464) (lf 16040714415) (lf 117657408552976))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 93091568025198314593222676) (lf 102762974708232082422267924) (lf 1135045110511911098)) (node (node (lf 47832446984211) (lf 136353804124246) (lf 47832446984211) (lf 47832446984211)) (lf 139101174472861) (lf 51132995575837) (lf 3326247)) (node (lf 8191210140077751713934) (lf 7822338331541218279556) (lf 129757741613220) (lf 3457381)) (node (lf 1925307) (lf 6241755205) (lf 974947) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 10604232734) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 100949364644900102929432590) (lf 1126035161941164210)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 135801968320663) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 106115691372719) (lf 69825364418639) (lf 3547567)) (node (lf 10773348923200854310916) (lf 118211393151111) (lf 893035) (lf 3408249))) (node (node (node (lf 1105927) (lf 12215189558) (lf 1105927) (lf 1105927)) (lf 11879702697) (lf 14027448521) (lf 8523800679)) (node (node (lf 3556941829) (lf 1597547) (lf 3556941829) (lf 3556941829)) (lf 11511308769138242404404) (lf 66526426865737) (lf 3391749)) (node (lf 981886983818403986) (lf 581699) (lf 1810641) (lf 3342667)) (node (lf 10846928735012479320070) (lf 99135754527523827993837576) (lf 15906480301) (lf 3441023))) (node (node (node (lf 4899020807) (lf 12080144436) (lf 4899020807) (lf 4899020807)) (lf 12550840499) (lf 6107619411) (lf 113643491687329514818043960)) (node (node (lf 954862087519248516) (lf 117661971955796) (lf 954862087519248516) (lf 954862087519248516)) (lf 33538661785629) (lf 104576584825608357357961242) (lf 3440925)) (node (lf 34636696870935) (lf 97926681079912863791333380) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 792726454291169416) (lf 647235) (lf 16040730801) (lf 9664708624))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517749035156) (lf 121510599237781) (lf 8389501021)) (node (node (lf 118208171532435) (lf 15301697636) (lf 118208171532435) (lf 118208171532435)) (lf 139100905906333) (lf 14832853205) (lf 3375413)) (node (lf 12953313425) (lf 47834058006599) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 4094009381) (lf 100344827939109294114897932) (lf 1007699) (lf 10470015004))))) (node (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 15906480325) (lf 111830139851395718072385586)) (node (node (lf 25840603766799) (lf 15772074038) (lf 25840603766799) (lf 25840603766799)) (lf 31339772796951) (lf 972894631594852500) (lf 139104127525053)) (node (node (lf 118209782145159) (lf 15435915366) (lf 118209782145159) (lf 118209782145159)) (lf 35738356211743) (lf 16980353237) (lf 3522869)) (node (lf 1581213) (lf 56629748359175) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 9463472261) (lf 1597475) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 16040714439) (lf 8389566565)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 1107989974220062870) (lf 9076798002144061571222) (lf 8389599297)) (node (lf 87421711769747) (lf 864796144299262110) (lf 14967070935) (lf 3211591)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 1958123) (lf 3187075))) (node (node (node (lf 4764917767) (lf 14228455508) (lf 4764917767) (lf 4764917767)) (lf 12953460909) (lf 114912724066449) (lf 7986667575)) (node (node (lf 46732801187861) (lf 1032259) (lf 46732801187861) (lf 46732801187861)) (lf 16845873339) (lf 119311441764553) (lf 3178765)) (node (lf 10478020865789331144716) (lf 1728707) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 100616656707719) (lf 114912455614601) (lf 1957999) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 125356405981236) (lf 110510650499207) (lf 110510650499207)) (lf 837769598330101906) (lf 14698602707) (lf 2040024)) (node (node (lf 2080563207) (lf 136353669906516) (lf 2080563207) (lf 2080563207)) (lf 103916399665309) (lf 14967070875) (lf 3490079)) (node (lf 10551960982613777399822) (lf 117111478853765) (lf 107598678076773038304034852) (lf 3211615)) (node (lf 96768365985928) (lf 1695939) (lf 130857723101360) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 116558836432926) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 927837191354310790) (lf 12885450816) (lf 927837191354310790) (lf 927837191354310790)) (lf 93696104730989123407855638) (lf 52232641372183) (lf 1139548160517701820)) (node (node (lf 1261038683465875464) (lf 15436071014) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 34638576148511) (lf 139103053717709) (lf 3506487)) (node (lf 319523) (lf 118211393167559) (lf 1108012517094375590) (lf 3482023))) (node (node (node (lf 10000375941) (lf 15301640227) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 16040714383) (lf 7852564533)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279136309) (lf 1777753) (lf 3187075)) (node (lf 102815008776339) (lf 11806208975238779568176) (lf 14966972575) (lf 3457353)) (node (lf 125906229436549) (lf 40136939708425) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 13355786375) (lf 1376363) (lf 13355786375) (lf 13355786375)) (lf 11879653521) (lf 14027399313) (lf 16577781975)) (node (node (lf 99516339626117) (lf 125357748158536) (lf 99516339626117) (lf 99516339626117)) (lf 16845856923) (lf 136903762043081) (lf 3408153)) (node (lf 14832345243) (lf 55530505183301) (lf 57731139264581) (lf 3490133)) (node (lf 127005875298439) (lf 972891882211819716) (lf 13503584176538449985582) (lf 105562780467216))) (node (node (node (lf 110512261177481) (lf 136351522422836) (lf 110512261177481) (lf 110512261177481)) (lf 93091568025198314593337364) (lf 102762974726248130400632900) (lf 16980599003)) (node (node (lf 5838659591) (lf 126458199326806) (lf 5838659591) (lf 5838659591)) (lf 106115557138589) (lf 1810525) (lf 3309861)) (node (lf 10671579279) (lf 125907840311429) (lf 129757741858980) (lf 3375461)) (node (lf 1532077) (lf 1679437) (lf 958563) (lf 116558702215196)))) (node (node (node (node (lf 872488965) (lf 10604077086) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 7449747535) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015642841239) (lf 103367511405016791359471638) (lf 8523735103)) (node (node (lf 1261056277933637640) (lf 16913358972) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 69823216607263) (lf 69825364451415) (lf 3408193)) (node (lf 55528894341157) (lf 118210990497927) (lf 57731273498697) (lf 3539315))) (node (node (node (lf 13221666949) (lf 16912449571) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 44535388905489) (lf 8121147495)) (node (node (lf 1946329093) (lf 15435874371) (lf 1946329093) (lf 1946329093)) (lf 66524816023605) (lf 66526426882121) (lf 3293443)) (node (lf 837756402579759250) (lf 106115624304816) (lf 1827025) (lf 3244363)) (node (lf 1368103) (lf 99135754527527676485877828) (lf 15906676909) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1376382) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 5839167571) (lf 2039929)) (node (node (lf 810733704834072708) (lf 136352864600136) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738221977645) (lf 16711885001) (lf 3522841)) (node (lf 12684861589) (lf 55531042086981) (lf 59930430971941) (lf 3424599)) (node (lf 97318121824421) (lf 972891882211819656) (lf 1076488969238724782) (lf 9664552976))) (node (node (node (lf 15944059559941) (lf 12214362166) (lf 15944059559941) (lf 15944059559941)) (lf 103915996881045) (lf 102762974726246480931749908) (lf 2072701)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 103915996946589) (lf 68725718556701) (lf 3244331)) (node (lf 10671595665) (lf 8412634141899923931268) (lf 1892455) (lf 3506533)) (node (lf 128655344124076) (lf 7315497029) (lf 974931) (lf 10469859356)))) (node (node (node (node (lf 2483134469) (lf 1376291) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 14027448519) (lf 8389599349)) (node (node (lf 10403094675) (lf 15772155968) (lf 10403094675) (lf 10403094675)) (lf 855784546461073558) (lf 122609976533143) (lf 115457101795695841518534718)) (node (node (lf 32437673631771) (lf 16644030584) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372703) (lf 52232641437727) (lf 3178821)) (node (lf 99517413531813) (lf 127008023044231) (lf 909419) (lf 3449251))) (node (node (node (lf 1543577607) (lf 12886278208) (lf 1543577607) (lf 1543577607)) (lf 12953460911) (lf 1712335) (lf 8523800663)) (node (node (lf 5704425477) (lf 16643981379) (lf 5704425477) (lf 5704425477)) (lf 1531963) (lf 5973385289) (lf 3416479)) (node (lf 981886983952621714) (lf 680003) (lf 1777873) (lf 3391821)) (node (lf 10847144907794593103878) (lf 99135754527527676485877768) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 1140924421) (lf 13087703092) (lf 1140924421) (lf 1140924421)) (lf 12148170899) (lf 5839151123) (lf 16712122584)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 68723570810909) (lf 14967087323) (lf 3490077)) (node (lf 52228882915351) (lf 117111747322053) (lf 107598678076773038304280612) (lf 3391835)) (node (lf 96768366002340) (lf 12175328519692063703106) (lf 15906513073) (lf 86871887822876))) (node (node (node (lf 918828892453732493) (lf 117659958689846) (lf 918828892453732493) (lf 918828892453732493)) (lf 846776247694688404) (lf 119311307415701) (lf 8389500989)) (node (node (lf 118209782145171) (lf 15772450916) (lf 118209782145171) (lf 118209782145171)) (lf 7084401006900703232156) (lf 16980353243) (lf 3391797)) (node (lf 1302673) (lf 56630151028807) (lf 108203214755541699262988326) (lf 3424615)) (node (lf 3020201997) (lf 14027432133) (lf 1007667) (lf 10603487262))))) (node (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 13758931085) (lf 2056439)) (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 31339772698647) (lf 990909030104334484) (lf 139105000063196)) (node (node (lf 819742003734659206) (lf 15772467302) (lf 819742003734659206) (lf 819742003734659206)) (lf 69823350956087) (lf 14832803997) (lf 3359031)) (node (lf 1581201) (lf 56630687948871) (lf 1108016365720846534) (lf 3211631))) (node (node (node (lf 10000343173) (lf 13422362659) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 13893165199) (lf 8389566549)) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (lf 9076653868811560468630) (lf 9076770979996205891734) (lf 211114689265784)) (node (lf 120407194837147) (lf 860289795624386718) (lf 14967070879) (lf 3342663)) (node (lf 125905424130181) (lf 1646665) (lf 1925347) (lf 3219847))) (node (node (node (lf 4765048839) (lf 14362673238) (lf 4765048839) (lf 4765048839)) (lf 11879686289) (lf 1712333) (lf 16712130791)) (node (node (lf 99516339626131) (lf 1597566) (lf 99516339626131) (lf 99516339626131)) (lf 12819325083) (lf 136903762043093) (lf 3244301)) (node (lf 10478164998020038606868) (lf 1859779) (lf 15504023779) (lf 3391829)) (node (lf 127005875314855) (lf 119310502125705) (lf 69826438291535) (lf 11275468816))) (node (node (node (lf 110512261111943) (lf 126455917625396) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 14430134419) (lf 2056315)) (node (node (lf 3691241495) (lf 138552693194836) (lf 3691241495) (lf 3691241495)) (lf 139100906021045) (lf 14698569883) (lf 3522847)) (node (lf 10551960982613777367054) (lf 125907571875973) (lf 130307497681093) (lf 3318163)) (node (lf 483375) (lf 1794255) (lf 15973613744) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 117658348077086) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1695823) (lf 2056419)) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (lf 93696104703966975552176150) (lf 103367511432038939215151174) (lf 139104060407996)) (node (node (lf 1261056275651919880) (lf 16643981419) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 69823216705567) (lf 139103053717661) (lf 3522871)) (node (lf 417827) (lf 127007486189767) (lf 1108016365720617126) (lf 3359091))) (node (node (node (lf 11074117765) (lf 15435874339) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 8781650092566125265038) (lf 7852433461)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 4362543159) (lf 48934106603593) (lf 3195139)) (node (lf 120407194820755) (lf 12953575613) (lf 1004422578034032798) (lf 3490121)) (node (lf 810742502202318980) (lf 48933703852103) (lf 13429788191944845393964) (lf 3441021))) (node (node (node (lf 11208351879) (lf 1925288) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 14027399313) (lf 16577781943)) (node (node (lf 117108525670533) (lf 126457259802696) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150620029082) (lf 14564368585) (lf 3424537)) (node (lf 103914386186389) (lf 55531042054213) (lf 57731139264549) (lf 3539285)) (node (lf 819750800968704134) (lf 7969930299079227113608) (lf 16040911055) (lf 9664225296))) (node (node (node (lf 756683911430455428) (lf 138550545711156) (lf 756683911430455428) (lf 756683911430455428)) (lf 93091568007182266614972436) (lf 102762089264516544363790356) (lf 16980598971)) (node (node (lf 5838921751) (lf 14362173526) (lf 5838921751) (lf 5838921751)) (lf 139101174472885) (lf 51133398294557) (lf 3211559)) (node (lf 12819095707) (lf 125908377182341) (lf 125909249589412) (lf 3391845)) (node (lf 1532079) (lf 5436448837) (lf 958547) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 136350046027806) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 6375989319) (lf 1859763)) (node (node (lf 1204243) (lf 125357211287616) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 103367511432038939215052822) (lf 8523604031)) (node (node (lf 1261056277933621256) (lf 1032299) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 106115691405495) (lf 52232909938719) (lf 3506497)) (node (lf 55528894275589) (lf 127007083520135) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1032227) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 1513254010252525584) (lf 8121147479)) (node (node (lf 3557007381) (lf 15436636262) (lf 3557007381) (lf 3557007381)) (lf 8120639541) (lf 5973401673) (lf 3326211)) (node (lf 981871590655615122) (lf 1597507) (lf 14832836817) (lf 3260747)) (node (lf 56628540203047) (lf 99135164195684672269221896) (lf 16980484301) (lf 3383707))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 6107603027) (lf 8121032793)) (node (node (lf 954848892909928580) (lf 138551887888456) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738221977629) (lf 6376104027) (lf 3244315)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 57731139018789) (lf 3473751)) (node (lf 92919941079177) (lf 972891882211803272) (lf 16040960209) (lf 136349106503696))) (node (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (lf 103366241173668) (lf 102762974726248130400518164) (lf 8389615725)) (node (node (lf 47832447049751) (lf 14362329174) (lf 47832447049751) (lf 47832447049751)) (lf 139100905971885) (lf 68725718491165) (lf 3309867)) (node (lf 12953313437) (lf 8412670172895966150788) (lf 57731273252903) (lf 3539301)) (node (lf 1417261) (lf 7315628109) (lf 974899) (lf 136349911810076)))) (node (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 7449468943) (lf 16040730831) (lf 8121131109)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 1107989974220161190) (lf 135804653068439) (lf 8523849849)) (node (node (lf 50029859676187) (lf 16912466044) (lf 50029859676187) (lf 50029859676187)) (lf 106115691307167) (lf 69825364418591) (lf 3227973)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 876643) (lf 3473785))) (node (node (node (lf 2617319431) (lf 1376323) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 14027448465) (lf 8523800631)) (node (node (lf 5704687637) (lf 16644595832) (lf 5704687637) (lf 5704687637)) (lf 12819341499) (lf 8120901717) (lf 3514795)) (node (lf 1286173) (lf 811075) (lf 122060556402896) (lf 3490125)) (node (lf 100617059377319) (lf 99135754527527676485861384) (lf 139104127590573) (lf 3244417))) (node (node (node (lf 40133315338245) (lf 109963242962996) (lf 40133315338245) (lf 40133315338245)) (lf 12550856883) (lf 14430150867) (lf 2040054)) (node (node (lf 2080563219) (lf 126458065109076) (lf 2080563219) (lf 2080563219)) (lf 68723570745373) (lf 16846135515) (lf 3522845)) (node (lf 34636696870927) (lf 125907840344261) (lf 107598382910851810972958756) (lf 3178845)) (node (lf 792726454291169416) (lf 1695949) (lf 15973843152) (lf 10469269532))) (node (node (node (lf 918828892453707908) (lf 125356540198966) (lf 918828892453707908) (lf 918828892453707908)) (lf 103366241058964) (lf 121510330671253) (lf 114852565098911132447113276)) (node (node (lf 100615985488007) (lf 136354743648356) (lf 100615985488007) (lf 100615985488007)) (lf 9298010295745849426076) (lf 139103053766869) (lf 3424565)) (node (lf 1581215) (lf 43435608825863) (lf 108203214782563847118569510) (lf 3457383)) (node (lf 7315234853) (lf 14832771277) (lf 811091) (lf 11275583518))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7614e860d0549 0x3340d482f504fd 0xa9612c82a08353 0x1dba490c4550925) (w 0x17d424849238f5a 0x1b0c3a88491892e 0x9b224bc1150d96 0x9443178925817e)) (q (w 0x24a61768278924f 0x1ca4495c7b70ea1 0x24be3db8706925b 0x44414689318d96) (w 0x24d605f893384a2 0x66a3d5c7ad0f55 0xc35586ad0dd2 0x183430b8588926f))) (q (q (w 0x3bc25981109273 0x16c401a83749277 0x19b434384810906 0x24ac365493d88c2) (w 0x4544a0c493127f 0x124a4a1c063096e 0x120a4a2c5f70c06 0xa324a3c6870c22)) (q (w 0x252e07b894984a2 0x253622a84af08e1 0x12a23dac7b70f69 0xe34251c4a30c16) (w 0xd9424244a98a52 0x18444a8c0d3129f 0x255605b826c92a7 0x180c2f782b305ae)))) (q (q (q (w 0x21bc2d8886492af 0x239c2d888dc92b3 0x2576303868692b7 0x22844afc17f1031) (w 0xc6418f81f492c3 0xc7e2a185788633 0x1d1236cc7ad0db1 0x227a4b1c7510f6e)) (q (w 0x259e40b896582fe 0x25a637f879d0db5 0x14fa4b5c7ad0e29 0x258c239496d8896) (w 0x1884258848f12df 0x1e3c302497188aa 0x1e7437f478f8d86 0x1dfc3c687568dff))) (q (q (w 0x25d649786fa92e7 0x9ba4bbc7ad0e8d 0x25ac37e4979855a 0x1944150496b865a) (w 0x25f61c984a692f7 0x1b6c3a4c79d0e91 0x12924bfc14908ea 0xd7424049818a56)) (q (w 0x69447e81f49307 0xe542514985833a 0x25c631b8970930f 0x25e24c4c24103e9) (w 0x17c4135497984a2 0x192447b426b84e6 0x262e325866284e7 0x1b724c6c5b10d1d))))) (q (q (q (q (w 0x69413b46bf8d7e 0x263e0d281e48dbb 0xf7437b87670e71 0x1924330499183d2) (w 0x265646a88cb1327 0x9e24cbc1c50545 0x266e065899984ba 0x1a2a4cec24b0669)) (q (w 0x17bc23b499f85de 0x1ae437c446f88de 0x1eb43cd447783d2 0x117c24146f98dfa) (w 0x268e17c868a9343 0x7d24d2c63d1239 0x143c24149a78cde 0xf4c1fe83d49353))) (q (q (w 0x26b610281f49357 0x424d7c7ad0df9 0x16dc34748bf917e 0x1c0a4d9c5111363) (w 0x26de3a689b58ed2 0x26e63b9878d0e95 0x9e24ddc56108e6 0x6fc14e49bd85f2)) (q (w 0x1d363b4874c937f 0x1a3a4e0c24b03c9 0x25dc3cd49c38b56 0x271e2928986938b) (w 0x177a3bcc7b70ef1 0x19b427549c98b62 0x1c0c35f81449397 0x2736284853e8d7f)))) (q (q (q (w 0x7a24e7c60308e5 0x7240f146f78dee 0x274e28589a293a3 0x7924eac4250ba9) (w 0x17a2120c241033a 0x1a2a4ebc5b90486 0x1af438449d98c0e 0xab412886fd051a)) (q (w 0x276e31c862312f2 0x26f2404c8090021 0x92c0f149bd84b2 0x1bfe37f87ae93bb) (w 0x1992145c3070515 0x1b043ad49df895a 0x15ba4f0c70f0932 0x19c430d49e386c6))) (q (q (w 0x279e301826c93cb 0x27a63dd879d0ea9 0x1bd44f5c7970d61 0xbdc0fa49ed8006) (w 0x27ac39a49ef85ce 0x19ca4f5c3dd0006 0x98430d82a10592 0x27ce3cb873493e3)) (q (w 0x15aa4fac25904f5 0xbec0fa49f78b7a 0x1ae435b42fb85d2 0x1b143d287308d6f) (w 0x17fc2ad46b987ba 0x1d1c3b7846d0d8b 0x82c0fa46bd8d7a 0xa9413d82790642)))))) (q (q (q (q (q (w 0x97c30d476f84b2 0x11b41a4856a93f3 0x1d663b4875893f7 0x31c4cc49fd8e1a) (w 0x27fe06389bc9333 0x26f2500c25f03e9 0x19b430d4a03819a 0x281e323865e940b)) (q (w 0x282644b834f1121 0x282e2f382090bbd 0x1242506c4c70cb9 0x19144a54a0f93fa) (w 0x170a508c2ab1297 0xa3a505c5df1416 0x1da43974a1393fa 0x1b5636086d48e5f))) (q (q (w 0x1f8a50ac34f08d9 0x1d243d74a178172 0x1acc35880028e93 0x1ace36681168d63) (w 0x286611382210669 0x286e137860308e1 0x170a50ec4310bbd 0x287e2f085e70802)) (q (w 0x21924f2c46513c9 0x21e2510c85f069e 0xa82511c87f069e 0x9da500c1cb1402) (w 0xb2430d4a2584b2 0x1c3e360870e944f 0x9ba514c1c303e9 0x28ae05f82ab04a2)))) (q (q (q (w 0x7a2360c6c10e09 0x6ac512470593da 0x7a637a81e893db 0x1bd642181c710f1) (w 0x7d239ac73507b9 0xb940fa4a2d85c2 0x28be44e87e705ea 0x45a518c12709d5)) (q (w 0x1eb43664a3380ae 0x248c39546fd8dfa 0x28de05c87ea946b 0x9e251cc03304f1) (w 0xabc42b4a3b8416 0xaac42c4a3d8566 0x9ba51eca3d10e6 0x24d251fc62f017e))) (q (q (w 0x290631f80e70626 0x1b44396c78d0e59 0x285e05f8a169487 0x1f1a522ca43022d) (w 0x16fc2b64a4780c6 0x18fc07382909493 0x29364bb86cc9497 0x1aac0014a4f88e6)) (q (w 0xc4c52546ab8d5a 0x292e49586fa8d5b 0x3bc49d893f0929 0x1252528c4550c8a) (w 0x29340884a139426 0x29342384a5388e2 0x62c0c78a3e94ab 0x20ec157883c94af))))) (q (q (q (q (w 0x296e0e3883c94b3 0xb3a367c79d0d9d 0xc141484a5d84be 0x17dc1444a5f8c8a) (w 0x3a440142898522 0x298637e826e8523 0x45a531c36f0add 0x1c1c1474a658176)) (q (w 0x26d413646c38d86 0x452383c5eb0da6 0x3a43ff49b59486 0x299e1b784889487) (w 0x29a623182610c35 0x284a52dca5b10e5 0x117c2524a138c8a 0x22e114808a94d7))) (q (q (w 0x1252536c0dd0929 0xa4e322829313fa 0x9b2516c2eb1459 0x13543324a6f92ea) (w 0x29ce28387fa94e3 0x121253ac0b914a1 0x12cc53a4a7788be 0x29e63db876c94eb)) (q (w 0xc8407c812d02e5 0xc4c07b829294f7 0x29462598a508527 0x12dc1c0851f0921) (w 0x12542ff857894fb 0x2a0605c87e494ff 0x2a0e05c84f51299 0x43a4c9c4cb1325)))) (q (q (q (w 0x2a1e53e8a85927e 0x2642544c4f508e1 0x43a545c11d023e 0x27a434e4a8d949a) (w 0x7b419249e99242 0x151c2c64a8f83d6 0x140844a918c8e 0x2a342394109800e)) (q (w 0x14a42504a938172 0x96451c8a24952b 0x119429284a09473 0x3f423384a6952f) (w 0x3f445f4a998ca2 0x12ac29984a69537 0x24844b18470953b 0x2a0e3138a82953f))) (q (q (w 0x245617789151459 0x43a550c6d5021d 0x18ac2394a5594aa 0x2a9644b8a091547) (w 0x9da331c4d50cc5 0x2a9e0f6825b0362 0xa8a554c7ad0ef5 0x22fa555c05300aa)) (q (w 0x9e4512809b0066 0x24b41dd4aad84b2 0x25344b18494925b 0x11543208381095e) (w 0x1d263a4867e955f 0x1e743b8447588ea 0x2ac63b487748ee3 0x51a559c9b90ab5))))))) (q (q (q (q (q (q (w 0x16ac3444ab5823e 0x1dfe3c6877e956f 0x1d1a55cc4f5155d 0x21438247479552) (w 0x59c08e811b0106 0x147c40c408382c6 0x1dca554c8f5123e 0x184c13c47738f1a)) (q (w 0x13b4057868b0f1b 0x159255dc46d08e6 0x9e40c98613156e 0x24ac3cc4ab784fe) (w 0x2afe18b81f4957b 0x29aa560c5390949 0x160c4f84a6b8986 0x9c014827e8b07))) (q (q (w 0x2b0e03783d493e3 0x239a562c9c508e1 0x1a22563c61d0c42 0x1a7c4734ac98b62) (w 0x158453c87509597 0x150c1c0834f092a 0x26b611189ac94f3 0x9da566c04d0b19)) (q (w 0x185c13d4acf8c2e 0x2b4e22585e695a3 0xa56ac40b00fd 0x1dc54546b78d6e) (w 0x128a56bc1470292 0xb7c56b4ad98a4a 0x58c04380851516 0x21636d86e302ce)))) (q (q (q (w 0x1b6e2a3864d0b19 0xa8a56dc69f1115 0xafc1924add839a 0x2b860d6827a95bf) (w 0x11cc236814102c5 0x1edc3ce87450dc6 0xd3c24987510eaa 0x5063158455095e)) (q (w 0xa8a371c22b053d 0x1d4612c82a5044e 0x7d23aac43d0bcd 0x181c33787b78ea2) (w 0x2b962a1857a95c7 0x2b7a573c64f0549 0x9ea56fc2a50ea2 0x1c6c38c4a3b9476))) (q (q (w 0x2ba62a1857c8e33 0x1dbc56f4aeb8702 0x1dbe12c82790ea2 0x6c256fc64115d5) (w 0x2bae13d848506c6 0xf5255cc0b91571 0x2ac43694aed8896 0x2a36546846e95df)) (q (w 0x1582578c4b711a9 0x43c2ff86d31562 0x35a549c62b1526 0x2bce0058ab1800a) (w 0x1df257ac4af1241 0x1154544477d8f3a 0x120a3cec61d0962 0xb8c0fa4af78a0a))))) (q (q (q (q (w 0x3145444af985e2 0x7bc17f4afb8c5e 0x151c2c34afd83d6 0x2a7e22a8a9e95ff) (w 0xa72580c381091d 0x1c6c3734b03863a 0x269631b89a48dcf 0x1c7a582c39715d9)) (q (w 0x27ce1ad83dd13e6 0x15c6343860f0ae1 0x2c1e46b834f1201 0x836017820d0361) (w 0x19ca027c04f0115 0x16942ea408b8b52 0xe961a183a48b53 0x15221d0c3430741))) (q (q (w 0xd0c1cf4549868e 0xdc61a08370873f 0xdca1bbc34106ed 0xd041ba43738682) (w 0x12a626484a886eb 0x170a1d1c3430745 0x16944ea45c38b46 0x19ce3248a0c8bab)) (q (w 0x16ba4eac64b0cbd 0x6340dd45af8b36 0x6f60c681bc8377 0xe2a1adc33906b5) (w 0x62c0cc438b8676 0x17362ce85cc8333 0x172a1acc33906b1 0x167c2a245cb8b3a)))) (q (q (q (w 0x66e0c5819a8a8b 0x25e2493c2ab124d 0x19c4e849798c46 0x28363178a2a93a3) (w 0x2b7a331c6470cc5 0x18fc1454a2b8b2a 0x29f60748a7c8517 0x2a2252fc0f714bd)) (q (w 0xaac5204a898c4e 0x28063278a009483 0x24d249ec3e91279 0x2e454949358556) (w 0x29e63208a789527 0xa49bc18b126d 0x1abc00146b58d6a 0x8e35d80228007))) (q (q (w 0xf7204cc6c90131 0x1ccc1ee46af8e62 0x1b2639b83dc8d77 0xf72398c73907b9) (w 0x1cf41fd43dd8e76 0xfee39f83fa8e67 0x136a20dc7410835 0x1dac2a244db8eba)) (q (w 0x1cde3c886048a8b 0x181239cc7950c09 0x1eb401146058f26 0x1cce3d687328047) (w 0x1cda26dc7ad09b5 0x1da436947378f5a 0x1b963b486e48da7 0x1b7a1fdc76907f5)))))) (q (q (q (q (q (w 0x1c6c04c46df8e36 0x1abe3d286ae8133 0x1aea001c7a70005 0x1e5c37546bb8f4e) (w 0x1c6e3cb871e8dd7 0x1b2238fc78b0e41 0x1d9c3a146c98f16 0x1ad63b386b48e43)) (q (w 0x1bca398c7670e61 0xf9400846f38e26 0xd161a2801087cb 0x421a0c3410021) (w 0x22ec0084713904a 0xcde19b80108e77 0x421a1c3430021 0xf840084347868e))) (q (q (w 0xfa61f4801087c3 0x4239ec8410021 0x229c008473f9166 0x1d0e45580108e83) (w 0x423aec88f0021 0x231c00847679186 0x1dae45780108ed3 0x423c5c8770021)) (q (w 0x21740084791916e 0x3e00783ea8023 0xfaa004c00907d5 0x6442a2400d801a) (w 0x1516500829c87d7 0x29e23c9c3e31279 0xd941a247958b2a 0x1414241848908c6)))) (q (q (q (w 0x95412987048f2f 0x112c1b183d68e0b 0x3400788be8f4b 0x15723d3c9110012) (w 0xd9c1eb47ad9246 0x3dc14648258896 0x193c2c64841860a 0xa3243bc1c710bb)) (q (w 0x90c17e488f8e1e 0x229e34385e90cde 0x252a455c5b10d1e 0x9b2457c313055a) (w 0x97413d48b38df2 0x12d446448b7834a 0x187c46e48bb8962 0xe0443348c38c42))) (q (q (w 0xe0c35848c790be 0x24f6249849108ba 0xd3403c84350e65 0x1cc221ac5ad09ee) (w 0x236227bc51d0a2e 0x9ea399c903069e 0x29e612c8a018346 0x2b7e46c85991205)) (q (w 0x2c2640885991015 0x2c2e43f859910f1 0x2c3646e85991191 0x1a94587c6a3123d) (w 0x18dc25889209623 0x187430f89009627 0x2c5e21e853e962b 0x2c6630f862310c9))))) (q (q (q (q (w 0x2c6e42f859910c9 0x2c76480859911ad 0x18ac1ab807512fd 0x944537894a963f) (w 0x2c8e18282a91643 0x9da592c1c70b11 0x2a9c12d8b278066 0x116422b89ea954f)) (q (w 0x2cae05c846e9653 0x11ba522ca45077d 0x2cbe08b8b2d949a 0x26bc4bb89cf04d9) (w 0x1a2c10489a6939f 0x83c0d849a78d1e 0x184c13b82790066 0x9e2598c68f0d16))) (q (q (w 0x129a553c25b154e 0x3ec0564b338c22 0x31c092825d08ce 0x2cde12b828c966b) (w 0xc7440d4b3981c2 0x37c0884b3b9116 0x17d41464b3d8166 0x25dc49784710c06)) (q (w 0x39c08886cd0d96 0x2d06301828c967f 0x1fa5a1c66f0d15 0x5d43f34b45880e) (w 0x34c19b41758f9a 0x14344c14b478196 0x2d2e06984829693 0x24006800f0eb9)))) (q (q (q (w 0x240068768969b 0x5dc3e24b4f9232 0x4143b441818302 0x261e080898696a3) (w 0x58a5a9c7b50d95 0x2bc2424b558dce 0x2d6602b810c96af 0x11b254dc1051535)) (q (w 0x16ba5adc33d0672 0xfc43c1c6af0f06 0x1e0a0fcc59b03f2 0xe4c25043f18b36) (w 0x1adc39147838c9a 0x7e19c801f06b2 0x27ba1acc25904f1 0x1d9a391c5a50456))) (q (q (w 0x15f25aec10501fa 0x1dcc3cf4045808a 0x150c32d855d0f3f 0xd625afc61f0c6a) (w 0x10c0224b6185de 0x11636a87a28087 0x156a5b1c65b022a 0xbbc5124b658a86)) (q (w 0x2da61fb83f096cf 0x2dae13e86130d15 0x10a5b6c3930b0d 0x2ba2021c6350a86) (w 0x16ac3434ae98c6a 0x2dc601b834096df 0x6c25b9c1cb054d 0x3439f4b758b72)))))))) (q (q (q (q (q (q (q (w 0x25f25bbc009001e 0x2b925bcc45f098a 0x19441524b7b8c6a 0x2dfe069876696fb) (w 0x2d325c0c72f0f41 0x64c2b24b4d913a 0x166c2cf855a9707 0x2e16073828e8b37)) (q (w 0xd0a5c3c24f04f1 0x72c2c44b89801e 0x343b54b8b8ba2 0x2e36478800f0012) (w 0x2525c7c31b0669 0x2a6c2524b91811a 0x28ec5754b938ca2 0x2bae4a8825d0196))) (q (q (w 0x19441ca8105094d 0x2e5e337868c972b 0x1e9a5ccc3530775 0x117c3c14b9b8cda) (w 0x24c43564783898a 0xcd2356c0e7022a 0xe4c1ea4b9d8602 0x10ec22187a6973f)) (q (w 0x121420183749743 0x1c0658ba38906 0x2e9e3378688974b 0x2ea65128a390361) (w 0x1a225d5c5d10b1d 0x2eb60fa89ef0b72 0x12942508053020d 0x2ec60068b70975f)))) (q (q (q (w 0x100c5d9c00906e9 0x1e025dac483090a 0x24c41444bb78e1e 0x25dc2394931822a) (w 0x24640078b4e9773 0x117c2638482969f 0x2eee369810c898f 0x2cfa5dec6cf0219)) (q (w 0x8f40fa4bbf8172 0x35c13d4bc1848a 0x2f16491855a9787 0x2e261c683951711) (w 0x25425e3c0cb0685 0xd841eb4bc988be 0x15262d385489797 0x2f361ea802b0799))) (q (q (w 0xa225e7c3770799 0x32c2424bd1925e 0x2c9e593827897a7 0x1a41b08445079d) (w 0xe5408284a2888b 0x2f5e233834497ab 0x9da5ecc0e7101d 0x18343448b2716ea)) (q (w 0x2e45444b758c0e 0xd342d6855a97b7 0x2d6c454434d8c4a 0x39c182828c8b5b) (w 0x2f7e202837497bb 0xeda5f0c19303bd 0x10442bc4be386f2 0x1e1c2e64415882a))))) (q (q (q (q (w 0xce41da88a497cb 0x6fc14f4be78676 0x2fae0ff819897d3 0x21525f6c621153d) (w 0xb8c5e04bef8d3e 0x2fce351885497e3 0x14c43454bf590a2 0x2fe62d8868697ef)) (q (w 0x2b725fdc5c30bd1 0x17fc23a4add8c9e 0x1a7c42944758bf2 0x2ff61a783ba8bf3) (w 0x17a2566c04b1599 0x182c3304bff8b66 0x129421183a09803 0x210c2cb884a9807))) (q (q (w 0x1aac38e835a980b 0x9ec51d81b08e3b 0x16d40d5856c980f 0x302e17785f89813) (w 0x285257ac92b15e9 0x151c2b64a158c56 0x1b8e11786e2981b 0x2482607c45f094d)) (q (w 0xd3c5954c118c82 0x304e02881d09657 0xa7c04d80510e79 0x7fc1f84c158542) (w 0x12444b9857887e3 0x16c44ae865e982f 0x306e37587349833 0x120260ec9730af9)))) (q (q (q (w 0x18f454f4c1f88be 0x308e1a789ba9843 0x9645938c1506b1 0x133c1b18480982b) (w 0x268626189a0984b 0x1ffa605cc0b10a9 0x1de453f4c2794fa 0x13443324a7f9256)) (q (w 0x302c615c8511853 0x212c0bf8c26985b 0x24ac5388a071086 0x13d422a84710e8a) (w 0x211c25986270172 0x30b442288551326 0x1f844298c0b10a2 0x43a605c2ed05de))) (q (q (w 0x1f1c3f080630172 0x2bd2613c187030a 0x309c3ff86cb0a3e 0x3bc613c63d02fe) (w 0x211c26a8843095a 0x309a616c8551326 0x305418e87ff01d2 0x210c616883b0c96)) (q (w 0x302c4c984d5108e 0x1eda616c4ad10aa 0x1a3c303866f041e 0x214a3dbca250d16) (w 0x20ec29c87b717de 0x302c61688510562 0x147c54f47b7909e 0x211c618c0e9185f)))))) (q (q (q (q (q (w 0x35c04d87b69867 0xd6412c8b27030a 0x30b442882b11076 0x26b23dbcc0b108a) (w 0x14942c149ad862e 0x2a6415184a503a2 0x13d4619800b0ca2 0x160e42a884f0cea)) (q (w 0x13b429884a51865 0x160c429868f16ea 0x1f8406b809b0142 0x1ffc0d5820f030a) (w 0xc6c18e831703ea 0x9645938a25109e 0x12fc6058359015e 0x214431988450c42))) (q (q (w 0xc7642a87b71316 0x160e14e822103a1 0x61406b800b0136 0xc7460a83350c9e) (w 0x302c12c8359164e 0x1ede5388842863b 0x12cc42a80ef184e 0x21444228993108e)) (q (w 0xc7618e883b0562 0x26b45124c279852 0x20ec1588c2a935b 0x30b6268898a9857) (w 0x17a2619c5050d1d 0x30cc2fc4c358896 0x7d41078c2d10a2 0x30ac512831b062e)))) (q (q (q (w 0xc7442a8c0b109e 0x305428289d89857 0xac45f7883b10a6 0x302c6158c2710a2) (w 0x2754428431d863a 0x20e4155883b056e 0x6143f0431d863a 0x305655984729817)) (q (w 0x1cb41dd810b0929 0x11cc3a2874b1256 0xbd44f6410b88aa 0x21444ea8a5885eb) (w 0xc7618e883d0572 0x303a4f6c4bd1655 0x10e429f4a59820a 0x13642384b2b8a52))) (q (q (w 0x3bc24a4c2789ae 0x30b603187ce9857 0xcec2188451076e 0x30b408a43b78672) (w 0x2e3c55f4c2d8306 0x24bc3cc4abf866a 0x30e634588c0986f 0x30ee24080350905)) (q (w 0x231261ecb2d0221 0x1b540884c3f8d42 0x1c45b83749883 0x311605b81109887) (w 0x30ea623c4d10905 0x27419b4c4989a6 0x139c2698c490906 0x12cc6154c4989c2))))) (q (q (q (q (w 0x312e322833d0676 0x1b5415780b91275 0x49c3f48c4b0eb6 0x12645aa875a989b) (w 0x313440380f70a3e 0x191408c833d0676 0x310c5b84499860e 0x20fc5a3848704f6)) (q (w 0xa341288b5590b6 0x30ac3ad870f1887 0x229425b80ef055e 0xc1c24c88a91892) (w 0x139c1f1833d0676 0x2d5224cc64509c2 0x30ea5aac60d0556 0x201c097833709a2))) (q (q (w 0x1c3c5aa8c430626 0x12dc0778c2b0eb6 0xcf419d8c49114a 0x191427084e707c6) (w 0x216a5aac60d118a 0x2304317868b05de 0xcf405c8a8908e6 0x24a2544c88d0672)) (q (w 0xc4c508885b019a 0x49c0958807066e 0x1c3c4bb8a890fd2 0x12cc625875b0ea6) (w 0x4ae44684e109d2 0x24a631384f516b5 0x12645aa812b1151 0x22b432f860d118a)))) (q (q (q (w 0x9b2095c8751326 0x6143f44499936e 0x2a2623980b91423 0x23025aac69f1189) (w 0x13842748b55133e 0x31265aa88c09887 0x313649587990cb5 0x4ac5aacb551179)) (q (w 0x112c264853e989f 0x249c168868a98a3 0x11cc3a78c538d82 0xce419e84bf017e) (w 0xd406a4c558c46 0x139c2418481013a 0x30ac45644e789c2 0x139c25684c318af))) (q (q (w 0x2dc13686fb1256 0x1a2c16882f30fd2 0x313c4608c551152 0x1384274833d0676) (w 0x188c12882b10c72 0x22f443a8c4310b6 0xd9424444e78256 0x2dc3f44c43819e)) (q (w 0x1a2c16882f304da 0x39c4034c4f9182 0x187c2cc855a98ab 0xce42d585b11162) (w 0x1a8c4624c59867e 0x317622588a498b7 0x4ac62fcc5b1179 0x161a095c4e7111a))))))) (q (q (q (q (q (q (w 0x69413f44e7871e 0x318e35288c098c3 0x22325b6c64d16d9 0x2419b4c6598b6) (w 0x31a621e8c67801e 0x22a2635c1a3107d 0x187431088c10a0a 0x22b425488a498db)) (q (w 0x31c6062826c98df 0x31ce16182ed0275 0x1e7e32d879f0ac1 0x6ba63ac64d094d) (w 0xbcc3474c77841e 0x25f6326897c98f3 0x20fa63dc2f30d15 0xb1e16382c3133a))) (q (q (w 0xcda634c44718d1 0x9e413f825d0346 0x31366268c2a98fb 0xcda63fc2ef04fd) (w 0x2a413c4c6b98d6 0x1212635c2ef18d6 0x22a44528c8186c6 0x320e25684bf0982)) (q (w 0x772635cc6b18fd 0x20fc0da8c7f8496 0x196c3cc877915d2 0x22c431c833b0b26) (w 0x20fc02b89c095d3 0x196c3d0872f0776 0x22c419c833b0b32 0x22a422f88ac9383)))) (q (q (q (w 0x320e25f84b91906 0x2c9a635cc6b1891 0x31cc066813b0596 0x4ac635809d066e) (w 0x199c33c8c388597 0x1d14360878f04da 0x22a425f84730e9e 0xcf40a78151019e)) (q (w 0x2bc311833f0672 0x53c0bf8136829f 0x216c12882b10c72 0x27419b8875013a) (w 0x41a0a7c2cb0256 0x1e0c4be80a302e2 0x164c45288b5098a 0x31320a8c45f0b32))) (q (q (w 0x130c45288ad0b32 0xcf419d84ad099e 0x313a0b8c2b10c72 0x316430887770d82) (w 0x1e5c4a38483114a 0x944158850502e2 0x5c645886750c46 0x156c32b815118ad)) (q (w 0x24ac3c787730cee 0xb7413686fb0e02 0x1fa405b81711182 0xce419e833b030a) (w 0x9441588639067e 0xb2c42d862310ea 0x2f3a0a7c14f1162 0x13242db8151979a))))) (q (q (q (q (w 0xe4c0b8cc350896 0x230445288b50496 0x22b441f85990b26 0x249c625865b0cf2) (w 0x1b04495878f0f36 0x11cc3a7874512ee 0x53c45484bf017e 0xcfc19c833d1162)) (q (w 0x21d412882b10c72 0x53e165885b0c46 0x2d6a33bc17f0271 0x22a43c784bf0e8a) (w 0x1a2461984ed0cce 0x16c419f833d131a 0xb0c17986768f2f 0x231434f88c10f2e))) (q (q (w 0x188c43a82510c72 0x4ac0a782cb10b6 0xb2e1db8c5c829f 0x31921dbc88f0eb5) (w 0x5e409d414f829e 0x1a2c3cbc2c3027a 0x13442828c3b0c22 0x248c2b1488f866e)) (q (w 0x1e3c31f88c4928f 0x2d6e19f833d0cce 0x19bc5e7c1790279 0x30e63cb850b0d16) (w 0x229425e8063165d 0x2e452888ad0952 0x5f40b587cf055e 0x1a2c27685090012)))) (q (q (q (w 0x1fa409d8137059a 0x223c45487971872 0x21d419c88b90676 0xcdc0a788bd0256) (w 0x5dc09e42cd911a 0xbcc0a6868b0cde 0x1dda09ec2cd0256 0x24fc08847978d82)) (q (w 0x4f4163813a8f9f 0x129a09ec12b059a 0x31ba163c4a50846 0xcec61e8a51097a) (w 0x9e442d42cd8672 0x39c16682ab111f 0x1fa428288a90172 0x2740968129100e))) (q (q (w 0x3c27680a90146 0x19da096c8b90812 0x1a2c344812d029a 0x536154888e825b) (w 0x3141368969028d 0x216c12882d70c5e 0x14143f488a904f2 0x53408c84ed0a16)) (q (w 0x2234345809d0152 0x29d4454412d825a 0x197a0a6c33b09a2 0x132c4c042cd8c0e) (w 0x131e28684c68cef 0x94407382ab0519 0x4b6166812c911f 0x4e232ec6470cb9)))))) (q (q (q (q (q (w 0x1c0a4b4c6490cee 0x39c49381630dca 0xbe4403885b060a 0x131c4548969024a) (w 0x129c2898423001e 0x27408c88b9094a 0xb0c16880a30156 0x1fa2092c4cb0c92)) (q (w 0x249c42d82f914ea 0xcec625875b0d82 0x2bda263c2af05a2 0x22a415787e9029a) (w 0x54c623414d898e 0x22b426388a9029a 0x496055809d024a 0x1d4a0a6c4d115ed))) (q (q (w 0x312c259862f139e 0xaac19c814d1152 0x192433b414d816e 0x4e442d814d115a) (w 0x223417982ef0fd2 0x4b416882c3024a 0x4f404e80ab0146 0x53c45e812b10ea)) (q (w 0x120c20184848157 0x4ae12681e2824b 0x315a096c8b918d1 0xcf419d84ad0996) (w 0x536189888e827b 0x134445489291421 0x1a844468665095a 0x12220a9c75312ee)))) (q (q (q (w 0x4f433244c78a06 0x22f443a863f02a6 0x2ae05588c1029e 0x22a462580bf12dd) (w 0x12b426584d1115a 0x231209ec339067a 0x14c25240ab8156 0xe6c251414f8942)) (q (w 0x142409b800d0202 0x2aea0a9c00b0a16 0x12aa33bc7e905f2 0x16c42b6488f8202) (w 0x25a602884a69253 0x216c23980b90ced 0x12b419c833d027a 0x312c3a989771182))) (q (q (w 0x18bc05f8472827b 0x22c233bc339067a 0x9ec0c981a50f2a 0x11cc057865f0c1a) (w 0x3bc19c833d0c4e 0x25dc33b885b107e 0x13444548c4b0ea6 0x260626a88a5095a)) (q (w 0x181c30689d31785 0x18ac45881a50cbe 0x20fc4c088c1027a 0x1d4c4bb867710b6) (w 0x12b426888a91896 0x14fa508c0050016 0x28443324bc38a26 0xdd420286869423))))) (q (q (q (q (w 0x16dc1ba4c398c0e 0x284445a4c478b62 0x313603181149423 0x264c5038a111159) (w 0x9b2508c8750156 0x313e12886290552 0x315e22f84c51691 0x4ee33784e90275)) (q (w 0x317a274c43b07ad 0x5fc09a4c5d9422 0x223462fc68b0586 0x2c09d850518ba) (w 0x25bc6254c5d8156 0x312e19c833d0172 0x22a43f486210962 0x21d450888bd18ba))) (q (q (w 0x316c0c2888c98bb 0x284445e8c5d18d3 0x1394295813698bb 0x4d4161868a98d7) (w 0x2c09d8c5e98df 0x138429c81528277 0x22e40c28c6b0276 0x31744568c650016)) (q (w 0x2ae0558a11117a 0x4ee3038611029d 0x1cda0a9c14b0d15 0x14ac4c344e184a2) (w 0x3176128826c930f 0x28440558b551181 0x312c63487e88157 0x133c45688a90c42)))) (q (q (q (w 0x284625688750992 0x2d560bc8c551859 0x22a419c833d1511 0x30b612585e89513) (w 0x312e165883f18b2 0x22943a5872d0ee6 0x248c3968c4a98ab 0x22b461587530eae)) (q (w 0xcec62a8a890986 0x21d42568639067a 0x316c4468a11114a 0xbbc4c64a119892) (w 0x31b446088b110b6 0x284430e861f0c46 0x442508cc5b111a 0x293e19c833d149e))) (q (q (w 0x614625c6a51119 0x39c52780b90fd2 0x315630e88750562 0x201c625c17f1895) (w 0x12c0384c5598aa 0x92c0c381e503ba 0x278c53186a5111a 0x16c44608c551152)) (q (w 0x315641f81a50ada 0x130445489e31149 0x20fc0d28c55097e 0x316622f8c2498ab) (w 0x12e445488a5115a 0x4b262fc4bf0982 0xd8c244412d801a 0x11cc05c87e898d3))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c36a897716aa 0xcf42cb865b0f46 0x188415886390672 0x25dc5448c648fd3) (w 0x2a2631084690f36 0x201a5aac0af04f5 0x293c45680e70a56 0x20fc0d28b5514a2)) (q (w 0x1fa4452844b0a7e 0x22d430b833b0c42 0x317c1588c550a8e 0x31023f4c8751422) (w 0x196c40387a301ce 0x1a1c460861d1896 0x229405785670b2e 0x22a461284830902))) (q (q (w 0x22d41588c5f0fd2 0x315430786150a8e 0x159e50888750c72 0x1fa625489c70019) (w 0x1fa44e3c04915d9 0x12045a3835d072a 0x22a4456845f0906 0x130425f84b9114a)) (q (w 0x30aa3f4ca111172 0x7825aac33d0676 0x1d4c49185610326 0xe5402a88ad16aa) (w 0x22d42c9883f15da 0x18e419f8339160a 0x108c29f4c418c3e 0x92c6324c4b874a)))) (q (q (q (w 0x16145f0856298ab 0xce461a85e70b56 0x3154625844b067e 0x248c2458c4115da) (w 0x18e42258b550ea6 0x2dc2625c83f0c3e 0x14940f28405001e 0x22e462a853f186a)) (q (w 0x112c41f8aed071a 0x31066208c4b115a 0x2d1c625c4630905 0x101462a85e898bf) (w 0x19c19b8c5f06ee 0x1fa4620802b0896 0x21d450885671162 0x3bc24b4c41907e))) (q (q (w 0x144c45a8393115a 0x2a2432d853f0b26 0xcdc1588c5f1152 0xf3402b806700d6) (w 0x112c620883f07ae 0x284443a86390676 0x1fa42b388b10c3e 0x18e4158865a866f)) (q (w 0x1c8403184369513 0x6641ec83db0dda 0x156c5f383bb03fe 0x1e84491872f0ac2) (w 0x22942cc8a890f36 0x22c430f87e9066e 0xce4000833b0ace 0x61338875067e))))) (q (q (q (q (w 0x25dc2d6850518c5 0x18e4158865b0f36 0x22d20cccc6d09da 0x27044528ae90f06) (w 0x64c4568199111a 0x24ac2d6856116aa 0x1e6c3cc89771246 0x18e419f83390cb6)) (q (w 0xac42988c6d09da 0x3c06b41998a96 0x141427e8c7d164e 0xc9c0f6825b0b86) (w 0x17442e78a2d066a 0x17a42f389d10812 0x22e40bf81850496 0x22d441f8c650a76))) (q (q (w 0x6642cc8593114a 0x66643a80010a96 0x17a4344866f1781 0x1a7c46085b105de) (w 0x22c462d888d118a 0x445c853b0332 0xcde0068c668333 0x4b21ecc5b1174d)) (q (w 0xcda096c43d1172 0x30fc46043379172 0x12fc0cc43db8a0a 0x19c23f8c7c886f) (w 0x10945168aed079a 0x282c19b888d0ba6 0x141427d850307b6 0x14ec45c84371152)))) (q (q (q (w 0x65088001107e 0x41edc4c11149 0x2d1c64140018332 0x1e941b183cd009a) (w 0x12fc45444378896 0x130445284370acf 0x650881990002 0x66631084b10cb5)) (q (w 0x15ba21bc4631901 0x14944e545ad8a8e 0x1fa64e2865a8e43 0x27062cc8ac91161) (w 0x22b4544ca33173d 0x11cc3a786d51856 0x18e419c833d0676 0x22d44548623055a))) (q (q (w 0x112c56488b10b26 0x196c5ad89c1114a 0x1d144bb892b0f36 0xce419e80bf08e6) (w 0x188c15682510c72 0x284400088a910b6 0x126423948a590ea 0x2ba619c833d1383)) (q (w 0x94445282d1017e 0x216c3118875055a 0x1e3a452c8a90002 0x11cc57487450cf2) (w 0xcf445288c1017e 0x94431c833f0672 0x216c3118875055a 0x9b2452c8a90002)))))) (q (q (q (q (q (w 0xb440578b551496 0x1c843458af7115a 0x231434f88c10cda 0x284431c80ab08c2) (w 0x188c43a82ad04a2 0x292e452800110b6 0x8f4574c5d30bcd 0x101457c812d066e)) (q (w 0x2d1e45c86870d16 0xcdc29f84290bcd 0xb443478405025a 0x2d6c5e086fb04da) (w 0x12040578b470cde 0xab412888b915ee 0x6d41494b478c46 0x10ac19788070466))) (q (q (w 0x8f42e9853f0a5a 0x16dc57c812d066e 0x117c343868b115a 0x23044468b470c22) (w 0x22e419d869f0d46 0x292c4628251067a 0x21d4000885b1422 0x1414624412d914a)) (q (w 0x4b6452812d0527 0x159a452c14f0685 0x10e41ed42938526 0x22ba525c2930a7e) (w 0x231445680f713c2 0x144c2968529100e 0x18e419e833b1496 0x12e4096480790b6)))) (q (q (q (w 0x230462b83da915f 0x149446283370d3e 0x4b440388af115a 0xf6e43a8a110002) (w 0x1204457c6110d0d 0x292e1fe840113c3 0x292c19b84611395 0x201c1ed853f1892)) (q (w 0x409682930156 0x4b42b388751422 0x2ae183828c8003 0x4b600086651179) (w 0x23044c08a071169 0x4b443a84cb115a 0x2922149c001117a 0x1a240fa860f040a))) (q (q (w 0x17a411289ef07b2 0x22e416585b10bbe 0x19d409e862b1162 0x1cb433b885b0526) (w 0x30ac3a9875712ee 0x134445688a90c8a 0x22f409684ad0996 0x21d419e833b0002)) (q (w 0x192426686608003 0x4f65268112825b 0x2e1a149c2f91319 0x64c0f242cb815e) (w 0x10ec1b183cc866f 0x64c2b943db871a 0x159e2e985e0899b 0x1292330c363183d))))) (q (q (q (q (w 0x31dc2b5467788ca 0xf5a403c6150ade 0x1944153485b8896 0x22c64ea800090eb) (w 0x22d62ad84ed16dd 0x120245cc2690e6d 0x71c15149818a0a 0x284630b82a29397)) (q (w 0x27d25a3c22f03e9 0x92c4e84b55834a 0x2f34202837696b7 0x2fc49d4b6f879a) (w 0x2b245f885e0970f 0x25141474ba78b62 0x24007874297cf 0x2f5a5f8c8e3001a))) (q (q (w 0x193425184a5073a 0x69412d827697af 0x262611c8988983f 0xbec2e8823b0bc1) (w 0x8ec0f14c3f8d1e 0x193c14f4c418386 0x109402683a49893 0xdda62ac3cd07ae)) (q (w 0x2de262dc03508fe 0x193c4fc4b798c9a 0x317e01b81ae93f3 0x6ea631c2f90fcd) (w 0x31962bc857d043a 0xa32633c54710ed 0x2e5a2f5c5f10bd6 0x1c825cbc1f505f6)))) (q (q (q (w 0x32390c4fd08ca 0x196a635c4390882 0xa32636c2b70c46 0x3bc3228c73928a) (w 0x76a63bc92b125e 0x76a012c02f004a 0x9b2017c033004e 0x140c4c147058e0a)) (q (w 0x1d6422a8c2a9307 0xe04268870d1052 0x191c41b882f0516 0x1914256818f031a) (w 0x444022865a8517 0x1e5622a879498fb 0xe0451589730921 0x321618d8be89907))) (q (q (w 0x265a500c0d31401 0x1a7c4194997820a 0x2f262628bc8990f 0x20da644c34f0ac1) (w 0x1a8c4114c8b8d46 0x20d43528822991b 0x15245134c8f945a 0x20c40ce81a503ea)) (q (w 0x96415f8276944f 0x324e34f88369923 0x323a022c045022d 0x32440fa827705ee) (w 0x1d4441880a1144e 0x96415181c7054a 0x2c9a513c9d51066 0x79464881f5040e))))))) (q (q (q (q (q (q (w 0x289c38981a3004e 0xa8c3a882a5038a 0x782152c2591062 0x208a513c1a3004e) (w 0x78c13a89ad1916 0x289c389804903c2 0x27544198831052e 0x1a9441a49ad8136)) (q (w 0x164c41685730b62 0x323e31a82b918fa 0x323c648c24b1045 0x20a40f28621097e) (w 0x28040d18035004e 0x1440e38713105e 0x37404d89ad053e 0x27544198259054a))) (q (q (w 0x1a8c64842a5815e 0x289c389804903c6 0xa9441b809b0536 0x2afa152c9d51066) (w 0x20c413a819d0496 0x28b418d89be935b 0x96441889ad04ee 0x20cc41b8c8d054a)) (q (w 0x1a8c41942a593aa 0x27546458832935b 0x32366498834957f 0xa9455f882316c2) (w 0xa9640e89d51066 0x69455fc5b11819 0x16642cb882d105e 0x1c2c3bf857a991f)))) (q (q (q (w 0x324e30c827a9923 0x63432d8c37051d 0x3c3894c37831e 0x2c1264ac009001a) (w 0x2074417871300ce 0x20b457b85930196 0x1414330845f1792 0x323c40e4661899e)) (q (w 0x1c3c5c287fc960b 0x343bb853f0a5a 0x20b4389855f18d6 0x30945a480cb0692) (w 0x19b44a98af71302 0x133c4cf85ab0c22 0x63c0c685051866 0x18e40c8818b1062))) (q (q (w 0xbbc15288210562 0x20ba2afcc8b1046 0x128c1bc83930afa 0x20ac3fe84c90a56) (w 0x37407780e70ef2 0x188432d8c370f32 0x6342af8829097e 0x208415886390322)) (q (w 0x5fc3fe455f854a 0x18e461b80e70e27 0x130415288210562 0x184c36e881c92a7) (w 0x20a44168505133e 0x209c4a986210c3e 0x322c41182ef0abe 0x1c2430f89468abf))))) (q (q (q (q (w 0x2604147882d0692 0x20ac30880ef184a 0x133c330899f0b56 0x63c0c685051866) (w 0xac431c81910316 0x208c17782a51042 0x157c58288271916 0xcd45a385e68cc3)) (q (w 0x20744c4844b0b72 0x157c58288271062 0x267c33782ef0d1e 0x1ff22afcc8b1046) (w 0xcd40bf8301167e 0x1f7c05c881d0496 0x18842af84ed0a16 0xbbc3308829097e))) (q (q (w 0x20841588c8b1046 0x14e44cf455f854a 0x181c36ec6650cc3 0x157c419881d8cbe) (w 0x13541458826928f 0x264c332865f1056 0x20844a38823055e 0xa2e2af8833054a)) (q (w 0x197a2afc0ef051d 0x69449449478c62 0x2c160d58a4892a7 0x2d1e22f84c51901) (w 0x7725c2c09d059d 0x10141b94bc9833a 0x1cdc3a98c2a986f 0x20a4334862708aa)))) (q (q (q (w 0x199425684d1106e 0xa944108191031e 0xe044a3828b106a 0x281c4178a71104e) (w 0x2eaa152c9931056 0xa2c64649478386 0x2baa145c2a51066 0xb8460f42a588c6)) (q (w 0x1624212839e95d7 0x6144114bab90ee 0x32360cf81e49917 0x323e14582b7103d) (w 0x63c0c682ab0abd 0x20820c6c28b103e 0xab432d455f93aa 0x28344ba818c9043))) (q (q (w 0x636145881f0316 0x248441180e90e25 0x24ac41b86910d46 0x11540c8818f0f1e) (w 0x12c4145881f0c5e 0x323c52b47139066 0xa2c40f87130df6 0x142c34547139066)) (q (w 0x1c4c0c6855e94af 0x6346148828831b 0x16ac2b1882c831b 0x6344d6455f8692) (w 0x2dc5308c448ac7 0x1ff407481850fbe 0x188c0c5818f02fe 0x20cc25c828b103e)))))) (q (q (q (q (q (w 0x20dc2b18823031a 0x207c0c68833056e 0x197c419418d8516 0x6360c686310c6e) (w 0x20aa2b1c9b708e1 0x3252389c18d1326 0x107c2d447fd9062 0xdca4d6c5e10bd2)) (q (w 0x16e43474a61806e 0x20dc3518c8a991f 0x17a2645c7131066 0x7d264ac5b7088e) (w 0x17a42f385b90ba6 0x2f0464a87fd087a 0x20cc41886a31046 0x325e336866f0e26))) (q (q (w 0x1204612855f0d0d 0x20a4413845f0a0a 0x64425684bf0982 0x1c043b9818d1056) (w 0x20cc31182b704de 0x325c0c5818f0e26 0x207c64587df016e 0x112c54441918516)) (q (w 0x164c413882f0992 0x20ac5fc882d0b32 0x325c38186d3031a 0x9bc4d7879b18da) (w 0x18cc0c8818b031e 0x188c64587df016e 0x20cc145881f056e 0xf5c413455f8e26)))) (q (q (q (w 0x1b4c08b80570766 0x188c15b826f0e06 0x207c0c787131066 0xd2421e818b0516) (w 0x20b42e78ba68e03 0x209c2cb8599105e 0x1ff423787010992 0x142428284fd1052)) (q (w 0x1a8c411855f09da 0x18cc64b819118da 0x1d340c6882b1062 0x9bc4d7879b0e06) (w 0xadc64587df016e 0x63c38988330c46 0x20dc0c5828b103e 0x117c2618af68317))) (q (q (w 0x63e17989b2831b 0x321a0c5c18b1069 0x17a20c5c18b0e26 0x62c41b41918b76) (w 0xa2e19f83ea8317 0x261a19fc40318b5 0x133c3d243eb8992 0x1c062c98b7a8abf)) (q (w 0x662021c5930085 0xffc52541998c6e 0x1c4e3288a5887ff 0xf6a3d2c651132d) (w 0x13fc3c943db898a 0x1f7e32288408f27 0x2f723fec59316bd 0x1914615481f855e))))) (q (q (q (q (w 0x209e2648b2a9047 0x1e52414c2ab170d 0x18bc4e74795895e 0x1af631586bc9057) (w 0x2fb223ac5ed08e9 0x190453f482d8c6e 0x30e0618b1e905f 0x42a418c64517cd)) (q (w 0x1c06d410b896e 0x18242c740d981b2 0x118c5d240db8b16 0x163e31587948b17) (w 0x22fa3cac4b11059 0x2d9a416c85100ce 0x142c1494833833a 0x20d60078bb08527))) (q (q (w 0x34417c878d1345 0x22e423948378a1e 0xadc415879a9083 0xadc45948b998da) (w 0x1c72459c62318da 0x91c2f4471d8316 0x1c5e749878b72 0x55e10681b102ae)) (q (w 0x268a0d8c50b0fcd 0x268a106c66d0a02 0x152430d4997859a 0x265e2858996939f) (w 0x1a3a3a3c7471455 0x24ac4184a4b880a 0x254c5524831925e 0x1154411875312ee)))) (q (q (q (w 0x226444a88910702 0x191c32484ad09aa 0x21cc32f86650c12 0x30a444980b913aa) (w 0x265e41e89970fce 0x15b452cc40314c1 0x29fe2d88c190ad6 0x12dc22e80e30929)) (q (w 0x1582544c6410702 0x1e5e316826f0f2e 0x24fe088893f1241 0x242258fc0ef155d) (w 0x15e25afc6370c82 0x2e1e2a18b7b8702 0x2e9615880ef0225 0x1a3a5bbc8fd16ed))) (q (q (w 0x14fa5d3c5b905ee 0x124a5d8c44b099e 0xe1c4f54bcf81c6 0x62c608848f01c6) (w 0x1aec3b2852293d7 0x19041c084948a47 0x28ac5db828e8ecb 0x34c5e34bdd8c8a)) (q (w 0x2c4c55e8198978f 0x2f9e34f8b4e957b 0x222a5f6c375090d 0x21f2615c6330c72) (w 0x23ca62dc6370c72 0x321e62d88870c8a 0x128a645c4c31301 0x128a64bc05100aa)))))))) (q (q (q (q (q (q (q (w 0x2a5a64cc049009a 0xa2264dc64d0726 0x124a64ec31301ee 0xe2a64fc0e90a2e) (w 0x94c49247278e4e 0x328630a8486924b 0x20a651c0e90229 0x62c54540838316)) (q (w 0x2160c580849517 0x1aaa56bc18b15ad 0x62c00146ab8316 0x2ca60c58b288007) (w 0x1ac235bc18b0d6d 0x62c35a46b18316 0x1bde0c586f68d6b 0x7a223bc18b08ed))) (q (q (w 0x62c49e41e98316 0x26460c58990927b 0x1c1200fc18b003d 0x10c42f4418b8316) (w 0x1ad437881bc8e0b 0x21fc2c988808de3 0x2c962a38b24994b 0xa8a653c5a90bc5)) (q (w 0x2e5c3038613037e 0x6fc0fa468d8d1a 0x181c309866f0546 0x83c10285e2972f) (w 0x32ae4ea888a9953 0x2432611c5431845 0x3bc49f4cad8c8e 0x32c605c8caf8c8a)))) (q (q (q (w 0x32ce2db84430bbd 0x11d265ac6b707b9 0x18a430082710aa2 0xa3c300857a88eb) (w 0x1e6438785518ef2 0x3f4252457b8f46 0x17a265bc4670ca2 0x32ee2258cb98b62)) (q (w 0x2082525c4031495 0xa40ee48218c72 0x184c3434cbd83c6 0x236452088c8997f) (w 0x330643c885f1016 0x330e26084bd11c9 0x331631986351219 0x2dc3f64cc79166))) (q (q (w 0x36a665c0bf1993 0x12cc4904ccd9452 0x2f5c1d084a2999f 0x334e074893e99a3) (w 0x33560f581ef05f9 0x19340e4839d0b19 0x1f6109807c99af 0x31c631782d718e1)) (q (w 0x22ec46584bb11b5 0x33661a58cb49177 0xa324e5c64f1395 0x94432282ab01de) (w 0x3376125884e99b7 0x1e6c36089771435 0x193c5924a1b8f46 0x337e026839e964b))))) (q (q (q (q (w 0x44a447c39d111d 0x18045bd4ce18daa 0xa7c60982a099c7 0x339634d82889827) (w 0x1c0c673c6d31889 0x20c6077883099d3 0x208a393c6b70e4d 0x15aa675c28f0c06)) (q (w 0x124a676c56d18be 0x2741a14cef81e6 0x26142b64cf1806a 0x168c0f981f111fa) (w 0x2d0441141f18b4e 0x24ac3d1870f01de 0x1a8c48c41f38f32 0x24422d3ccdd113a))) (q (q (w 0x322a47ec5a7140e 0x117c61d498588be 0x96414f4b418a0a 0x169c4ea89109917) (w 0xd3c50e83b499e7 0x336c43581f10b2a 0x1d6c3ab870f0e5a 0x33cc44283071046)) (q (w 0x23c446984550702 0x134426584d511c6 0x337444e85a30b4a 0x241c48c85a71222) (w 0x169c488866511fa 0x213c2d3891113be 0x169e306827683e3 0xe82427c05512d1)))) (q (q (q (w 0xe0453a486b80aa 0x168c2d285e0910b 0x64c0ee41f183e2 0x16960c9826a8b47) (w 0x20aa44ec7730ab5 0x234e25e82b3017e 0x238e2ad8a350769 0x442478c05703c5)) (q (w 0x2e041de40e181c2 0x158402b833691fb 0x2fac2ad4337877e 0xd3c41549078ac2) (w 0x3bc6324911817e 0x150c31a8043091a 0x22e605f88b88087 0x1ada48cc45d0d61))) (q (q (w 0x1a3a4b4c0e301da 0x14c1cf4a3585a2 0x10401f8cea9703 0x11c35b403f81de) (w 0xc2418186f697d7 0xc262858c788607 0x156a067c0cf14cd 0x6d45f041f983f2)) (q (w 0x2f860748c7c94cf 0xe2424a4c658c6e 0x13e263cc9690d6e 0x13e2364c6c90ec2) (w 0x123c4b48c270ec6 0xce43cc892b092a 0x1154238847307e6 0xf423b1c79b12ee)))))) (q (q (q (q (q (w 0x33ae5198cdd8896 0x146c42a4cf386f2 0x25a46138cf587ba 0xd246798495091e) (w 0x11c423983f30672 0x18dc421884d08aa 0x1e6449587a30daa 0x12c40cc879b12ee)) (q (w 0xd5c1a78621063a 0x1e6c4bb845508e6 0x33de258831d0332 0x35a631c2ef18c5) (w 0x33e65b08b670066 0x1d8c3af84170d5d 0x11cc1f98c2709f2 0x1e6c4bb845508e2))) (q (q (w 0x33ee1778b308ec7 0x33ec429879d1815 0x1154310847109da 0x1e6c4bb854b0962) (w 0x2fcc41e831d0332 0x33fe05c8c0a99fb 0x33f65f9883d19fa 0x1fc2680c2931205)) (q (w 0xeb438e4d03830a 0x38c07681170036 0x33f431b8abd091e 0x24ac3d186d5107e) (w 0x11c423983f30f32 0x25dc22a84b10c42 0x341618e81990f36 0x105c00d83ad13e5)))) (q (q (q (w 0x33d24f9c4950226 0x27cc08b801b12d2 0x33f431b8d05184e 0x1e8c36a884d107e) (w 0x11cc1f987991256 0x1154258862108e2 0xc740cc879b12ee 0x333c61389f299eb)) (q (w 0x1154238847307e6 0x33f65f9883c93e7 0x33f2682c1ad0e79 0x33d405c87e1030a) (w 0x1c741bd83dc99eb 0xcec07680e312d2 0xb540ca826a9a0f 0x1ffc0bf8cfc9a13))) (q (q (w 0x342e18e8abd01d2 0x33da686c96918f9 0x188467a8839017e 0x25a400d8a6499ef) (w 0x215428d83dd1a1f 0x1b5431b8cf713e6 0x20fc3cc892b0f46 0x11c423983f3109a)) (q (w 0x2fc6858c2708aa 0x6643cd89771072 0x18842588cf5063a 0x146c68683dc99eb) (w 0x309c23883f30c6e 0x115405f847306ae 0x12c40cc879b12ee 0x5fc3ff4c278c42))))) (q (q (q (q (w 0xf32685c0e919ef 0xdec65a4d0d8896 0x7c45714d1186a2 0x344e0e6858c95c7) (w 0xa8418b831b03e9 0x16ac5c14d1583e2 0x340417c868f16d6 0x1a7c4504b838ff6)) (q (w 0xd6a68bc6a31a03 0x1d84357871f06f6 0x13e61f984f90ebe 0x1abe3f282f310e5) (w 0x1faa38fc50b0fe1 0x16c42b9475f8a16 0x21c45b0888a8ec3 0x16942b84d19923e))) (q (q (w 0x15c62d8898d05a2 0x16961a583831a21 0x1e3a688c60f0ad5 0x3cc59b46998d32) (w 0x95e12b869901e7 0x7d234cc5470ad5 0x7c418c41f583e2 0x15160f885448633)) (q (w 0xbea50fc1f1143d 0x7c451642fb83e2 0x282e0f88a0a945b 0x27ba57cc1f115f1) (w 0x7c43b749ef83e2 0x260f880088edf 0x324d3c1f1134d 0x7c4007400d83e2)))) (q (q (q (w 0x2cde0f88bac801f 0x2eca5d6c1f11769 0x7c45e04bb383e2 0x2e260f88b88976b) (w 0x30fa4c4c1f11311 0x7c46354bc183e2 0x20d60f88834987f 0x3332346c1f10d19)) (q (w 0x7c45144c6b83e2 0x7c60f88b969453 0xa725cbc0090021 0x3c3c54ccd81fe) (w 0x3c3b34d1b8012 0x10e461f80091a3b 0x10e45a74d1f8882 0x343c84d218882))) (q (q (w 0x1f0a691c009001e 0x5d60ba817b02ee 0x5ee0bf81850fb9 0x228a3e1c17f1005) (w 0x1f9a692c81b02fe 0x262693c80502f2 0x10142e140998236 0x112c2f483d10482)) (q (w 0x28bc13f42418496 0x1252517c0af0172 0x2364495824106f2 0x11c402b80630e8a) (w 0x61c05c8a550fb6 0x188422a81850ff6 0x228c07484b10c6e 0x349667a854b1a4a))))))) (q (q (q (q (q (q (w 0x31b2694c17f1001 0x21c4562c0bf158a 0x61450b4d2b8c42 0x11546928d2a9a5b) (w 0x1d92692c4b10c6e 0xde4536496392c6 0x318417687fa94db 0x349405789030172)) (q (w 0x6fc5164d2f99ea 0x262444581dd144a 0x240c1588aeb034a 0x11c44bb879b0332) (w 0x12c431084551a5e 0x2e5a692ccf51a4a 0x15b25cbc00f001a 0x34aa697c1a10b6a))) (q (q (w 0x12c431b84551a4a 0x6143fd4d259146 0x206a699c0b91a63 0x1efc3544d3582fe) (w 0x61467c80970d62 0x295424a804100ba 0x61c3ed8d3501d2 0x1e6c0cc82b11116)) (q (w 0x11c43a289771256 0x11a44628d2b1a66 0x12c431b862108aa 0x1cf2692cd250cea) (w 0x228a699c009001e 0x2fc42b4d259a4a 0x34e605f88009a6f 0x1adc020c0410929)))) (q (q (q (w 0xae405980e91946 0x34ee258863708aa 0x297c0798beb0929 0x148c1ee830501ee) (w 0x240068d1c81e7 0x2fae5888d2494bf 0xb4e16982d50ded 0x274a16ac21713dd)) (q (w 0x34f617c8d1d8f1a 0x11c405780b90ff6 0xae40cc879b12ee 0x3494258862108aa) (w 0x26f43fd4beb97d6 0x1582692c0af0172 0x7040f04d3f8a86 0x350e05f88649a83))) (q (q (w 0x18dc22a8beb1a55 0xac463e4beb8962 0x6942d64d2b81de 0x319615c8c649a8b) (w 0x148c63280bd1a75 0x135c258862107ba 0x10c429f452397d6 0x351e07481109a77)) (q (w 0x352611d824303e9 0x3a462241df83be 0x1d8c00d81169a97 0x18dc15b8be08ec7) (w 0x353e0d28a249a9b 0x35465f584f51a61 0xc86191832103e9 0x6d4481829d05ea))))) (q (q (q (q (w 0x272c486857f063e 0x147424a881b01ba 0xbd612c84170832 0x35466a886a51145) (w 0x33e26a9cc671219 0x267c0f881850136 0x11a44388d191066 0x222c451891f09da)) (q (w 0x2fc6a68d349aab 0x12c431088a31aaa 0x35566a8885517d6 0x2bc36483f308e5) (w 0x115409f89bd05ea 0x135c25886370c42 0x247c462885517d6 0xb546a742f59aa2))) (q (q (w 0x10c2bf89030376 0x272c001890d0dde 0x37407680e30036 0x31f408b84170832) (w 0x13cc05c852308e6 0x115412c82f50ff6 0x215425886370c42 0x1b544458d51123e)) (q (w 0x24ac3cd89770f46 0xae40cc87990ef2 0x10e5f588c51aaa 0x1b546a886370ec5) (w 0x2fc23988c50f46 0x6643cd897708aa 0x6ee31084b10572 0xcb40fe808f00f5)))) (q (q (q (w 0xa9c0918301028a 0x193c0e386c70dae 0x15e400d890d0d62 0x1804129811704d6) (w 0x6ec63882d7049e 0x125406e80ed01c6 0xfcc29184170832 0x21c405f8c6508e6)) (q (w 0x25dc49587790086 0x1c6436a86c10dbe 0x6643d1879b0f32 0x188422a8d550572) (w 0x2fac26b84b10c6e 0x10e44588c510aa 0x2e405f8b8310e1 0x248c49d80af08d6))) (q (q (w 0x6643d1879b0daa 0x2fac27686210562 0x10e0218d51123e 0x2af20ddc6211589) (w 0x2d3216ac0ef0562 0x8944f742f58a02 0x110c65986890bd2 0x3a43e145018b6e)) (q (w 0x136e33584da8a47 0x272a04cc2550131 0x34699457f84c2 0x1bbe0068d1a8cd7) (w 0x2e3c3b1c31703e9 0xbbc1258ac5866a 0x2e43ce4b839066 0x267a3cec1850ff6)))))) (q (q (q (q (q (w 0x11c404d84ed03e2 0x20cc0c280af19f2 0x25dc3ce891f1a32 0x115423489210ea6) (w 0x222c25886370c42 0x1e76438885505aa 0x1e745f5c0e91a69 0xadc5f58abc8f3b)) (q (w 0x1e7645180430f3a 0x2fae4e5861710ed 0x27aa68cc6a50f39 0x16ac346401b8036) (w 0x240c0c9819d0ffa 0x243417c8d4f04ee 0x45a346c2591396 0x1a343fd84ef0036))) (q (q (w 0x11cc23884ed07e6 0x243468c891f1a4a 0x115443882591396 0x215425886370c42) (w 0x37416a888b118a 0x1b540218abd01da 0x24ac3cd89770f46 0x1e7415c81990f32)) (q (w 0xe046a987328037 0x2362346c379074e 0x11cc1a4868d19e6 0x24ac247801b017e) (w 0x1e6c3cc86d512ee 0xae444581990f46 0x18dc310845505aa 0x1e7442a80430962)))) (q (q (q (w 0x10e12c89ca8037 0x6f22bfc57f0ed1 0x26f43f341bd8436 0x157210dc8731142) (w 0xac449d468d8b56 0x26f634f801a8f3b 0x1f9a4f5c0b902f5 0x228405c8c631a3a)) (q (w 0x1f0a4f5c0af13d6 0x25845b08c639a56 0x1b543ce4cf38c6e 0x33ca0ccc1990f46) (w 0x7d2679c4b10c42 0xc6458182cf037e 0x92c62a8ad29607 0x14e419f880b1a33))) (q (q (w 0x204c4cf8c230a76 0x10c0f88b031022 0x353c0c9809b013a 0x9645b3883319f2) (w 0x188422a848b08d2 0x318c17781850962 0x12c431b862112c2 0x26f44f58b0399e6)) (q (w 0x318e00d8cf50a3e 0x3fc679c0f90eb9 0x27bc0df8323053a 0x66253cca7906b2) (w 0x16455041998562 0x25a463c86b70eb6 0x26ec1aa835707ba 0x26c02188990a86))))) (q (q (q (q (w 0x225c0c980d7012e 0x11a46a78a25164e 0x12c431b862108aa 0x96400d851b0a2a) (w 0x25e446819910e6 0x26c06b823b005d 0x27bc0df8323053a 0x5e40be87cd012e)) (q (w 0x6644398a7908d2 0x25e00d851f100a 0x22820ccc1c51999 0x33d44f58c63012e) (w 0x25e4de801b0a3e 0x147c04b8d2910b1 0x2d843f240978036 0x2bc05c81850ff2))) (q (q (w 0x27ae04b89bd05aa 0x27ac4de8b0319e9 0xbbc3c6899e9543 0x6fc0e385d48f1b) (w 0x2b4c4ee82411607 0x89c4ee42418496 0x43c19a81f500ae 0x267c1258ba70cde)) (q (w 0x902113c88905de 0x15c03188d7131e 0x92c0c3810f0fb2 0x7d44c48b8e8483) (w 0xbbc419899f0cde 0x13b436a82270482 0x3a44908c210eb6 0x12c431b86211542)))) (q (q (q (w 0x27ac4de8cf50036 0x89e04b82d5012e 0x2bc05c869f0435 0x26c0f8421b85aa) (w 0x964593868b0eba 0xa740178cf28483 0x9044f781bf0476 0x13b45d383210332)) (q (w 0x29e425886211842 0x27416781f4805f 0x66414e875d037e 0x2c9c0ce832103e2) (w 0x7c653c8259144a 0xbdc4f78321137d 0xbc06e81f1131f 0x6fc11d88f0805f))) (q (q (w 0xd640f8c9ef021e 0x78a478c8a110e6 0x19bc0e280671a92 0x353c3458241154a) (w 0x15c0ed4241974e 0x6fc11d810f13d7 0x23c412089ef04ea 0x1d4c27686d512ee)) (q (w 0x3a44908c210eb6 0x26f4450802f100a 0x89c16a88730436 0x12c431b862108aa) (w 0xbe04b8cf50036 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(13,4649124500410815144021),(15,25390246441303524251942918),(17,126033025614159698469126149),(18,792726454290980997),(23,448170868138529167868149891124),(31,6937351642939786918192888529625095),(32,846786653429897554813570326535),(33,1040432131384615062),(34,1697905441788559368),(39,113260906021007),(62,1067465272343003277),(65,389300641935207681905832873525591345864708),(66,38365811920806453636391324482660539411576364630033),(69,138555311210682),(75,299613529878632471329365295156),(76,1072080858955935917306779172883),(85,767561212105432901075004178454),(97,250091696365813772688004620293),(103,8449599696438547423365),(108,116560313417877),(109,130857387475110),(112,10330573028834574237715),(121,140706207635732935935380901540173520658142211627873861295046844420),(132,117658348609669),(133,19608465954859358163311341174744621076),(146,972894631594926228),(149,92919873806472),(150,16711868617),(157,1130525566757953671),(158,12581075805824924942344),(160,19608161693956502602547372067463077910),(166,11437553347727475515423),(167,9076798002144061571207),(168,68916741666351189388239046),(169,1139548159443443867),(171,37887460549781589250162963966414004372),(184,76472970774313388463407280),(186,87415469604880),(189,12952256540),(192,106113408417808),(197,3434472669205577010997255577311419462680887300),(198,139102651064468),(199,139101979811997),(200,114362968047789),(204,855784545857036423),(205,1315106069726666756),(212,99517413433477),(216,1139532214645030940),(221,299617156656077804967763263541),(222,1324114369768120326),(239,837762450564874376),(244,1783483730447679532),(248,5679701143810843421490982710067220),(249,933442456179874167462123995191),(250,12483674284),(252,3969701444668359264244805556172129060753260593),(262,139102919237789),(299,4605525854735443687072302089335079348677828627),(309,11363464596172608667668),(313,136905774579798),(324,11437260579666835849238),(325,224307217989731),(328,819741999438938135),(329,139103590326429),(334,104465886920854),(338,7969952817076222886035),(355,9076770979996205965462),(357,103366240133141),(358,2056441),(361,14905446628856040955950),(362,4464580491881843695671),(378,76472712479359561232523328),(381,139100905914525),(385,14905541226988472623148),(388,139104060186781),(396,106115691282591),(398,1376313),(399,108203214782563847118823494),(400,105015642783903),(411,3969979125050295112182113048403669411424706628),(415,125359158239381),(416,108311694327940),(417,109411205955716),(418,116008275722372),(419,124804368744580),(422,107599010100150317097787465),(428,103366375415956),(429,11953940561512800755716),(440,1026937276964864197),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(453,12027736546106405347334),(463,963883583378350214),(464,1035941177416278150),(465,1035945575462789254),(466,1035945575865442438),(475,103669742742809814099181590),(492,139103590383803),(493,1031442526463713481),(494,15053020595190753755202),(496,112709740839044),(498,113809252466820),(500,120406322233476),(501,118210990170247),(504,37480722203628425615786021),(509,129661279064764051601522700),(511,1139529467276435661),(522,108203214755541699263078479),(525,130568047225458517709733902),(538,126035128835749417312296977),(539,8449581680389965119635),(546,7969916788280344584325),(567,12544200349672429617172),(570,51177813389013529809865595747207389204),(571,1842030525603495980),(584,12617996333166656798742),(587,28413003779752412733161480),(588,103065206037019005284663316),(593,999917878962077846),(596,118211393167510),(611,972894631259308180),(614,129757741613093),(621,126035128804232467466305562),(624,1032478869355459468289500438581),(627,9076870067985174880457),(628,972891332455989384),(635,122407650373614628820762655),(636,168797668292200872429664898447055129903108),(640,1139548158437171381),(657,869294789479546903),(674,1040435979809554582),(676,15436906723),(680,68627683121560512525266279196591964182),(687,125908377215112),(689,93393799624234754296659988),(691,129756265054383),(696,762647537207484560066054889492),(701,7646760607675248525644175455338518),(703,69822218352266621926539390),(705,69520245214845237038596230),(709,8412688192242479177875),(711,31133566489239492302766102),(717,13134604256868827963460),(721,96768366002213),(722,2150158273491421285300415744196626),(723,135802303979684),(724,131407076245678),(726,127008962543780),(727,1639378441399271468),(737,1135037413527748780),(741,1648378493358686254),(742,1648386740299874350),(746,131407076188334),(757,11437508280944943357974),(764,138549740429433),(770,129359564235807841105625138),(814,16711999704),(816,1139548159242412213),(817,16711999689),(821,119860593524904),(825,16711868629),(827,9076798003793396162710),(838,107603142224867673034735652),(844,129757876101316),(853,1751936540138848260),(854,38386641651953267430907912),(855,9334903781686459678748),(856,1787965337157812228),(857,1873545827256008712),(858,1823994134176776196),(859,1842008532686258180),(860,9924825742699498405954),(861,14499618272979467206722),(862,1032474637598514425730978979908),(863,11400358069474808725516),(864,3547445),(865,124825944559043676800860182),(866,107598678076773038304157764),(868,307041169708493860410606764060),(871,3449113),(873,3514649),(874,3547417),(876,3416349),(877,1040457422433992870),(878,1139548161389895861),(879,3547421),(881,1108016912255041711),(882,3514655),(883,3547423),(885,3252517),(887,981897982156128310),(888,30830043577577798159613956),(889,3350823),(890,1040441476293132342),(891,1819512527466643500),(892,3088693),(894,2531609),(895,3121461),(896,13208413752811003355174),(898,15839133777),(899,84931429423264009921380372),(903,3547447),(905,7969961830873688367239),(908,3547457),(909,3252549),(910,247610980104290664207699984388),(911,1139536064882180124),(912,139102919516314),(913,1139542110049312935),(915,252563344724350999821138575364),(918,3481929),(919,3514697),(920,14942340130748496445506),(921,1026930674659663941),(922,14610298737421724516418),(923,126035018231867610875183154),(924,130568490055422470280331314),(925,80273342496875),(926,92368775725188),(927,1026900988382969956),(928,900800198816596040),(929,954843394345042004),(931,12581143384562709635110),(932,103065538357668497993728060),(934,3514709),(936,1107986125795221654),(938,15973605552),(940,3514711),(942,864771401797632064),(943,1139532215181967388),(944,139103590449316),(945,869299743725306028),(946,103366958002694580072947734),(947,1134987379439861884),(948,80273342496894),(949,963850593599782998),(951,9076662876011016405140),(952,3449189),(953,3481957),(956,3383655),(958,3449191),(959,3481959),(961,1040453574143418569),(965,819735405523927094),(966,1139531664957284500),(967,124826092412252981700476978),(968,1035908187637710950),(969,1139531116745236680),(970,36573474445607390108893204),(971,2109620692288900960889202582781972),(974,10330721664666721247252),(975,20106967047813608386982015733418360868),(978,968374537145360519),(979,1117012568181407864),(981,3416445),(982,126034796825896133218549796),(986,3383679),(987,16711483464),(993,106115086336030),(999,1544783054457978900),(1007,93694961046367352297766943),(1012,103065390765701509539364920),(1022,36573991003988746660413476),(1027,8449559153044570308740),(1028,711649014467035166),(1038,139104932602037),(1039,11437512786193771020319),(1040,113643491678315717419524149),(1041,12617969311018801217591),(1042,1031443075413639301),(1043,120960709157065),(1044,1261055730124251189),(1045,1032468592268291441402105470996),(1046,9150490364358582894712),(1047,1022571721747150195846537592854),(1048,124825059259460919407075366),(1049,9334921796642577686697),(1050,981897982156251301),(1051,139102516584605),(1056,4650168178185767948605416452004964240816775205),(1063,9076770979996205637767),(1069,118760746287240),(1070,1040455772025577638),(1077,1035941177416278183),(1082,7932955736241568268438),(1083,1040455772025577641),(1090,31133049971391630970118173),(1095,74357461301979076927676551),(1102,128452648465125391567962180),(1106,609133602681357536394053042308),(1107,5132034003921010105882719129247900),(1109,626466878999079603339101806748),(1111,139104060408019),(1112,2039875),(1113,299617156656059775173943246868),(1114,7221164292122016912313637610954820),(1115,1031423831812767891),(1116,299617156656059788918845308981),(1117,963886881912594521),(1119,1116972980930379896),(1121,125358553636981),(1123,8486403092793753395252),(1129,126033652970117782642851893),(1137,19275996696640531701773554442528407620),(1150,113945095817806883876028424),(1155,7221260810945623479514783197593604),(1160,1032472521387962221729939914805),(1162,869298644079460476),(1164,14647106653327127003140),(1168,103367511432038939215175702),(1169,3416421),(1170,93091568137790504703557685),(1171,1387155418501275701),(1172,139103590695076),(1173,3383639),(1174,103669226351078687398985736),(1175,3383607),(1176,26598655680018800080764936),(1177,292180447927029763677280714772),(1178,35666558688428590413291542),(1179,30225580658762184805892100),(1180,130857387319462),(1181,10330568541177932865556),(1182,65969876167093161339265914265216925700),(1183,292182262275129505535263686676),(1184,84931392682915844300881942),(1185,292182262238213492792637964305),(1186,12617996333166656643094),(1187,1108012515215138985),(1188,93696104730989123407880214),(1189,93694961032856553415680031),(1190,102762974726247580644745236),(1191,7969952822025367224453),(1192,7969952822025367494789),(1193,1139536614974202025),(1194,93091568025198314593337373),(1195,1387154319325175837),(1196,1067452076055625780),(1197,1067469668241670228),(1198,139104798736604),(1199,138551418126366),(1200,138546787123230),(1201,103064726547790922779271190),(1202,136350113136704),(1203,136347495432222),(1204,1842020080779714564),(1205,11400380605617169432624),(1206,122060556402889),(1207,103669669072943054303297556),(1208,36573474423088291454156820),(1209,2941271),(1210,2548021),(1211,3416405),(1212,11363739315200122454036),(1213,968378385771675798),(1214,8523368657784919367830),(1215,2352987320683521518265182873354252),(1216,1139529467276443844),(1217,972894631594926281),(1218,139102651064516),(1219,139102180974737),(1220,106115355779241),(1221,16711876791),(1222,139103590645948),(1223,76471531784143406464491670),(1224,262470492037476332793191841836),(1225,2040023),(1226,972887478728573000),(1227,1139547607808778304),(1228,103366241001619),(1229,117110606307475),(1230,106115624304809),(1231,1139548159443738805),(1232,120960709206164),(1233,1139548159443640477),(1234,16643973207),(1235,1139531664621707438),(1236,9335025395928627650708),(1237,972890232944377992),(1238,129757808558254),(1239,3416373),(1240,139102986543292),(1241,139101979771037),(1242,1481732659674791944),(1243,2793781),(1244,2924885),(1245,19275915559573569796066474858350149652),(1247,855784546259771542),(1248,19275591001400993670946697155134767124),(1249,139102986403949),(1250,3088725),(1251,972888033719410823),(1252,139104194699472),(1253,1040432131183288470),(1254,1139532766012637389),(1255,9224480048822248685746),(1256,1040442026653720711),(1257,139104999612573),(1258,2039991),(1259,139102180974761),(1260,139104798605500),(1261,36572293687334791498874900),(1262,106114214838408),(1263,2039897),(1264,9335115471769868869828),(1265,1031448573777617060),(1266,9076816018191838306482),(1267,93091568128783305247465492),(1268,21103969179244283185913056284169977878),(1269,792726454291169289),(1270,12544240884268099248157),(1271,139100905971886),(1272,103366240837765),(1273,255945842735248666623579901934277183267507191805034516),(1274,100617461989524),(1275,1139536614974398660),(1276,9224412492627606724791),(1277,6896603642159452267358795009269842),(1278,2810167),(1279,1139511323186667667),(1280,959366238378991749),(1281,1139511323186667653),(1282,9335160511064878760114),(1283,2040039),(1284,8412616123095850721344),(1285,1135037963283595468),(1286,1387155418165714980),(1287,11474298200596664598550),(1288,1108010315185176726),(1289,1785067471473744751977227037753366),(1290,102762421323925919114084425),(1291,98966516178965),(1292,106115489980583),(1293,7646755650474334818982092440109076),(1294,15973843025),(1295,1135037963283333292),(1296,8412616116498780954676),(1297,8412616117598292582454),(1298,103366375415972),(1299,815244452427899013),(1300,1040433780048076967),(1301,13208332683068834390054),(1302,106115557138606),(1303,58035117846573384064303125),(1304,75566055071195379098968221),(1305,1261083218116280340),(1306,139104060407869),(1307,900805693085909013),(1308,103366375415941),(1309,99517749108884),(1310,105565331554361),(1311,11363577186163293044772),(1312,4685869358222370316319),(1313,92369580646423),(1314,257518127491198470974341283848),(1315,92368641007625),(1316,1139536614974136484),(1317,139101979844796),(1318,2793753),(1319,35062095778624024671862804),(1320,3210116313280453992468),(1321,287229897655069168272557654036),(1322,287229897655069168270275936264),(1323,139104999669917),(1324,995412079304810661),(1325,1040437078246555702),(1326,9224227824150620070042),(1327,1135026966690889852),(1328,954875284611965093),(1329,1031448573777313925),(1330,10330573028834439921669),(1331,792726452276879397),(1332,9224480046622218576019),(1333,1108007568553975958),(1334,103370500061300551664197714),(1335,93998262389909286474366996),(1336,2040009),(1337,121510330089500),(1338,3210116313280453992477),(1339,972895731307806868),(1341,8191196642473344655502),(1342,12618144960200697258015),(1343,9335174023513498091720),(1344,819740899793092629),(1345,12544348967910377070621),(1346,1544783052176261128),(1347,2576121061911433025948414143266824),(1348,1540287703248609299),(1349,2150128559605231334346751075393563),(1350,27808540860936797097721864),(1351,105565935476894),(1352,1121523316177813670),(1353,2109620689267213655184984040980488),(1354,9076770979996205965510),(1355,1108005919353659590),(1356,972895730301067411),(1357,9150553435095270719608),(1358,1108003719927611542),(1359,2393611563733162676467502080507924),(1361,102762421305909871135719444),(1362,6896583826352857004366684597256212),(1363,1026924081684324520),(1364,1135024764445753439),(1365,1107994922022486151),(1366,74960337616136971368841336),(1367,287233222348656069942127542292),(1368,954848892909928583),(1369,103065206253218178899132484),(1370,85837127803408787481796628),(1371,7221164273386064983183097988948036),(1372,309520072470535032056739766294),(1373,6896645719727638112269359454502980),(1374,36573843389496063554945046),(1375,139103724937380),(1376,9076798004892840640662),(1377,534852968530387162199607001220),(1378,869298094457880748),(1379,138552693170293),(1380,139105000005820),(1381,1135023662853726292),(1382,1108012517093875847),(1383,124807187701924),(1384,124806717800596),(1385,15973556400),(1386,1067447680156934276),(1387,3166850113202627131669033295454382120826470417),(1388,986407080079966358),(1389,100063947726902),(1390,1040432131183132807),(1391,1026930674659958889),(1392,1031423832416747653),(1393,9335183005420965167254),(1394,108203214782563847118823462),(1395,1040435979809628310),(1396,114363102265519),(1397,1031430430090764457),(1398,118760746303624),(1399,2924825),(1400,1117002666804453463),(1401,116558702747783),(1402,124825944730198057176080406),(1403,1139529467276443796),(1404,139101174472878),(1405,102763306749625409194074141),(1406,1135011022027219100),(1407,1108016365720871110),(1408,846786653983331405525146026057),(1409,1076469724630818983),(1410,1139536614974202029),(1411,9298185943824139460677),(1412,8412616104406569263134),(1413,8412616117600708796470),(1414,8412670170691841892436),(1415,138546787590209),(1416,16912425025),(1417,12618117933655130808342),(1418,138553766912117),(1419,122060556402895),(1420,125356406153333),(1421,8412616116501197168692),(1422,9298185943824139755625),(1423,287233222348656069942127812628),(1424,2352974934330993490893130210467860),(1425,287228385649131817761157406740),(1426,1071983720276615337),(1427,103366241173637),(1428,262468981064678267941168398340),(1429,990910679707410633),(1430,10367484548974702526484),(1431,27808540860936799379423240),(1432,9335079442970970595496),(1433,9261373529272213880982),(1434,968373436358566035),(1435,1139548157161939118),(1436,11437512784544570728467),(1437,869299739899117598),(1438,10330573044777560039443),(1439,2352987321590326536416801969135636),(1440,1139529467410686085),(1441,139102986404027),(1442,887303695062114436),(1443,1031442526463664276),(1444,9335025395928628043977),(1445,8117540287063797440645),(1446,981897982156210240),(1447,119860593524862),(1448,7932924193449842868350),(1449,3137817),(1450,1031424932129874068),(1451,972894631594852373),(1452,1261083215968518164),(1453,1040442027794571399),(1454,9298127387684947132540),(1455,136354877857879),(1457,299617157098853705930374299656),(1458,107598678076773038438522948),(1459,1139516820879220900),(1460,37480722217145821701881900),(1461,9335043396581295685780),(1462,1071983720075550921),(1463,71637267500358471861739718),(1464,108312969494662),(1465,74357461157846294518423702),(1466,9335165015761937146024),(1467,1026940575633997924),(1468,1040449725718405270),(1469,886400735498763035597200875593),(1470,968378385771700374),(1471,76170185763930494244798588),(1472,963883583378350231),(1473,1139516820879220905),(1474,75564874335441879278198931),(1475,886400735498763035597402202185),(1476,8043748802220925706372),(1477,1108012517094252719),(1478,981902380337037398),(1479,869298094457880751),(1480,4219251282054889266484086431613062),(1481,614085362838499057492575682680),(1482,7969961829224622252167),(1483,981897982156111924),(1484,812120101569158100485777981445),(1485,9335183041156771053688),(1486,106115489988671),(1487,8523368657784785150088),(1488,1117012568382709880),(1489,68916741670855888258367620),(1490,84629271881454479596486664),(1491,139102986346669),(1492,8412562074958963245224),(1493,4990044759108665685488665401540742),(1494,564566552341255224669725327508),(1495,609133602681357536392912289938),(1496,122060556378313),(1497,8412697195593711812805),(1498,12953534641),(1499,2941239),(1500,126034796735813694035361812),(1501,1932075027944079368),(1502,1896046230925115400),(1503,2352987321590326536416801969135645),(1504,9335115477817450897565),(1505,120960776274015),(1506,126034796825896133218549828),(1507,959376134184804486),(1508,815248301188522150),(1509,7969930301278451204229),(1510,972891882211819653),(1511,103367511432038939215151123),(1512,15237289858851003482134),(1513,7969952822025031950483),(1514,8191327264457543311495),(1515,8523395679932774531204),(1516,963857187447693335),(1517,12544348968460132958237),(1518,2089338279360887753966861708214294),(1519,1067478469435760772),(1520,2454463750953809558998670974902292),(1521,99139259408901681300668424),(1522,1765480330611507246),(1523,981897982155661433),(1524,9076653868811560542377),(1525,1040440377856041110),(1526,564567156693471053444235296900),(1527,11275313273),(1528,981901280825409620),(1529,11275280449),(1530,16644374593),(1531,139104999956668),(1532,139105000005852),(1533,9298185948227555426476),(1534,812120101569158107083049582600),(1535,125908041703600),(1536,16711876819),(1537,4990042280206309504225034221305990),(1538,1035937876733272169),(1539,8412530547011919970436),(1540,125909249466541),(1541,12953387036),(1542,129757876101284),(1543,9076770979996407218326),(1544,103366958029716727928627222),(1545,74357424264358147099312296),(1546,19275996696640531701773557191911440404),(1547,19608344260406572436277187413438677014),(1548,139104932896988),(1549,10810269458237556883522),(1550,103669742931986839857840166),(1551,1031427681311695017),(1552,2576153250166027710283027342082068),(1553,19275915564526236647572706930163220500),(1554,1031445275242807497),(1555,172883549119465926336102613196005376983093),(1556,2040021),(1557,12214804599),(1558,129756332302505),(1559,21103888044648668034536139977004335124),(1560,2576158208575276859684587399536660),(1561,139104060350652),(1562,15839338672),(1563,1067469673342738564),(1564,76473671809139382561579140),(1565,990910679573217413),(1566,27808540860936799379439636),(1567,119860794826887),(1568,127005338443912),(1569,8117540287063193264261),(1570,10330573028834440093718),(1571,1139541011276013700),(1572,1040435979809603750),(1573,990910679572709523),(1574,10330573038180490199057),(1575,93091900089111838659616788),(1576,122060556394697),(1577,130875555151805764021444661),(1578,72241804197143180798927044),(1579,1139528917520589001),(1580,1031445275377049801),(1581,117659958976631),(1582,93091568025198314727579668),(1583,887308094182588581),(1584,1031427680908943508),(1586,299616552193149982703568019476),(1587,1040457421293019305),(1588,8449599696438547783828),(1589,8781690619463803961513),(1590,13872496543862660726837),(1591,76473782453540939986329746),(1592,93090424349583742737989661),(1593,56830784658964547859598668365763633174),(1594,8523368657784919343254),(1595,124825059259460919809736759),(1597,1139548159443738781),(1598,299617157098853705930374299668),(1599,106114214838436),(1600,8449581680390569533588),(1601,255046176938117856474140295190),(1602,9076667379610442653865),(1603,136353804632183),(1604,881448370657337264749968695332),(1605,1107989974220185766),(1606,792728653515522181),(1607,139102986404013),(1608,93998336402091954316001318),(1609,116010624778388),(1610,16980222128),(1611,999917878961823879),(1612,999917878961578119),(1613,1040451924943102153),(1614,93696436884972440863948831),(1615,103367511418528140333039647),(1616,1022438075987951764),(1617,10330573045877071667208),(1618,8486529194685113376822),(1619,8707899145068238733486),(1620,130855843766437),(1621,16711139382),(1622,136905774579814),(1623,28413003779760659070640148),(1624,28413003779760659070640157),(1625,139104194502857),(1626,262470492037476332790507159556),(1627,999917878961954963),(1628,139103590547632),(1629,139103590490288),(1630,96768366002309),(1631,139104060407987),(1632,64080447956958928911925320),(1633,136353669652553),(1634,15436030071),(1635,569488991914637386073833357332),(1636,954848888547090453),(1637,116558701961237),(1639,12618104422856248696854),(1640,549710667369995835210221011076),(1641,292182262275129505535263760404),(1642,864795044384989340),(1643,1040455773166313607),(1644,17614096571487847391846150224063021060),(1645,1396163717401862197),(1646,110514207752328),(1647,963883583378350217),(1648,15975276715387482439688),(1649,886400735498763035596462563379),(1650,767561211847313592031891472406),(1651,15827702762799886475286),(1652,11400484185109594087446),(1653,84632223855962157734101012),(1654,8707894651362471149736),(1655,846786653651262990050518294547),(1656,896324638145159302),(1658,756671264831758421),(1659,12953387038),(1660,76472380379407893694480530),(1661,9335079442971306139816),(1662,12886278265),(1663,106114147065877),(1664,1135012667737448512),(1665,125357278396444),(1666,8449424029661579591814),(1667,2150183033198975158103979327676420),(1668,93091014645394101443600404),(1669,106114147082263),(1670,118760746303684),(1671,8296198800915111092123698521874455),(1672,138004548853956),(1673,9076838540037124972679),(1674,9076667379610442629270),(1675,138551351042169),(1676,569517707961677439213285941417),(1679,1135026966892191868),(1680,119860794826878),(1681,1035947774888738918),(1683,105557411479580),(1684,106114952101918),(1686,106114952372245),(1687,125909249401001),(1688,12953042972),(1690,12953042974),(1691,819754093932625941),(1692,810734800049782805),(1693,122060556402769),(1694,139100368904340),(1695,107598678058758090038738980),(1696,788222854529351815),(1697,1026919677798555669),(1698,1040457421158785193),(1699,10330573045877071667220),(1700,12483698857),(1701,84628054391824972574351389),(1702,299616552193149982702762713108),(1703,1031427681043259561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337210dcd2d10b1 0x217c56989dd1606 0x11cc02b80630692 0x1b544bb824b021e) (w 0x3a4490875b0ea6 0x61c3e4817f1002 0x216416a88570436 0x188422a8097005e)) (q (w 0xbe67a84b10c6e 0x1d8a04bc69f10dd 0xd4466c421b8636 0x2cc05e86b6844f) (w 0x11cc1a789f28483 0x6c351802e8ec7 0x285c0bc8d38805f 0x1e6c63648f184ce))) (q (q (w 0x29e623989bd92ee 0x18dc310845511e2 0x6c28f802f0962 0x309c68789f291e3) (w 0x12c431b8621056e 0xfcc1ee846b005e 0xce400d851b0a2a 0x1e6c4bb87a30daa)) (q (w 0x18dc63687991256 0x6ec478802f0962 0x115431b84b1005e 0x115405f8a7891e3) (w 0xbc25886370c42 0x2fe42d88d1094f3 0x1a8c68b8aa51543 0x224415b8cea9607)))) (q (q (q (w 0x12c424783790692 0x202a5b0c4550c6e 0xadc074817f19d6 0x123c1bc834916c2) (w 0x2d8622a86370962 0x5ea4dec9bd1605 0x2c0e15b8abd01d2 0x2af44958d07091d)) (q (w 0x13bc63682b70f32 0xd441a789bd1606 0x12c431b8455074e 0x11ac1a484ed005e) (w 0x7724dec01b07e6 0x2af2581ccbd0366 0x24ac5b04abd856e 0x31b43d187990daa))) (q (q (w 0x11ac01784b10c6e 0x6c35189bd157a 0x6e53c88f1005e 0x6ea478cbeb1131) (w 0x12c431b84550036 0x2e0c489401b805e 0xbe351869f1136 0x5fc40a851f05a9)) (q (w 0x6ee00d86a31136 0x21340dd802f1105 0x6c48b801b10d2 0x6c3518916805f) (w 0xb5605f802e8377 0x26f60bf8d4d1029 0x2bec27a82dd0e91 0x6ec4de889a8e93))))) (q (q (q (q (w 0x1884258802f05aa 0x3e445f401b8036 0x25cc515402f81fe 0x2e43fb41bb8eca) (w 0x25ce503890c85ab 0x1fea4decaab0b19 0x2e43ee4a798172 0x2d866428a2c957b)) (q (w 0x25fa1f9c3f30d91 0x25fe279835500f2 0x2d82558c09b1561 0x337c0f14b6184b2) (w 0x20b404d829c984f 0x289c0ee81e10446 0x289e0df81a516aa 0x27ba5aac3a507a1))) (q (q (w 0x23fc46a8d4f144e 0x6845244a279236 0x31e6036812a98c7 0x9e40c980af1375) (w 0x17442c44c8584ee 0x4f609e8472999b 0x1cb466cc0570775 0x11cc526893a99d7)) (q (w 0x30744114a4d88aa 0x33ce29687a6983b 0x6ea67ac3550d91 0x3104484858f14ce) (w 0x1e9a533c23b08aa 0x341e347866d0b6e 0x8ec687c5d30bc9 0x294a688c9ef0d0a)))) (q (q (q (w 0x258c50a4d1b85aa 0x12c45f496388aa 0x1b4c3ac89f29a3b 0x3496384870d12ee) (w 0x7d2695c5bf03e9 0x100c1b94d339492 0x35461f1852e9a73 0x27bc60f8acf1a65)) (q (w 0x34ce0f081e50442 0x35026a9c38114a1 0xd41a081f5105a 0x9dc2b78a4904ba) (w 0x69460f827f159e 0x307e61b856c9493 0x2aea6a0c05503a5 0x2ade3158ab71372))) (q (q (w 0x78255dc1a51a65 0x18ac60a41e1836a 0xed42e28a1c982b 0xa3250ec381170e) (w 0x1b4c0884d338e12 0x1d6a6aac2af01de 0x1b545194ce199c2 0x35240c9874f03ca)) (q (w 0xb9c611810b08e6 0x18344e98c851502 0x18ac22a865f0c0e 0xe042a18641069e) (w 0x2932085ca071102 0x1faa519c0b9055e 0x355e05780b91a7a 0x321451982ef1121)))))) (q (q (q (q (q (w 0x1ada642c62b08aa 0xe241ee892f04ae 0x294c26b851b0d96 0xabc657893b14a2) (w 0xe26077864508aa 0xd5c1c486611121 0x274c3f58c8506aa 0x197c303860d11b2)) (q (w 0x233c2a1862b0cca 0x1fc21c4cd57140e 0x135e05780b91a7a 0x69413d860d0cbd) (w 0x15b401a8c368cc3 0x183413d8c378ade 0x6740fa4c858c12 0x356613c827f04b6))) (q (q (w 0x1adc6aa870d1671 0xb344cf4d5b855e 0x231c49687649abb 0x782496c85f10ce) (w 0x163c0dd81e18326 0x2acc23641bb88aa 0x15ac0d38d389567 0x306432f86091252)) (q (w 0x34e62a5867512b2 0x11b631588b508d9 0x1e9c45ac5d315a5 0x19b42db8d4903ea) (w 0x275c345868f0cde 0x1c341444d5f8896 0x29d46aa8d5b008e 0xd5c23583dd0d92)))) (q (q (q (w 0x11ae07784b306aa 0x32ba364c179102d 0x11c1444d558966 0x35860d383729ab7) (w 0x183c2b5856d07fa 0x2a444634d638d0e 0xa2441181b506f2 0x1d3c3a2870f1256)) (q (w 0x1a8444f428981de 0x3596350891c9523 0x359444f4d678036 0x13d43fb81851ad3) (w 0x147c6104d6b8036 0x259c6b7c0e91adb 0x1a8444f818505aa 0x6c6b5891d0c4e))) (q (q (w 0x3740248a669ad7 0x2b8c47f88d503ea 0xa4c45f8d5f0cde 0x280c4ff82f913a6) (w 0x193c66649ff974e 0x308c4dd89090a82 0x64c0d288ff069e 0x27bc6a481bf03ba)) (q (w 0x26ee00d845505ce 0x1a2c06b809b15c5 0x299e12c8359164e 0x374074898f102d) (w 0x18ac0d288fe9847 0xb9c6a489bb03ba 0x26ee00d89ef037e 0x43c2a187ad0d99))))) (q (q (q (q (w 0x64c02b85ab1212 0x7740f18c350ba2 0x289c46a862b15a6 0x35240df8c231376) (w 0xb5453382e713de 0x246c2348ba713fe 0x150c34647ad8036 0x1d2c48486890ee6)) (q (w 0x26c238804315c6 0x64c0ce80d70c56 0xd645128b2711fe 0xb5412c84691a9e) (w 0x26ee21e8d108d1b 0x13f428487a70d1a 0x246c3d684ed0a16 0x6c22a88871ad6))) (q (q (w 0x32aa3d6c9d50d1b 0x148c55749ff8d42 0x2a04513c7e509ea 0x27fc4398627030a) (w 0x1eb44408a7110f2 0x197a3d6c68d140e 0x21fc4ffc1a5190a 0x222453888790216)) (q (w 0x11a434687ad13aa 0x19ec5e2410b8966 0x28742d58ab28d1b 0x1d143bc834f0a86) (w 0x115450a874b0e5a 0x299e28f891c8f5b 0x191416a80ef153e 0x6143fb84f50c4e)))) (q (q (q (w 0x359c44f89670966 0x2932559c01b0216 0x1fdc17c8ab7015e 0x1154315834f1466) (w 0x2fe255bc2af0036 0xac1b9860f0a12 0x69455d87611252 0x11a446a8ab711fe)) (q (w 0x11aa55bc01b1236 0x32c451984ef0a36 0x432281790fee 0xc1c31582af0502) (w 0x2aec0bc8d1a9577 0x18ac15780ef08aa 0xbe42858d5e9577 0x1a5c0794bc59236))) (q (q (w 0x13bc279835708d6 0x11543158d1b1466 0x3bc14080010c8a 0x24bc6588a75082e) (w 0xb5449d86cb1256 0x30d2079c7f7055e 0x29242d882e71a92 0x2adc5e280f311fe)) (q (w 0x3ce259801b1236 0x1b2c4958a671241 0x2ade2598063021e 0x357c48e84ed1ad9) (w 0x18ac0c282d50966 0x32c61778a4911fe 0x16408d80871969 0x43c0b1816700ba))))))) (q (q (q (q (q (q (w 0x13bc27986d50dce 0x147c4908c210eb6 0xa0400086450626 0x23520b1c0ef0966) (w 0xb543eb8ab71962 0x259c0c2818701de 0x2acc48d80f3113e 0x3ce00d810b0c8a)) (q (w 0x30da559c23b15a5 0x6ea55bcc61159e 0xe044808b0719b2 0x235c3b287570e5a) (w 0x30dc3304cb588aa 0x182465a8661834a 0x29c432f84b301de 0x281c23486a11216))) (q (q (w 0x150c33d855a99b3 0x189c4818733142a 0x25dc491866111b2 0x29c446c87650ea6) (w 0x32b4256891f01de 0x11a432f86650c12 0x1a343a9466188aa 0x1a3666c86608cf7)) (q (w 0x1d940dd8ceb0ead 0x115451987f30702 0xe24077834f0c56 0x12b450382810002) (w 0x197c303866513a6 0x1fc415788848713 0x274c1c488cd11f2 0xe2632f8607140e)))) (q (q (q (w 0xe22235c51508d5 0x197c304895314e2 0xe2608580f30d1a 0x147c346c17f1025) (w 0x1fcc27a80b91842 0x242c44c80ef030a 0x208c33d8cb4910b 0xe042a187ad01de)) (q (w 0x1154315834f110a 0x2ae43f847ad8c8a 0x23e4313818501de 0x1eb63d68901112e) (w 0x1e3c572828314a5 0x30843a286930ef2 0x1fac27a80b908e2 0x150c0c286270cd2))) (q (q (w 0x224446b88cd01de 0x29c44ff87ad119e 0x281c322845508d2 0x42c3308665095a) (w 0x3572085c38901e6 0x19944cb86618a72 0x3ce07983890216 0x204c28f83130281)) (q (w 0x3bc0c2817f0fe6 0x191446788f91132 0x5060d285a68217 0xe2600d89d510d9) (w 0x219c49680570375 0x2884432885f08aa 0x2a0c0c287e28377 0x1d943c7c75312ee))))) (q (q (q (q (w 0x215c0778a0710ce 0x199442f84ad0712 0x1154350885914e2 0x21bc438801b10da) (w 0x19ec3b2438981e6 0x6ea33dc54312c6 0x12b45388d3901de 0x215c2348a070cca)) (q (w 0x6ee00d886d13aa 0x1eb60fa8a291999 0xa32442c60f0cde 0x1d5c387877f19c6) (w 0x1d5e32287650eb6 0x3ce07981bb0711 0x6ee2f483c90ad5 0xe2627e8509172d))) (q (q (w 0x163c3a989771081 0x12bc31784550eca 0x15821e4c543069e 0x248c39b847304d2) (w 0x309a134c62f12ee 0x97c49c84251a92 0x21060e389cb17d6 0xe92496c05b0225)) (q (w 0x24e61e983d7083a 0x18f428d8387182d 0x69c1b3857292a7 0x285628d822692c7) (w 0x24ac369874d13e5 0x249c4f9c6fb0e06 0x20ac36681129443 0x1dea541c0210032)))) (q (q (q (w 0x3bc5104ab98e6e 0x309e304856e9443 0x6d40e38a2b1211 0x9ac37e8110996b) (w 0x338e555834299b3 0x1d9a4dbc9b718e1 0x2832675c0f901fe 0x34944f9828f03c2)) (q (w 0xaac05f88bd0c5e 0x154c23941e184a2 0x3446350891a8aa7 0x111c1b94d398036) (w 0x227c69c891c9abb 0x26dc57d4d398036 0x27026b3c2510552 0x2fac48449c18c5e))) (q (q (w 0x2fae24783790702 0x13d46b5c1850fed 0x35c627a8a529adb 0x1f5c27a806314a9) (w 0x3a40c281870fee 0x6c22a817f102e 0x35ce07980bf0c5e 0x247433487491ad5)) (q (w 0x30d42d5862f08aa 0x110c2f44d758496 0x35cc6ba88d49aef 0x3cc69c801b1236) (w 0x18bc22a8a529a73 0x246a6b9c0e9017e 0x12cc69c4d759aca 0x333a6bcc9d51a73)))))) (q (q (q (q (q (w 0x252c28f870d0eb2 0x21cc40280ef0626 0x99c31e8a3d0d42 0x2c8e16c8b229af7) (w 0x249c4e0834f13e5 0x191405f862f08aa 0x222a4e0c0ef04a2 0x1a843fd4d7d8d42)) (q (w 0x11546bc8d7d1ace 0x21ca6b3c17901e6 0x1d3c36a88291af2 0x5e46b387e715f6) (w 0x206a6b3c0f308aa 0x35ec451888b1646 0x18bc05f8d671af2 0x3bc5294b2381e6))) (q (q (w 0x16ac60a4d6789ea 0x31c250ec543143a 0x4443fc86cd135e 0x222412880ef02f2) (w 0x305605f82b313aa 0x275444482510fbd 0x3a408886cb125e 0xacc05f8c151032)) (q (w 0x34e40798b231142 0x190432288808fbf 0x2fc3178a209647 0xc1618289349443) (w 0x1c1260ac6651a71 0x1d2423a83370b56 0x1d3c36084f505ba 0x11cc3a587730e5a)))) (q (q (q (w 0x1fca19bc62f069e 0x281c3f94475830a 0x2fc22a8669066e 0x287219bc9730496) (w 0x1de40c283370c82 0x11cc3a5872d0e8a 0x2fc3178455069e 0x1c1665e81b2866f)) (q (w 0x3cc69c83370fbd 0x249c4ea8878866f 0x2bec16e874f0d82 0x29c422a81850fd6) (w 0xcdc0798d390fbe 0x5ee189817a866f 0x18bc4408185144d 0x2e7466d4a1d817e))) (q (q (w 0x2704513cd2505a2 0x92c50e80ef0556 0x18f407980bf0c5e 0x5ec66d4a1d8002) (w 0x28720bdcd2505ba 0x34e43ef89d5140e 0x29c44664a1d866e 0xaac5138a20973b)) (q (w 0x289e05f862f01de 0x28826bcca7110f1 0x35e407782ab02f6 0x18f450e89d50002) (w 0xcdc69c87df0c5e 0x354a0bdc0f3017e 0x281c655890d0556 0x29c446c4337817e))))) (q (q (q (q (w 0x3cc0bd8337143b 0x29f44b0417b9a72 0x235c1948a071216 0xcde3a2892b14e2) (w 0xaac0c989f3147d 0x2224613825101de 0x2c1c1a789d50cbe 0x235c19b84730692)) (q (w 0x1f7c317845514e2 0x18f40bd88c11a72 0x5ec48f80f3017e 0x5ec2568c1482f7) (w 0x11cc67a847082f7 0x18bc4d7897718e2 0x125401084f8866f 0x31c4137847308e2))) (q (q (w 0x1c344d789770eb2 0x18bc22a828d0e12 0xedc490426f84a2 0x1d4c0208112876f) (w 0x2422020c0ed0d9a 0x12543b2837918ce 0xc1c19b8d3289f3 0x94422a851b0a2a)) (q (w 0x14243d343378552 0xaa405547df89fa 0x24ac5f540ab84a2 0x11541a784730e8a) (w 0x16e40fa4b07934a 0x9ba60ac68f17d7 0xaa43228515060e 0x2fe4307892884df)))) (q (q (q (w 0x3142b18c7099eb 0x18bc276850b0fee 0x34ce11c89a68ac7 0x334a65cc24b1971) (w 0x247469cc63d0a3e 0x2fc0bc8d7b902e 0x35f600d80f30566 0xc0c23b82370659)) (q (w 0x26bc38b8d09124a 0x2fc31786cd0da6 0x25a211bc2d70566 0x8dc088811700ba) (w 0x11544bf83dd0e62 0xb5c15980bf0c5e 0x1f5a23bc5150a36 0x1fdc45e847702fa))) (q (q (w 0x193c0e382a688ef 0x234c03186b2924b 0xb5c15980bf069e 0x8dc02e8a648d67) (w 0xacc1ee873112d2 0x18bc05f82d712fe 0x13c153423788aa 0xb0c27581730c16)) (q (w 0x19b434582fd04be 0x24942d4404f8642 0x32cc64a8cbf0476 0x149c02747318b6e) (w 0x275c19087310f4e 0xc0c196404f8896 0x45c6848149011e 0x1c6436a86c10dbe)))))))) (q (q (q (q (q (q (q (w 0x11c4061874f0d6a 0xb5c15980bf0c5e 0x13c2078236811f 0x235404784ed09de) (w 0x3b40be87d70d66 0x11dc49f80dd01c6 0x99c22a89a5123a 0xca405f88bd02f6)) (q (w 0x35f43fb80f30566 0x2fc00d8d7b0036 0x7d2027c0f30566 0xa9c30b825f199a) (w 0x221a061c64f0642 0xd6a027c01b009e 0x24ac541871b09f2 0x1b2c13587351056))) (q (q (w 0x4444f984f30d9a 0x22f431784551a36 0xb5c47f82b3017e 0x111c41a43038fee) (w 0x22ac550866d087a 0x99c1adcbf919ea 0x5ec27cc8ff0652 0x6c079804f1afa)) (q (w 0x48c35886d68e33 0x45c0a48147002a 0x94c3a786d50dbe 0x1c64276856308e2) (w 0x145418180e301da 0x22f431784550a36 0xb5c02782b3017e 0x5646be87f701e6)))) (q (q (q (w 0x221c0bd891d134a 0x7f449b40158036 0x45c13581490032 0x1d3c36a86c10dbe) (w 0x3b427c84ed08e2 0x269400a893f01c6 0x22f40bd862f08aa 0xb5c02782b3017e)) (q (w 0x6c6be87f701e6 0x3cc15980bf1af6 0x2fc65740158036 0x1bf441440198566) (w 0x13e12882b318e2 0x3bc32283050d91 0x54091c04f0fee 0x30d200ac0f30036))) (q (q (w 0xc0e34782538666 0x9c4300855d0b56 0xc540a186f7032a 0x21c0b38161061e) (w 0x1adc35a88d507ba 0x43c02c805d00c6 0x1b9c36080991246 0x13bc3ad87530daa)) (q (w 0x18f46108ccf09e6 0x2fc45e862f08aa 0x1f5c0c287f701e6 0x205c53380e9030e) (w 0x5ec00a889f02fe 0x21e00d891d0036 0x16402e80630e39 0x2644bb810f08e6))))) (q (q (q (q (w 0x13cc3ad87530daa 0x115431e8c21199e 0x16607480bf0c5e 0x22f40798087123a) (w 0x61c3eb81850fee 0x227c0bf881714ce 0x2472043c01b002a 0x21c04cc4ed1842)) (q (w 0x5fc40b80e914ce 0x227c07980bf0c5e 0x249a043c01b002a 0xc444d786f705b6) (w 0x24d436684f7061a 0x6143fb8c4509e6 0x22f40bf88171ae6 0x2b120a1c2ab01de))) (q (q (w 0x1a3c0b0c24b0b72 0x1b341f98bb8832b 0x9ba186c11114a6 0xc46077826f866e) (w 0x3ca090c12102d1 0x13b42b84169817e 0x11cc23883491446 0xcde31789af12ee)) (q (w 0xfce031817d0f95 0x38c24682270776 0x1b3439580410222 0x27540008803066e) (w 0x18f40bd808708aa 0x145428d851f02d2 0xc4407982b3074e 0x5a431e867501e6)))) (q (q (q (w 0x12360bd80871162 0xcdc36683f3022d 0xe9c22a89d51006 0xacc69c80190566) (w 0x21c0bd80f3091a 0x27546bc433782d2 0xfcc188801887e7 0x18f433a80f3066e)) (q (w 0x5ec04388b102d2 0x25dc491846c82d3 0x1d941e487530cce 0x150c1a7864108aa) (w 0x9a4333846c82f7 0x21a134c9771246 0x1fea188c1691956 0x5e43fd4337818a))) (q (q (w 0x1914182881b009e 0x3cc0b4831101de 0x150c1a7826882d3 0xbd628882f484d3) (w 0xaac07780bf127d 0x13b4629875a8623 0x18bc22a8a9f0926 0x202a1e4c645017e)) (q (w 0x147c33284d502fe 0xaac05f8d5308db 0x276432f448d81e6 0x270427682d109f3) (w 0x12345388891163e 0xc4415580bf0c5e 0xa0400080f30c8a 0x289c1688d32891b)))))) (q (q (q (q (q (w 0x2c7c0bd89c109da 0x191405f862f143a 0x407982ab01de 0x5ee24688a30502) (w 0x5fc409851f1219 0x1914188817b1132 0x200a0bdca0701e6 0x306443f431193aa)) (q (w 0x25dc23884ed13aa 0x18f41c0848f0ea6 0x9a405f862f08aa 0x18f41c0848f0ea6) (w 0x5fc188426988aa 0x5ec1f982690a3e 0x2754439426981e6 0x2202134c17b04d2))) (q (q (w 0x32aa188ca0713aa 0x5ee0bd831104d2 0x181c5648b751071 0xbbc29c8b3084d3) (w 0x158e04d82a2891b 0x3384490466783a2 0xa2e379828a8d93 0x33da379cce10ec9)) (q (w 0xce411347198a3e 0x3bc38c83c8844f 0x192c303817b1076 0xc4c1db43398cbe) (w 0x34e43ff43c98a3e 0xce436e88388e37 0xce60bd865f0c0e 0x1b7614f8a191825)))) (q (q (q (w 0x20f40bd833910a9 0x19045bd417b82f6 0x138631784e08673 0x205428f831313d1) (w 0x245c44180ef02fe 0x226c32f86310c96 0x5ee0bd85a10b3a 0x1a2a38ec5cf01b5)) (q (w 0xbd4398cb4d0cda 0x28342ab847285eb 0x1d6c3a986c112ee 0x18bc22a80ef1242) (w 0x135443c4803817e 0x22c637e81129053 0x6ea490c2f10365 0x42a0ddc5b10496))) (q (q (w 0x32b4440866509aa 0x152c32f864b0c8e 0x200c2368a1c8217 0x29c442f446d8b2a) (w 0x1994414846d0cc2 0x18c40bd810b0b2a 0x219a085c65f0c96 0x5fc4ff88131482)) (q (w 0x220447c8a711096 0x192c3238469195a 0xa3c2bb8a5088db 0x3bc12882ab1a4a) (w 0x29fa26ac0bf0c5e 0x21fc0ddc6650376 0x182423484d51076 0x11b432580010c62))))) (q (q (q (q (w 0x11b60bd865f0216 0x212441c82ef1591 0x198443244d58c0e 0x11a426a81bb0cca) (w 0x42c23681bb8c12 0x265c42c410b8cbe 0x1654538889088db 0x197c323889902f6)) (q (w 0x29c453f44d58216 0x182408584d5112e 0x2342085c4690cbe 0x191e2ca84d594e2) (w 0x1d4c14785771045 0x94415584e10e12 0x1386077864108aa 0x192c44186470376))) (q (q (w 0x226c50389050cbe 0x5ec08585a10b3e 0x5ee2e785e68217 0x19bc3d38ba1176a) (w 0x173c2ef41bb8cda 0xf2607b83c88c8f 0x317c1b982f11495 0x16c42b5856d006e)) (q (w 0x9441e446618a8e 0xd9c0d6856e8793 0x249652583729053 0x9846244937835a) (w 0x10ec2f449698436 0x19b45da835f106a 0x2b4a4bfc56d0ad6 0x27065da89978ba2)))) (q (q (q (w 0x78a4ecc25f1891 0x183c4bf4a0d9312 0x25fe2d88ac907b2 0x15b42b582ef126d) (w 0x19862a385b10cc2 0x15aa49bcc051092 0x24a42d881a7124a 0x289e56f89258a8e)) (q (w 0x16b61b381a70b59 0x2996405897f1021 0x2a0e4218cbb1091 0x2b160a4807915ad) (w 0x2b24276860f13f5 0x50a4fdc5b1131a 0x7820a1c63d121e 0x50c40186c900ae))) (q (q (w 0x21c05f80ef0556 0x6520f0c63d121e 0x259c074851f0132 0x42c0f08099910e) (w 0x214448e80bf0c5e 0x6ec4e94ad78216 0x147c4b341bb831e 0x58c3eb4b1f995e)) (q (w 0x42c487818712ce 0x86c62441638c56 0x2dd612c81c71066 0x6ec3fb82d502c5) (w 0x2dd44438a4911fe 0x21b4428891d0216 0x42c48488d515ae 0x221c4b4882c8377))))))) (q (q (q (q (q (q (w 0x26240f08a0d197a 0x21b448e88511452 0x6ec17882e305de 0x6ee085890911aa) (w 0x17c42f68c91051d 0x1904669896683c3 0x205a2f8c0bf0216 0x17c428f882d82fe)) (q (w 0x20cc10d45f18216 0x2c7c5e282d492d3 0x92c19a8969110e 0x214433a85f110da) (w 0xaac04c45f18216 0x266085862f017e 0x221c0778cb112cd 0x21b4125833512d2))) (q (q (w 0x42c42885f10132 0x42c46a810b123a 0x34e441640998376 0x42c17782f3142e) (w 0x30422f8c10b123a 0x3745338057150a 0x6fc4df896703c6 0x17c415588870436)) (q (w 0xbc40dd88511312 0xbcc50b8af905c6 0x42c04c82ef10da 0x21e44bf887e8133) (w 0x2fc15b893e8377 0x292668585f18c6e 0x3a43e181611869 0x6c401824b0be2)))) (q (q (q (w 0x12403845f18c6e 0x61c42081e3197a 0x233c37a8b0b15af 0x122c2a588030be2) (w 0x17c6125801b0c6e 0x30d40b08caf0375 0x6ee12580bf056e 0x6ec46789251199)) (q (w 0x1d022f8c4690be2 0x1bd60078009001a 0x26342f484fd087a 0x6ec64a88cd0b62) (w 0x292412585f10b26 0x34b465741bb8036 0x30d40b088570562 0x6ec41c885f0496))) (q (q (w 0x33fc0bf871a8377 0x8bc56945f1863a 0x1d7c0ce825b03ea 0x2e43c6827f04f2) (w 0x1c6e1258335015e 0x24fa291c0ef0a45 0x6c31b871b0cb2 0x92c19a89690a46)) (q (w 0x212a0ddc1bb0be2 0x334c59d45f18b26 0xadc05f8803066a 0x92c00d863710e2) (w 0x240c4bf88d88ebf 0xeda3afc75f1493 0xac40778caf0596 0xcd418089691116))))) (q (q (q (q (w 0x215412586370ebe 0x153c39b41bb8376 0x1a4466d89db0e12 0x94407786370d2e) (w 0xb2e310801b08aa 0x6ec696851f1a52 0x1a3c29d85e8876f 0x1c6412587c302c2)) (q (w 0xede0dd851f076e 0x1c9a2a7c17f14c9 0xd5c49782571ab6 0x294418086cb0a9a) (w 0x1c6c19a893b149a 0x3bc0008cf70496 0x18dc22a82810562 0x164c28d851f0c42))) (q (q (w 0x25a419a42578036 0x95c38c824b0f86 0x6ec28f854f076e 0xd5e0bf881084af) (w 0x2e4630871f0f19 0x95c42a43b7815e 0xd54526451b8132 0xa04000891709ee)) (q (w 0x1aa43e08d2d1a6a 0x6ec31086750562 0x23620ddc09904ae 0x92c4458161186a) (w 0x146c04c82570376 0x6ec12b8a488377 0x19bc4cf41bb8132 0x275c2e884ed03ea)))) (q (q (q (w 0x1c6c2258ad314a6 0x115412588d9121a 0xd5631082b101de 0xd544ce89691115) (w 0x292400d859310aa 0x6ee04c82570376 0x164c42189c11095 0x217c4cb886684af)) (q (w 0x164c31b880306ab 0x265c44044f78036 0x6fc581451b9616 0x164c27b851a8a9b) (w 0x13de00d854b0a9a 0x152c28d82cb06a9 0x153427b801b0b26 0x6c2a582571312))) (q (q (w 0x2ed45414257942e 0x217c65d886486ab 0x2c4c3ad86c1124e 0x153443f44f781de) (w 0x1aa665d88788a9f 0x37402b8a851625 0x8ac35489bf03c6 0x153c2d885e1045e)) (q (w 0x219227bca1709ee 0xa0400088fb1442 0x1c6e65d88ce8e33 0x18dc510859f09c1) (w 0xa0400082b10036 0x138465d885e89c3 0x16c42f085d10e36 0x18dc15886910e32)))))) (q (q (q (q (q (w 0x24c65d807089c3 0x26fc0f18cbd0092 0x1aa42f4821b037e 0x13dc270854f0b62) (w 0x138637e826a8127 0x95c1aa89890125 0xb8c17882d115f2 0x1e72049c2ef05e6)) (q (w 0x95e49387030da6 0x26242a688711116 0x21c21aac54b10aa 0xbbc1798a1704ae) (w 0x32ec46c44f785a2 0x293c48b89f28d53 0x188431b82b704d6 0x1c6610d89bf01ba))) (q (q (w 0x21544c486a90a9d 0xb4457c835509ee 0xbcc50b82e305e2 0x2640dd809305de) (w 0x18f40a188028127 0x2b5a04cc90f010e 0x92c04c8887038e 0xe9c24585951212)) (q (w 0x16204cc90f010e 0x259c3fb87d714ce 0x214404c8185030e 0x24c08588bd10da) (w 0xecc1d8897080b3 0x3bc158801b0d92 0x34942cf87368133 0x1a5c3488cdb0e12)))) (q (q (q (w 0x115405f82510132 0x6c2cc86210c7a 0xa0400080ef0562 0x50e2e88af88133) (w 0xbce49281bb8bc2 0x2c6c43389590496 0x16c417943558cea 0xbce125887f1102)) (q (w 0x37407488410d19 0x122c23482f3127e 0x166449b85970c7a 0x13de23483a70036) (w 0x16c42f4853b1319 0x2be42e8868c8a9f 0xd5c2d885e10a9e 0x26427b851f0496))) (q (q (w 0x24dc1aa82b7017e 0x16400d85990b2e 0x16604983a708d2 0xb5204cc3d91769) (w 0x69455b44f7830a 0x13dc0b18d6a8a9f 0x164177854f11fe 0x21440498469074e)) (q (w 0x2dd444341638216 0x23fc2ca890902c6 0x11a442880870a9e 0x1641778093074e) (w 0x2942043c10b121e 0xac41db8a4d0756 0x153c47c8b7510fe 0xbbc1d38469126e))))) (q (q (q (q (w 0x6c2cb85990c42 0x1660498059010e 0x21e02c810b1239 0x24dc2cb8a271219) (w 0x164043801b0b32 0x58e2348093074e 0x168a12bc0bf04ad 0x95c1798719037e)) (q (w 0xbc41718af91312 0xd5405f816305a2 0x1642cc89370b2e 0x21c00d8093074e) (w 0x153c481416388d2 0x166449b816305de 0xe9c02c80870036 0x32ea02cc4690126))) (q (q (w 0x21e44b83d91a92 0x6c31b82cb1005 0xe3c38e4093817e 0x13f42848b4c82c7) (w 0x1a3c2db87308597 0x24c52d81630596 0x6c42c85931132 0x164448810b113e)) (q (w 0x164448883d010e 0x225c4928898810f 0x21c1d385990b2e 0x227c00d883d08d2) (w 0x9aa043c0590216 0x1b0441580938aae 0x2012179c75b0ea6 0xd5606e80e90186)))) (q (q (q (w 0xb0c2db84eb1699 0x183c30a81f50d0e 0xde42898877128e 0xbcc1aa84951626) (w 0x58c22582cb13ae 0x95c4398a5b0c9e 0x164c44c82b7017e 0x20f442c863708aa)) (q (w 0xb44085889f0036 0xd5602c8891010e 0x5ca1d5c24d0bd1 0x10b44028a5301ba) (w 0x13b41658d390852 0x19bc15f82c317f2 0x32ec2258d490bbe 0x227c31084550b62))) (q (q (w 0xadc05f810b00b2 0x21644488355112e 0x164085889f107a 0x2f044554087810e) (w 0x69c1b983fd0806 0x16c42a389290ad6 0x16642cb88971132 0x3172165c83d074e)) (q (w 0x21c4514355855a 0x42c44f801b0596 0x27da043c05908d2 0x75451742cb86be) (w 0x173c0b185e70386 0x8344d98b4d0876 0x5ea1dbc0b90fce 0x16dc2f4417b8876))))))))) (q (q (q (q (q (q (q (q (w 0x5ec5a6844309ef 0x1a36336866f1a92 0x2ce41bb80130005 0xe2c34b8cdd0e4a) (w 0x1e5402b8379082e 0x3bc5d288230082 0x1c3c31b84690562 0x1d14495874f0daa)) (q (w 0x188422a847112ee 0x26c55883e88083 0xa8c5938b4d05ea 0x9641ac864f02c6) (w 0x13b4020887314b6 0x223423483b70d16 0x226434685010a96 0x2244043883d0b26))) (q (q (w 0x42c44f801b0b32 0x1744559404180b2 0x21c02089ef05eb 0x22642cc8891107a) (w 0x42c44f801b0b26 0x10602c88a300b2 0x17a439183cb03bd 0x165c11d88910bc2)) (q (w 0x2b2444c89ef05ce 0x1d842b6860f0a8e 0x225c2d8883d034a 0x16444f801b0082) (w 0x2d3a020c0870216 0x2e2c60a40598b9e 0x21e345860f0cde 0x1782085c5cf09cd)))) (q (q (q (w 0x16dc5a741df8442 0xede2e985de8717 0x15b20efc22b03bd 0x18245648ced0416) (w 0xf2e32f85b10c0e 0x238a273c7b710a1 0x140621885ab06f2 0x19bc346cb8b03e9)) (q (w 0x3b450a46918c1e 0x18f422a8495091e 0x191c1c445a58b4a 0x29821c4c6850a6e) (w 0x183c2b5856d1496 0x1f1a29bc5b11592 0x5e43f086b302fa 0x1d3c36a8d470ffe))) (q (q (w 0x18bc05f84730082 0x20e422a831d069e 0x1aa41e588488d53 0x14fa1e5c85109ce) (w 0x34aa273c4390a5a 0x144434346a98cde 0x183c67646b38b7a 0x27f424946c98d0e)) (q (w 0x1a2c354868e8e33 0x190458046a985f6 0x1c7615f82fc8e37 0x1b2a38fc25118e1) (w 0x142c354472398ee 0x1c960188b448d53 0x326a03ec40b00f9 0x964500440b8992))))) (q (q (q (q (w 0x1cc62618b408e4f 0x2aa3afc6231041 0x188c1aa40ab8c7e 0x1e563278b8a86ab) (w 0x327a3cec33d1651 0x19045c347c188b6 0x208625c8ba49007 0x286a455c4bf1171)) (q (w 0x19140f948b98c5e 0x244625e891083e7 0x1d224b4c4b918c9 0x39c18247498c52) (w 0x25c62598d38860b 0x7821e4c63d0791 0x32ec0b841e18c86 0x27063208c1682e3))) (q (q (w 0x334a49fc4b3127d 0x191401f49f38966 0x27de05b8d4c807f 0x1bca4fec4b31499) (w 0xbe44cc46f3896e 0x200e2ca88029403 0x27da4b8c0b912e1 0xd3c55149f78972)) (q (w 0x197c3048a7e942b 0x11543a38a149437 0x288618e8a508e8f 0x289e17c850b1661) (w 0x35c0f5800b0ccd 0x192c51c82791752 0x13f429f466784b2 0xc8414f4a2f8a4e)))) (q (q (q (w 0x1d1c33381b505ee 0x192c2348849144e 0x1ffc50d884b04b2 0x11a441d8a071a72) (w 0xe04510831d074e 0x21543db8a071096 0x19bc5f546678796 0xbec3a3c68b0d1e)) (q (w 0x26cc33686ee8f6f 0x167c39c4a218d16 0x336c137870f0b42 0x1154128862f0032) (w 0xa0400083070c7a 0x15dc5e8401981de 0x219c49d8a510d96 0x21a442f866301e6))) (q (q (w 0x19d407782af0032 0x28741f98041060e 0x105c235426f8cce 0x28cc53a8d5514a6) (w 0x181c31589d30fd6 0x234432f89ff173a 0x19d407782af14e2 0x4322845508d2)) (q (w 0x287402083070502 0x9be333826f07e6 0xec41f9c59b02d1 0x1d2c49587731046) (w 0x18ac50a813d0e8a 0xabc0778455069e 0x25cc2ca8168827b 0x199c1378041122e)))))) (q (q (q (q (q (w 0x11a450d89028763 0xec61d8826f074e 0xc4220bc063022d 0x1040b4846b8b2a) (w 0x358c11d85e88aef 0xeae22883aa8b3f 0x15dc4ea8a1b10fd 0x220a2bbc3a708d2)) (q (w 0xd6a2bbc57713aa 0xe2632e83891782 0xecc38785eb08e5 0x11543b286f30eb6) (w 0xe2429b45a181de 0x219c432867512b2 0x3cc43282890b42 0x6409e830710d2))) (q (q (w 0x11a433a8577055e 0x1041d3832908aa 0xa2650388668033 0x199c13780190761) (w 0x10409e846a8033 0x28543a5877307e6 0x10422a834f0c56 0x23e41578d52827b)) (q (w 0x2754503813d10fe 0x9bc1d3801913fe 0x277c23480410cce 0x16b423b88fe8033) (w 0x30c06e802f127e 0x247469c881702f2 0x112c4eb82b3134a 0x1040918887038e)))) (q (q (q (w 0x4f600c84b3121e 0x1f5c04784ef046d 0x38c076838702fa 0x11dc179893f091e) (w 0x243c00a88bd08aa 0x1fdc16b8b5f1212 0xacc69c881702f2 0x21b425980410796)) (q (w 0xb0c0b9408f8032 0xbc216842907b2 0x258c2ef8d490f4e 0x16c465d84fd0a12) (w 0xc8404788ff06b6 0xca469c881702f2 0x221c22589d70566 0x12cc1e580410246))) (q (q (w 0x4f448e801910da 0x6443684b30796 0x38e2938cf2811f 0x261c49f80dd0185) (w 0x5e43eb847708a2 0x242436a81c7082e 0x115450a85950e9e 0x12cc02080150566)) (q (w 0x6448e89a5121e 0x5f420b87d6827b 0x13b44a6874f0daa 0x4f447f817906b6) (w 0x21b415983290c5e 0x235425980410796 0x48a047c019011e 0x48e25980410032))))) (q (q (q (q (w 0x104159808f1af5 0x21b409188870966 0x37457a408f8032 0x115450a8b070e8a) (w 0x10945c04123934a 0x4f65928c671082 0x2142091c62b0245 0x2e1406b42378032)) (q (w 0x26fc1ac8b27166e 0x96406e8c2315c6 0x357c36a81f084df 0x2a7c24984ed0eb6) (w 0x7c6047801908aa 0x3a41378321102d 0x8dc5e289d703e2 0x269404784690cea))) (q (q (w 0x64315844b110e 0x8ec65e802e83e3 0x9be4f7898f037e 0x26fc04e82cf166d) (w 0x2c9c55680d715c6 0xc840cc826f06b2 0x205c0bc823713ae 0x247423481f10a3e)) (q (w 0x23c00c888704b2 0x183c58241f18896 0x27bc1ec8ac903ea 0x32ec2d885df044a) (w 0x6422581f111fe 0x9bc59341f1811e 0x147c0218817005e 0x542ca81231212)))) (q (q (q (w 0x6448e8041121e 0x221c428808f04b2 0x5600c81f111aa 0x353c67a89bb0fbd) (w 0x5447f8237034a 0x5600c8887011e 0x5402082af1aa9 0x243c33a8aba805f)) (q (w 0x1041578d39102e 0x10e00c891d002a 0x24bc4f785eb13f5 0x1b34365822512ee) (w 0x32ec2d8893b0bbe 0xc1c04784550896 0x104157891d01de 0x6402188ff002a))) (q (q (w 0x110421c80088087 0x2ce42d289fc811f 0x1b2c497892b0bd6 0xbc07785151276) (w 0xc1c4d288bd121e 0x235448e8041002a 0x15f200cc0190086 0xabc00c402f976e)) (q (w 0x1b2a00ac041002a 0x12cc00a40198d86 0x10e05c87e0802b 0x191460e86011425) (w 0x83c0ab412381de 0x8343478b6b0cde 0x55e28589d305f2 0x147c07b87191939))))))) (q (q (q (q (q (q (w 0x55c02141f18c8a 0x55e1e58015015e 0xf2c00a82930085 0x31320abc4b302ae) (w 0x1654144420d8daa 0x55c43480f31a86 0x5405f8a7110be 0x19d44ac859e846f)) (q (w 0x1aa42a5850b08d2 0x2fc5388237142e 0x5211bc01502ae 0xa2611b8a711aae) (w 0x163a149c0b90fe5 0x64c14984d701de 0x18344e9827b1502 0x2bc32f89d50c0e))) (q (q (w 0x29c423489ff002a 0xa240ab8237140e 0x8de2e0800882af 0x52144c5b71781) (w 0xa4e0ab886d017e 0xa4c00a80af1a79 0x560ab801505aa 0x21220abc5f11091)) (q (w 0xbce42182938b32 0x181c336810b169d 0xe261e08d5c870f 0x542588bf30081) (w 0xf0605f88708763 0x13aa1e5c2b510e1 0xd845a784fd0262 0x163466e81f50c2a)))) (q (q (q (w 0x12542898379128e 0x1da403587cf0926 0x58c06e80f901fe 0x193c0e380c30d22) (w 0x275c258863708aa 0x3e600a83b10896 0x3bc12b832b1269 0x10431b80f91116)) (q (w 0x11ca07cc0150962 0x26bc4bb82d70126 0x3a46a386cd061a 0x27cc28e851708aa) (w 0x21c41e080f91036 0x240c48b88c515be 0x188400d86370cea 0x5425880410796))) (q (q (w 0x240c2c9890c8127 0x21942c9886681f3 0x6c04980f882c7 0x12c402086a3002a) (w 0x1a8c4384093802a 0x16c42858bc0861b 0x20d422586468657 0xd6c27e850906e6)) (q (w 0x30342b581a70656 0x10419484690a8e 0x16c41d880150962 0x3fc3b4432b8126) (w 0xb0c2148a7b02e6 0xc842d4842d07b2 0x275c2ef823b1a92 0x236422589631976))))) (q (q (q (q (w 0x3a452940ff8b62 0x1aa41ad84ed02e7 0x206c46c8cbb0476 0x104194862108aa) (w 0x24342cb80ff0962 0x6c1d880930656 0x12c402082b5002a 0x1fea07fc3c1002a)) (q (w 0x32ec11d86a9009e 0x24342cb88d91116 0x24c195804101fe 0x5400d84b10762) (w 0x5425880410d46 0x542588041061a 0xc844e98188809f 0x112c63c89d70d22))) (q (q (w 0x193c0e38c4915be 0x12c402083290036 0x13c12c83b1002a 0x24e00a801b01f2) (w 0x3fe4f78b4303e9 0x12c402086a30125 0x164c4674093802a 0x165c47c432b8b32)) (q (w 0x294a195c32b119a 0xbd407f435b89da 0x112c07789d706b6 0x188422a8adf1116) (w 0xec400a801b0962 0x2022049c093009e 0xae404942f5801e 0x1a8c00a84b10082)))) (q (q (q (w 0x24e00a84b10082 0xbe430789b3070d 0x1a8c56f8a7913a6 0x104027801b0126) (w 0x6c07c80150962 0x12c402086a3002a 0x337c6354015802a 0x1060f785d11882)) (q (w 0x340078009068d 0x14243078ac91376 0x69467a892909fa 0x561d8804f002a) (w 0x2502027c60f0d15 0x2112049cd4701d2 0x2504088435b802a 0x9ac0cb818a870f))) (q (q (w 0x1a1a1d8c62d1a12 0x118c4d443c18cda 0x17442f343cb8192 0x11ae019848887e7) (w 0x2fc223bc36f14c6 0x278a26bc4fd0a12 0x35424145158a8e 0x14de52181108a3b)) (q (w 0x77465e820f0365 0x13fc28687a68aef 0x88e11181f48b1f 0x18443368b490f4d) (w 0x325421e8b9a8b3f 0x84412189d70d0e 0x71c32780870186 0x193c5d5408793aa)))))) (q (q (q (q (q (w 0x11845d040c3838e 0xd940358c3b07ae 0x92c0b085e88b43 0x151c0d38a628b4b) (w 0x141428587ec8b5b 0xd1c1a188768be3 0x93422883f28c8f 0xb4c1d843f38f6e)) (q (w 0xec61fe837485a7 0x19762db88af1691 0x3542331c4cf18d1 0x12e4578466787be) (w 0x3400783408d23 0x227a1b7c36f06d2 0xeea361c2b70566 0x118451843ef87de))) (q (q (w 0x1f6a379c50f0cda 0xfce031885507e6 0x24f2148c0ef0521 0x33ba07ac6b101ea) (w 0x86c2a2471988ba 0x1ce61ba89808a8b 0xcd42f485b90435 0x13fc23084808f9f)) (q (w 0x1b344d789569083 0x24e05b8d4b0126 0xab408886fd06a9 0x25142f7826c90cb) (w 0x1b2c4d7892b0926 0x15da249c1110d9a 0x2dc24945ef836a 0x169243bc2b701d2)))) (q (q (q (w 0x339c38648af8876 0x3dc66d82ab119f 0x3dc507894a926b 0x2bc63e493b8626) (w 0x250630f8c7c927f 0x1e64387892b18e5 0x251631b865b0f46 0x7860f0857b0cb5)) (q (w 0x23522bdc19d04ed 0x267a4a5c7d700c6 0x163e177858f1a0e 0x25360f581ed064d) (w 0x124c08885f70e0d 0xd1406a84868927 0xdbc0078009001a 0xc4c49a45bd8b7a))) (q (q (w 0x21543ff87e10e0f 0x25663078ac8926b 0x1a22270c4e1022d 0x15dc0ee8cbd1242) (w 0x143e2878c7a9243 0xdba4b9c9b50779 0x261e5fc8aa10cda 0xba4c7c66d17f1)) (q (w 0x180c509828f0bfe 0x27dc40d402f8246 0x184424041238ff6 0x21de28f88769353) (w 0x18f4168817f0ffe 0x86c41d49b58972 0x5fc5da8935066a 0x30cc34585b90cde))))) (q (q (q (q (w 0x61425c87e1136a 0x215441c850510a2 0x23f647e865a926b 0xb8c57c8bb51a1d) (w 0xb0c0a582fc85c7 0x214449a8cfc936b 0x147c1898944926b 0x5fc404494581ee)) (q (w 0x20260068009001e 0xe1a4ddc4b917c1 0x141467d43878a3e 0x2524efccfd126a) (w 0x62411f80650112 0x12043928b4901c6 0x2142032c44b0a0a 0x1945d8472593be))) (q (q (w 0x33f2032c505099e 0x24d4392898d05de 0x1d1a392c8510a0a 0x18dc43b474795f2) (w 0xab44a248778972 0x277e1588944926b 0x7d24f9c43b07a9 0x19bc6318d490ace)) (q (w 0x2b7a4fdc5b10c1e 0x48a4fec0f9132e 0xe2a091c17f030a 0xbbc4cf8c330cda) (w 0x187c4fe812310e2 0x14143a3824b1206 0xe2e21e8ae88247 0x14143a3824b0246)))) (q (q (q (w 0x194c0e180da8247 0x1504132839f0c36 0xdd42ad8007000a 0x9b405784870692) (w 0x1a1c34585ab05a2 0x14141f1866d08c2 0x111c2f2426583de 0x2b4c13288090b6e)) (q (w 0x15dc34342658496 0x2022329c5050cda 0x9941158653192a 0x1e8c3cd86c11246) (w 0x24d415682510ebe 0x14143a3824b0916 0x34a2132c2811632 0xd52329c2b1128a))) (q (q (w 0x9941ab4a0f816e 0x12e458c8653126a 0x1f943578a2084cb 0xd5c4fb87c286af) (w 0x15321abc5050652 0x215a2a6c1eb0496 0x153458c826506ae 0xcaa132c5050e8e)) (q (w 0x1fca020c1eb0082 0x5fc2e888130e0e 0x164c020818515a6 0x2192020c24b0916) (w 0x1a2c3f882d1016e 0x2ddc077866d0a1e 0x92c64a85050082 0x2c6c4cb81628083)))))))) (q (q (q (q (q (q (w 0x32942ba851a86af 0x99432b83570082 0x14143a3824b0a9a 0xcaa020c7250246) (w 0x12e41588945128e 0x202456983430c3e 0x34c5bb86ef001a 0x19b42db822f0196)) (q (w 0x26745c7878d0c0e 0x104177899f1866 0x48c28287470496 0x14143a3838b0e4a) (w 0x24ea020c7250496 0x1c1c3fb41238a3e 0x21b4194818512ce 0x14143a3854d110e))) (q (q (w 0x2dc5904265923a 0x357c18987f705a2 0x14143488967030a 0x247413282ab0652) (w 0x14143a3854d110e 0x99647f886d0c5a 0x1d1c132838b0b1d 0x1414392824b0082)) (q (w 0x99632e8b4e8083 0x21621abc0631945 0x24321c5c2b70572 0x1fec24883f30702) (w 0x206c4fb80e91946 0x1e8c36a85130a4e 0x12e432d87991256 0xd5c3ed43f38c6e)))) (q (q (q (w 0xbf409381831036 0x16e41f984eb0586 0x19b423086870d16 0x1e8c36a88710a0a) (w 0x18dc1c584b90cb6 0x19bc6a48c94824f 0x2d3c1abc5b70d0e 0x141446c8adf024e)) (q (w 0x3a424941279632 0x206c1f9c2d1015e 0x1184517868b0906 0x21c413285050cda) (w 0x133c2258bb10a26 0x141425c838b024e 0x1c0658bec824f 0x1bc41474265826a))) (q (q (w 0xd242ad86010a86 0x2d4058803f090e 0x3bc63e8115015e 0x248c3d186d50e1e) (w 0x196c3cc892b0f36 0x45a05ac61f0c6e 0x121c057827513d6 0x222c39381bf06ea)) (q (w 0x1a1c34585ab016a 0x14141f1866d08c2 0x1fec462823b042e 0x196c3d186d5106e) (w 0x18dc46c84b515be 0x2d3a287c9030c3e 0x228c15c850f192a 0x14145d380ff0476))))) (q (q (q (q (w 0x206c05789688a1f 0x1184517861f0906 0x2d3c48188a313fa 0x143c267844b192a) (w 0x14145d380ff0476 0x1bcc3f34127824e 0xd5440280b70a4e 0x31b43d186c1126a)) (q (w 0x193c4a3450f8c6e 0x22641bc87b70a37 0x29f42c7c4910fce 0x149c40280e910ee) (w 0x1a2c16884b50a26 0x26d427546538cda 0xb4428788730ca6 0x1184343868b0b72))) (q (q (w 0x24ac30f85050cda 0x216425a8c6d0f32 0x18dc44b88910b32 0x143c1ab8b4c8a1f) (w 0xfcc402450f8a0a 0x1184517868b0906 0x2d321f9c5050cda 0x12e41c583f30cba)) (q (w 0x133c2258bb10a26 0xfce28288590a1e 0x15c0248a8711e1 0x9d43ae81db009a) (w 0xdd424380af0196 0x277c4398727037e 0x22442cc861f01d2 0xac405a450f912e)))) (q (q (q (w 0xc840cc875c816b 0x4bc05a88730e4e 0x143c402852709d6 0x1184343868b0b56) (w 0x1f9c44683e30cda 0x3fc11d8217106e 0x22442cc8505174e 0x32545a640b5912e)) (q (w 0x3fc11d84b9016a 0x2d628283f3174e 0x2d345178c790311 0x112c5698c950456) (w 0x3fc11d80b5099e 0x1a8c1f98837174e 0x1f6a05ac505024e 0x328c3fd80630306))) (q (q (w 0x196c3d186d513ee 0x2dc20b41278c6e 0x5f43fd87db025f 0x1b54093881b02f2) (w 0x2b7c438865b0f46 0xe2c58c863711b2 0x8ec57441278972 0x2e9c21e819981fe)) (q (w 0x622093c505024e 0x9344d382fb85f6 0x139c2148ad30476 0x49c1f9c4cf1762) (w 0x30ec39c41278a0a 0x163c439450f8a0a 0x24d453e89f701d2 0x31b43cc892b0a3e)))))) (q (q (q (q (w 0x1f322c7c637096a 0x349c0be80b7082e 0x1e8c36a858f100a 0x141442c838b18da) (w 0x12d430f81270c6e 0x12d644b88910b32 0x12d40cccba70331 0x49c351843d0a0a)) (q (w 0x141405a83f3016a 0x14bc2998792816b 0xd5c07141278916 0x221a1abc505024e) (w 0xe0463b89090a36 0x328c24b86cb06f2 0x1edc0c187d700c6 0xc2c07480930fee))) (q (q (w 0xbf21f9c2b30a3e 0x1a1c34582c30b72 0x1414336846109d6 0x111c4538c32896b) (w 0x141425a87a70b6e 0xd5c1f9881702f2 0x235444f850510da 0xd5e348891d134a)) (q (w 0x8ec0938c9501c5 0x2d41ab8ba701fe 0x49e39285050082 0x19b4230826509d5) (w 0x7bc41b8c950f4e 0x14145d380ff0476 0x3bc183893084cb 0x6d40df8887055e)))) (w 0x5bc3eb823300c6 0x1a4446a817d02da 0x12d65d380ff0476 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,810728206269186100),(10,16979255381),(12,84931392511760914035556374),(13,66527433515093),(15,25390246441303524251942918),(17,126033025614159698469126149),(18,792726454290980997),(23,19608222563468536569923854713726746646),(31,846844681869239042722519654407),(32,9335169519363242336343),(33,92369446412309),(34,1697905441788559368),(39,139103456428220),(44,1076487319165960318),(50,344406965712532298566907554339964033491064),(62,130302598054029),(65,389300641935207681905832873525591345864708),(66,38365811920806453636391324482660539411576364630033),(67,626467483461876808017211736184),(69,138555311210682),(71,119860794826885),(73,2393557092557860819272889654304797),(75,1135006070667681844),(76,1139536612759666865),(85,11437553318590417379350),(90,76472970765295191944274007),(97,69823804974946435258982534),(103,8449599696438547423365),(108,116560313417877),(109,130857387475110),(112,10330573028834574237715),(113,1117015316825890936),(121,6235476935654773530676),(122,540425225560827177691266369660657659428868),(124,1035953267077488745),(127,1139531664151920812),(132,117658348609669),(133,1108012517094449353),(144,389329884951174371177438964367626783047694),(145,314463369556566863255616004127),(146,972894631594926228),(147,626472621691938243548062220375),(149,92919873806472),(150,16711868617),(151,84628054328774577791148049),(157,1130525566757953671),(158,8523427204029648134313),(160,1112515014659842217),(161,1139542112867983549),(166,11437553347727475515423),(167,9076798002144061571207),(168,68916741666351189388239046),(169,1139548159443443867),(171,1035953269896061033),(176,9335119960524209971369),(177,8486529193585601749044),(180,51081027056884454653599809),(184,9335020891778640822448),(185,2352987321590400426990181955133460),(186,87415469604880),(189,127007486189744),(192,106113408417808),(197,3434472669205577010997255577311419462680887300),(198,139102651064468),(199,139101979811997),(200,114362968047789),(202,9335043399330544672937),(204,9335043407578156933289),(205,1315106069726666756),(212,99517413433477),(216,1139532214645030940),(221,9335115477815639122096),(222,1324114369768120326),(239,15839125671),(240,20106967032958327989299375140134764566),(244,1783483730447679532),(248,314463369556620906451144327199),(249,113944505517487427246555191),(250,12483674284),(252,3969701444668359264244805556172129060753260593),(262,15975276724735612993553),(269,106115691372716),(273,105015844151468),(275,262470492295739760873408970758),(283,9335119974269313196165),(288,1842018981268070406),(297,129755862540477),(299,4464503925738563887157),(306,344406966016798156809919540098661132517496),(308,1139546508028608564),(309,11363464596172608667668),(311,626472620252912044218952966264),(313,136905774579798),(324,9335092953770993459357),(325,162184811020387),(328,100066162040855),(329,1026913082138239049),(334,104465886920854),(338,7969952817076222886035),(355,9076770979996205965462),(357,1139536614974398665),(358,2056441),(361,549947482372259778042607226537179384807430),(362,1116978477548609557),(369,9335115465172194959549),(377,1026930677478531177),(378,65894058146376852752597022),(381,9334917296341015314576),(385,1139540462862409921),(386,35666558688430239680733215),(388,139104060186781),(390,98964167204916),(392,16710942774),(396,106115691282591),(398,1376313),(399,108203214782563847118823494),(400,105015642783903),(405,1035953272043544681),(411,702630816807034901),(412,108202919607636519910301769),(415,125359158239381),(416,108311694327940),(417,109411205955716),(418,116008275722372),(419,124804368744580),(422,107599010100150317097787465),(426,11363739317949035880468),(427,42041865931704393889692607288873779287),(428,103366375415956),(429,139102449369175),(439,1031444175731146949),(440,1026937276964864197),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(451,2576158200112611627902802262671380),(452,954878033323925636),(453,105565196853305),(463,963883583378350214),(464,1035941177416278150),(465,1035945575462789254),(466,1035945575865442438),(469,15839076497),(472,1026935627428962436),(475,129756332417199),(480,139104060408027),(484,314463369556634417250026561567),(485,1139529467276009619),(492,139103590383803),(493,1031442526463713481),(494,15053020595190753755202),(496,112709740839044),(498,113809252466820),(500,120406322233476),(501,118210990170247),(503,812120101089511231571163136008),(504,37480722203628425615786021),(505,23112760232176085599365281981726113658354979479583),(509,129661279064764051601522700),(511,1139529467276435661),(517,127008291610825),(522,108203214755541699263078479),(523,10330573038180490182673),(525,130568047225458517709733902),(538,126035128835749417312296977),(539,8449581680389965119635),(546,7969916788280344584325),(565,8117540287062857785477),(566,1139547607807819828),(567,12544200349672429617172),(570,126456790040604),(571,8449626720235536687237),(582,9335079441322038698152),(584,12617996333166656798742),(585,232759326963686729115865628692),(587,28413003779752412733161480),(588,103065206037019005284663316),(593,999917878962077846),(596,118211393167510),(602,23112760256684891326912925357567548524592515178561),(611,972894631259308180),(614,129757741613093),(618,16710983752),(619,1139532215988371540),(621,126035128804232467466305562),(624,26598581893041405596696584),(627,990910679170490527),(628,972891332455989384),(635,139102181236912),(636,139104932823228),(640,39382618891470494255621747568169001028),(647,76472970778817538450620616),(650,1040457422299799716),(654,544758907139085341219582263428),(657,106115086606359),(667,84631006190649934113865748),(674,1040437629076996246),(676,15436906723),(678,8412584592957033013417),(679,8449563658843757912233),(680,68627683121560512525266279196591964182),(681,6896306497859711949325325142630420),(687,125908377215112),(689,9076622340864584360083),(691,129756265054383),(696,762647537207484560066054889492),(699,8744783610621226983590),(701,846776247694762153),(703,69822218352266621926539390),(705,69520245214845237038596230),(709,8412688192242479177875),(717,13134604256868827963460),(719,626473529124141192270933729400),(720,614084758375580238029991747704),(721,96768366002213),(722,9334989356135016226985),(723,135802303979684),(724,131407076245678),(726,1040457422299537541),(727,1639378441399271468),(734,5132036482521614609740739795910812),(737,1135037413527748780),(741,1648378493358686254),(742,1648386740299874350),(746,131407076188334),(757,11437508280944943357974),(759,8744783610621226983463),(760,139103052660764),(764,138549740429433),(770,129359564235807841105625138),(803,8523220013704153186436),(814,9335043411976606294217),(816,76473081517828225436754088),(817,1031445275242733716),(819,122609909473438),(821,119860593524904),(825,16711868629),(827,9076798003793396162710),(829,1393954483208468545276599381456186535232176150),(838,9076838540036319666348),(840,136352864346199),(844,129757876101316),(852,139103590269085),(853,1751936540138848260),(854,38386641651953267430907912),(856,1787965337157812228),(857,1139548160047816861),(858,1823994134176776196),(859,1842008532686258180),(860,9924825742699498405954),(861,14499618272979467206722),(862,1032474637598514425730978979908),(863,11400358069474808725516),(864,3547445),(865,136352327213109),(866,107598678076773038304157764),(868,76473265985273359236432040),(871,3449113),(873,3514649),(874,3547417),(876,3416349),(877,1040457422433992870),(878,609136019684333936175377432744),(879,3547421),(881,1108016912255041711),(882,3514655),(883,3547423),(885,3252517),(887,981897982156128310),(888,30830043577577798159613956),(890,981897982156275784),(891,1819512527466643500),(892,3088693),(894,2531609),(895,3121461),(896,13208413752811003355174),(898,68915413338628502156787877),(899,38386641791564856886026269),(903,3547447),(905,7969961830873688367239),(908,103367511432038939214929939),(909,103366958029716727928602697),(910,7084410015749225414812),(911,93090424349583742872231965),(912,139102919516314),(913,84930507212178157044432951),(914,1139547059462144087),(915,959367338091946117),(918,3481929),(919,3514697),(920,139102651064453),(921,1026930674659663941),(922,14610298737421724516418),(923,126035018231867610875183154),(925,80273342496875),(926,92368775725188),(927,1026900988382969956),(928,900800198816596040),(929,954843394345042004),(931,139102986444974),(932,309521886043736398337828888605),(934,3514709),(936,1107986125795221654),(938,15973605552),(939,149741523498464220750431028799845119221782),(940,3514711),(942,864771401797632064),(943,13872496536165005320245),(944,139103590449316),(945,2096708343687157076980366313254206956855244326290415861780),(946,103366958002694580072947734),(947,1134987379439861884),(948,80273342496894),(949,963850593599782998),(951,9076662876011016405140),(952,3449189),(953,3481957),(956,3383655),(958,3449191),(959,3481959),(961,1040453574143418569),(965,819735405523927094),(966,1139531664957284500),(967,849285204261958138761799344180),(968,1035908187637710950),(969,1139531116745236680),(970,127008761110703),(971,2109620692288900960889202582781972),(974,32039670540121858879045636),(975,20106967047813608386982015733418360868),(978,968374537145360519),(979,1117012568181407864),(981,3416445),(982,9076838540036319576233),(986,3383679),(987,139102986289309),(992,12618104421207048380447),(999,9334989356135016226992),(1007,1139547059999326328),(1012,103065390765701509539364920),(1022,36573991003988746660413476),(1025,13208364209366677250121),(1027,8449559153044570308740),(1038,139104932602037),(1039,11437512786193771020319),(1040,10330721664664707694600),(1041,12617969311018801217591),(1042,1031443075413639301),(1043,120960709157065),(1044,1031448572972146821),(1045,1032468592268291441402105470996),(1046,136352394838046),(1047,1022571721747150195846537592854),(1048,124825059259460919407075366),(1049,9334921796642577686697),(1050,981897982156251301),(1056,1139531116745236676),(1063,9076770979996205637767),(1069,118760746287240),(1070,1040455772025577638),(1074,36573252940545723184889876),(1077,1035941177416278183),(1082,7932955736241568268438),(1090,9335183040058936885417),(1095,74357461301979076927676551),(1102,128452648465125391567962180),(1106,609133602681357536394053042308),(1109,36574359943365023043649589),(1111,76472195948001451646050473),(1112,11400484185107513638920),(1113,299617156656059775173943246868),(1114,113812943798447),(1115,1031423831812767891),(1116,933434598162037657476048125972),(1117,963886881912594521),(1119,1116972980930379896),(1121,125358553636981),(1123,8486403092793753395252),(1127,11474271161404432293910),(1129,126033652970117782642851893),(1137,19275996696640531701773554442528407620),(1150,20106967047813607907285596777474359304),(1155,7221260810945623479514783197593604),(1160,126034243319974085320441909),(1162,869298644079460476),(1164,14647106653327127003140),(1168,626473226154712924729873080486),(1169,3416421),(1170,76473081517828225436713129),(1171,1387155418501275701),(1172,139103590695076),(1173,3383639),(1174,84628054328774575710699527),(1175,3383607),(1177,292180447927029763677280714772),(1179,626461740326408911024217202788),(1180,69521204585161854402232454),(1182,65969876167093161339265914265216925700),(1183,368942706067040740585213722646),(1184,299617156656118337362462949396),(1185,292182262238213492792637964305),(1188,93696104730989123407880214),(1189,1117002668415320073),(1190,105015575683230),(1191,7969952822025367224453),(1192,7969952822025367494789),(1193,2576138397908276708162469263695894),(1194,93091568025198314593337373),(1195,1387154319325175837),(1196,139103590703292),(1197,1067469668241670228),(1198,139104798736604),(1199,138551418126366),(1200,138546787123230),(1201,1062975419631083653),(1202,136350113136704),(1203,136347495432222),(1205,11400380605617169432624),(1206,122060556402889),(1207,103669669072943054303297556),(1208,4685864854622809874461),(1209,257518127491198472073852928008),(1210,2548021),(1211,3416405),(1212,11363739315200122454036),(1213,968378385771675798),(1214,8523368657784919367830),(1215,1139536613296578748),(1216,1139529467276443844),(1217,972894631594926281),(1218,139102651064516),(1219,1139536614571811022),(1220,106115355779241),(1221,16711876791),(1222,139103590645948),(1223,139103590645979),(1224,262470492037476332793191841836),(1225,2040023),(1226,972887478728573000),(1228,103366241001619),(1229,117110606307475),(1230,106115624304809),(1231,1139548159443738805),(1232,120960709206164),(1233,1139548159443640477),(1234,16643973207),(1236,1130524467246309572),(1237,972890232944377992),(1238,129757808558254),(1239,3416373),(1240,139102986543292),(1241,139101979771037),(1243,103064062361404433429315613),(1244,2924885),(1245,299617157098853705380618559508),(1246,74357461319975881103687815),(1247,855784546259771542),(1248,2231322579063310946033274303594518),(1249,139102986403949),(1250,3088725),(1251,972888033719410823),(1252,139104194699472),(1253,1040432131183288470),(1254,1139532766012637389),(1255,9224480048822248685746),(1256,1040442026653720711),(1257,139104999612573),(1258,2039991),(1259,139102180974761),(1260,1040435980078080166),(1261,36572293687334791498874900),(1262,106114214838408),(1263,314473344264642980203125465119),(1264,9335115471769868869828),(1265,1031448573777617060),(1266,9076816018191838306482),(1267,93091568128783305247465492),(1268,21103969179244283185913056284169977878),(1270,12544240884268099248157),(1271,139100905971886),(1272,103366240837765),(1273,972891332456005768),(1274,100617461989524),(1275,36574286156389826710200349),(1276,9224412492627606724791),(1277,1139548709803647145),(1279,9187509989583680348329),(1280,139100368904339),(1281,1139511323186667653),(1282,9335160511064878760114),(1283,2040039),(1284,8412616123095850721344),(1285,1135037963283595468),(1286,869296994006646920),(1287,11363739317949035880477),(1288,1108010315185176726),(1290,102762421305909871135760404),(1291,98966516178965),(1292,106115489980583),(1293,1139547610292060360),(1294,16711139400),(1295,1135037963283333292),(1297,8412616117598292582454),(1298,103366375415972),(1299,1139536062198382749),(1300,1040433780048076967),(1301,13208332683068834390054),(1302,106115557138606),(1306,139104060407869),(1307,900805693085909013),(1309,99517749108884),(1310,105565331554361),(1311,11363577186163293044772),(1312,4685869358222370316319),(1314,257518127491198470974341283848),(1315,92368641007625),(1317,139101979844796),(1320,3210116313280453992468),(1321,287229897655069168272557654036),(1322,287229897655069168270275936264),(1323,139104999669917),(1324,995412079304810661),(1325,1040437078246555702),(1326,9224227824150620070042),(1327,1135026966690889852),(1328,954875284611965093),(1329,1031448573777313925),(1332,9224480046622218576019),(1333,1108007568553975958),(1334,103370500061300551664197714),(1335,93998262389909286474366996),(1336,2040009),(1337,121510330089500),(1339,972895731307806868),(1340,85770363379733),(1342,12618144960200697258015),(1344,819740899793092629),(1348,1540287703248609299),(1349,2150128559605231334346751075393563),(1350,27808540860936797097721864),(1351,105565935476894),(1352,1116998269227999352),(1353,2109620689267213655184984040980488),(1354,9076770979996205965510),(1355,1108005919353659590),(1356,972895730301067411),(1357,9150553435095270719608),(1358,1108003719927611542),(1360,139103590645956),(1362,6896583826352857004366684597256212),(1363,1026924081684324520),(1364,1135024764445753439),(1365,1107994922022486151),(1367,287233222348656069942127542292),(1370,85837127803408787481796628),(1372,108505593847455487841943602),(1374,711654508736004117),(1375,139103724937380),(1376,9076798004892840640662),(1377,534852968530387162199607001220),(1378,386578382959305066761281567924922548912145),(1379,138552693170293),(1381,1135023662853726292),(1382,1108012517093875847),(1383,124807187701924),(1384,124806717800596),(1385,15973556400),(1386,1067447680156934276),(1388,986407080079966358),(1389,100063947726902),(1390,1040432131183132807),(1391,1026930674659958889),(1392,1031423832416747653),(1393,9335183005420965167254),(1394,108203214782563847118823462),(1395,1040435979809628310),(1397,1031430430090764457),(1398,118760746303624),(1399,2924825),(1401,116558702747783),(1403,1139529467276443796),(1404,139101174472878),(1405,102763306749625409194074141),(1406,1135011022027219100),(1407,1108016365720871110),(1412,8412616104406569263134),(1413,8412616117600708796470),(1414,8412670170691841892436),(1415,138546787590209),(1416,16912425025),(1418,138553766912117),(1419,122060556402895),(1420,125356406153333),(1421,8412616116501197168692),(1422,9298185943824139755625),(1425,126456051982423),(1426,1071983720276615337),(1427,103366241173637),(1429,990910679707410633),(1430,10367484548974702526484),(1431,27808540860936799379423240),(1433,9261373529272213880982),(1434,968373436358566035),(1438,10330573044777560039443),(1439,2352987321590326536416801969135636),(1443,1031442526463664276),(1445,8117540287063797440645),(1446,981897982156210240),(1447,119860593524862),(1448,7932924193449842868350),(1449,3137817),(1450,569517103277397695814928760966),(1451,972894631594852373),(1452,1261083215968518164),(1453,1040442027794571399),(1454,9298127387684947132540),(1455,136354877857879),(1456,9076667382909313130665),(1457,299617157098853705930374299656),(1458,107598678076773038438522948),(1459,1139516820879220900),(1460,37480722217145821701881900),(1462,1071983720075550921),(1463,71637267500358471861739718),(1464,108312969494662),(1465,74357461157846294518423702),(1467,1026940575633997924),(1468,1040449725718405270),(1470,968378385771700374),(1471,76170185763930494244798588),(1473,1139516820879220905),(1476,8043748802220925706372),(1478,981902380337037398),(1479,869298094457880751),(1480,4219251282054889266484086431613062),(1481,614085362838499057492575682680),(1482,7969961829224622252167),(1483,981897982156111924),(1484,812120101569158100485777981445),(1487,8523368657784785150088),(1489,68916741670855888258367620),(1491,139102986346669),(1494,564566552341255224669725327508),(1495,609133602681357536392912289938),(1496,122060556378313),(1497,8412697195593711812805),(1498,12953534641),(1501,1932075027944079368),(1502,1896046230925115400),(1503,2352987321590326536416801969135645),(1505,120960776274015),(1507,959376134184804486),(1508,815248301188522150),(1509,7969930301278451204229),(1510,972891882211819653),(1511,103367511432038939215151123),(1513,7969952822025031950483),(1514,8191327264457543311495),(1515,8523395679932774531204),(1516,963857187447693335),(1517,12544348968460132958237),(1518,2089338279360887753966861708214294),(1519,1067478469435760772),(1521,99139259408901681300668424),(1522,1765480330611507246),(1523,981897982155661433),(1524,9076653868811560542377),(1527,11275313273),(1528,981901280825409620),(1530,16644374593),(1531,139104999956668),(1532,139105000005852),(1533,9298185948227555426476),(1534,812120101569158107083049582600),(1535,125908041703600),(1536,16711876819),(1537,4990042280206309504225034221305990),(1538,1035937876733272169),(1539,8412530547011919970436),(1540,125909249466541),(1541,12953387036),(1542,129757876101284),(1543,9076770979996407218326),(1545,74357424264358147099312296),(1549,10810269458237556883522),(1551,69219342056131922356371588),(1554,1031445275242807497),(1555,135805055565988),(1556,2040021),(1557,12214804599),(1558,129756332302505),(1559,21103888044648668034536139977004335124),(1560,2576158208575276859684587399536660),(1561,139104060350652),(1562,15839338672),(1563,8449626715836416032917),(1564,76473671809139382561579140),(1565,990910679573217413),(1566,27808540860936799379439636),(1567,119860794826887),(1568,127005338443912),(1569,8117540287063193264261),(1570,10330573028834440093718),(1571,1139541011276013700),(1573,990910679572709523),(1574,10330573038180490199057),(1575,93091900089111838659616788),(1576,122060556394697),(1578,72241804197143180798927044),(1579,1139528917520589001),(1580,1031445275377049801),(1581,117659958976631),(1582,93091568025198314727579668),(1587,1040457421293019305),(1590,13872496543862660726837),(1591,76473782453540939986329746),(1592,93090424349583742737989661),(1594,8523368657784919343254),(1595,124825059259460919809736759),(1598,299617157098853705930374299668),(1599,106114214838436),(1600,8449581680390569533588),(1601,255046176938117856474140295190),(1602,9113723013288842141860),(1603,136353804632183),(1604,881448370657337264749968695332),(1605,1107989974220185766),(1606,792728653515522181),(1607,139102986404013),(1609,116010624778388),(1610,16980222128),(1611,999917878961823879),(1612,999917878961578119),(1616,1022438075987951764),(1618,8486529194685113376822),(1619,8707899145068238733486),(1620,130855843766437),(1622,136905774579814),(1626,7261716711681375559422779744510025),(1627,999917878961954963),(1628,1139536613766340777),(1629,139103590490288),(1630,96768366002309),(1631,139104060407987),(1632,64080447956958928911925320),(1633,136353669652553),(1634,15436030071),(1635,569488991914637386073833357332),(1636,954848888547090453),(1637,116558701961237),(1638,1108012517094187174),(1640,549710667369995835210221011076),(1642,864795044384989340),(1643,1040455773166313607),(1644,26598581893041405596712980),(1645,1396163717401862197),(1649,9076694401208206639236),(1650,767561211847313592031891472406),(1652,11400484185109594087446),(1653,9297983259302731743356),(1654,8707894651362471149736),(1656,896324638145159302),(1658,139103590645924),(1659,12953387038),(1660,76472380379407893694480530),(1661,9335079442971306139816),(1664,1135012667737448512),(1665,125357278396444),(1666,8449424029661579591814),(1670,118760746303684),(1672,1135043454063018049),(1673,9076838540037124972679),(1674,9076667379610442629270),(1675,138551351042169),(1676,569517707961677439213285941417),(1678,9150337241971252297848),(1679,1135026966892191868),(1680,119860794826878),(1681,1035947774888738918),(1682,3467926510924654703377433573605556694575923220),(1683,105557411479580),(1687,125909249401001),(1688,12953042972),(1691,819754093932625941),(1693,122060556402769),(1695,107598678058758090038738980),(1696,1035937327917416615),(1698,1040457421158785193),(1700,12483698857),(1701,84628054391824972574351389),(1703,1031427681043259561),(1708,846776247426293908),(1711,76473708666588286795718776),(1712,69218825511269061470003365),(1714,136347831435329),(1715,20771540411557078295010528254910242836),(1716,136352327770232),(1717,136352394838044),(1718,9150454324015550668885),(1719,314471832221852688234670448660),(1720,2535588429145077358557513191178260),(1722,138555109081153),(1723,129756131041456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc077820d0f01 0x150c2ca83390fae 0x9bc484817d110e 0x1a2c25a85c50ba2) (w 0x2354336846109d6 0x14145d380ff0d22 0x9be64a87a6841b 0x8ec0938265041a)) (q (w 0x24741ab8ba701fe 0x2d444f88ff0a0a 0x2e42093c0410e4a 0x624005824d00da) (w 0x5542258cd501aa 0x32c03288be841b 0x55403f820d01fe 0x1e9c07184610906))) (q (q (w 0x16844eb86870b6e 0x112c6af8bb10b3e 0x2d42828127099e 0x179a032c7250082) (w 0x24c3fb87b70476 0x10a440b86910566 0x227c28285130a5a 0x1fe4d2886d087a)) (q (w 0xe0438d8693063d 0x29b406d40938b2a 0x24c48485cf010e 0x9b41288887196a) (w 0x26bc495877912ae 0x2dc20b86cd0d96 0x5f43fb87d705ae 0xacc1f9881702f2)))) (q (q (q (w 0x247403f853f095a 0x1414436862d134a 0x19421e889f11fe 0x1c9402080b511aa) (w 0x10f439285050332 0x93417d407f80ca 0x139c2148ad30476 0x1fc2678d5f1762)) (q (w 0x1c9402080b500ca 0x27ec4c340418a0a 0x1414020806597f2 0x3bc01740418e4a) (w 0x1fe1778140805f 0x14fa043c09b01a9 0x336a049c4cf0882 0x1a4c24840b594de))) (q (q (w 0x1c2c3bf83811006 0x143a071c70d0eb2 0x16f44f041278c22 0xd120a0c50506de) (w 0x33c30886b3001a 0xdbc0a089810796 0x141427c41418a0a 0x10661480408333)) (q (w 0x5fc406420d86b6 0x1a8c44989df04cb 0x166400a804111d2 0x27dc5c1886086af) (w 0x5fc0c2880d0fda 0x21ec47486a31126 0x166400a804106ae 0x239445d88c3041a))))) (q (q (q (q (w 0x10446e88c90916 0x2e9c07f4357802a 0x173c2e884d706b7 0x197c30389208797) (w 0x38c05543f38496 0x2f740da83f31126 0x21ec128826711ba 0x2ae020801513aa)) (q (w 0x2ac1f9ca0711bd 0x275443d80ef11d2 0x2ae25b80150082 0x250c02b812b0fa1) (w 0x180c3ab8693092e 0x20744498307051a 0x3bc01780e3036a 0x199443d88e9095a))) (q (q (w 0xe042ca864113aa 0x10400a8a0711be 0x10446e80ab10c2 0x207443040ab802a) (w 0x21ec15782ab1126 0xd5c10680ab13aa 0x2ae00a80411192 0x2fc2071ca1b11c9)) (q (w 0x17a421e84d70782 0x4ae2d8824b192a 0x10410680ab002a 0xf0635188e886af) (w 0x541ab84b59126 0x5405580e30082 0x17bc38040ab8082 0x99c63687990ef2)))) (q (q (q (w 0x164c25c824b0c6e 0x277c43d40e391ba 0xbbc0bf87cf101a 0x23742c980e310c2) (w 0x171461a844b1186 0x224c25c824b15a6 0x2ac10688e90d46 0x1fb2071c0150082)) (q (w 0x5fc4068707030a 0x218457c816110f6 0x38c46f83cb0ba2 0x92c61a8ad30972) (w 0x10447486a31126 0x38e10680ab002a 0x38c1abca7111c9 0x38e0558041002a))) (q (q (w 0x4ac44983c106ad 0x54055820d01c6 0xbbc67640418082 0x2fe44c6860f05e2) (w 0x8fc0fa40ab8b62 0xcec19e848e81c7 0xcee4d4868a841b 0x3c649e80f101e9)) (q (w 0x3d62ce88031209 0x28ac35d821d17c9 0xce207ac0f51006 0x165c46c421d8b8a) (w 0x165c42f433d921a 0xc5c4ec435790ce 0x33dc41e43cb941a 0x133c282865c891f)))))) (q (q (q (q (q (w 0xf5c02683cc89cf 0x2be41978be889f3 0x31f228dc6190c16 0x2e62296c2b7016e) (w 0x11745e7453380c2 0x196282806488bb 0xd6a2c7c31714b9 0x193c645459d83de)) (q (w 0x17c011459f838e 0x65c1a980c100ea 0x17e1c9858c8047 0x2b82060c06b1919) (w 0x3c39d45a181a6 0x16f600680090b73 0x12822f7c0dd10e9 0x16e2329c45f0986))) (q (q (w 0x2ec45ca85290a4a 0x141462b845f0e62 0x130448988e111a2 0x16e6256869f097e) (w 0x19cc47084bd09a9 0x21a226ac5b9121e 0x31b42dcc31d1706 0x248c36a879b022e)) (q (w 0x2e41a7859b0eee 0x1f5403181850fea 0x17922cdc61f030e 0x32fc11e865d8dc6) (w 0x143c5ef874707fe 0x130c39889850a0a 0x152c2cd88e108be 0x196a1ffc8d10ca2)))) (q (q (q (w 0xadc2dc4045808a 0x2c940a189248b37 0x1142cb884d120a 0x234423486210172) (w 0x141403280aa8287 0x2ae2cd814311c2 0x2ac47d859907fd 0x6143ea87f500c6)) (q (w 0x1972055c8d1030e 0x1a3c65f8af90666 0x14c429285bd0b6e 0x2f320a1c6510a52) (w 0x142439d85bd071a 0x2f5429f8cb709fa 0x2ac22584c90286 0x1a7c35189131136))) (q (q (w 0x13544c9890f0c66 0x50e2e78afe8157 0x220c47780ab122d 0xffe4f384708157) (w 0x73a03dc3f900f5 0x73e2c4858700aa 0x13d413686ff0cfd 0xfe616e8629018a)) (q (w 0x1d8a0a6c63f0299 0x1154369874d0eb2 0x126457d44d5895e 0x4d2062c627018a) (w 0x5ac05182c30296 0x166e22587928933 0x23922dcc4fd12d9 0x16ac47145bd8b36))))) (q (q (q (q (w 0x18ac1a785950a86 0xde447f86871212 0x128c6618bf90c9a 0x16e40b588d50cee) (w 0x11a400a88f30e42 0x14fc218866d0b7a 0x23f22dec66509fa 0x19dc251863106f2)) (q (w 0x2c3415c872102d6 0x236c0318cc31186 0x23245fc88930fa2 0x1954218866d0f26) (w 0x5fc0be85bd0082 0x14fc22584fd0a7e 0x18cc47b46af89fa 0x18c2cc80448d67))) (q (q (w 0x22ec47582b90172 0x1bce31087ef1196 0x1934435823303e9 0x1bfe1f386770946) (w 0x225435986f30fa5 0x2fe42ee85d70dfe 0x5ac0b7816d0b72 0x5fc2de80410262)) (q (w 0x5f42cd86af02f2 0x1a1c34582110a7e 0x1bca098c66d09fa 0x23dc319844b17f2) (w 0x4c439088950fa6 0x5fc2de80410cda 0x5f42cd86af02f2 0x31f2098c4fd0a7e)))) (q (q (q (w 0x2c1d0416b81ce 0xb0c24c81350946 0x1a8c47b416d8d16 0x1122dec89502df) (w 0x18c2cc80bf0c66 0x23ac43188f70572 0x188444a87d31196 0x19b40a987208baf)) (q (w 0x542eb415389fa 0x6244d181531176 0x2fe42dc84690262 0x13f429f84510cda) (w 0xc5c2ee83348baf 0x126408381350d1e 0x193433b814f0146 0xf9c232872102da))) (q (q (w 0x614098853f0cda 0xd3c522416d89fa 0xadc46580630b32 0x5b43e988eb10c6) (w 0x175c4cf8185142e 0x10c43368bf908a2 0x12fc00a84fd0a7e 0x5b40c444998b72)) (q (w 0x4c427e853f08a2 0x1994479413182a6 0x112c24c80150262 0x236a0a9c4fd0a7e) (w 0x14fc2cd816d8082 0x4c6098815309fa 0x4c20a9c0411129 0x4c627e853f0896))))))) (q (q (q (q (q (q (w 0x12d224cc63311d1 0x2fe458644b5830a 0x1a2c0a584ea8b37 0x13f433684b508c2) (w 0x121c5fc8bde8297 0x1a1c09a8007013a 0xbf40bf868b0586 0x1a1c27582c30422)) (q (w 0x236c26784610d16 0x52c09884fd0cda 0x1040b741358082 0x19b409a899f02a6) (w 0x7f40a2413589fa 0x1b0436f818b04d6 0x1143d1803d00c2 0xadc311865b0a5a))) (q (q (w 0x2be410b8499016e 0x267c430868b05a2 0x238446483c11126 0x4643f6859b1152) (w 0x4d426487210986 0x12b427e866d0296 0x32f418e403d8262 0xae41588872826b)) (q (w 0x15602a82a6828b 0x7d20b7c66d18dd 0x323a0fec21b16e6 0x12ac1d081fd05e2) (w 0x2c05181330152 0xf9c0bf818502de 0x1194328872109fa 0x28e29281310992)))) (q (q (q (w 0x1532054c2f10d1d 0x267c3458af917f2 0x211a099c66d09fa 0x28e05181330082) (w 0x1a42099c9d511e5 0x23220b7c4ad1316 0xe1a0fec7d100c6 0x27da161c63d01d2)) (q (w 0x15343a342fd8c46 0xcd21c3c5051706 0x26419a43c19312 0x2d9c17781ab0436) (w 0x236c65b8cf88933 0x33ec24685050a62 0x12360208499144e 0x26146198b7917bd))) (q (q (w 0x7ac17881d1108a 0x194407e8d150546 0x211c130800b000e 0xe3425041d18082) (w 0x1cc406a8af68957 0x614423845f0986 0x123402081d1108a 0x614664804483a3)) (q (w 0x32dc45244b58c46 0x1cc40a085290ca6 0x211c328845f0986 0x12340e888450146) (w 0x123603281d18082 0xe1e246838703a1 0x292c5f888af06e1 0x1ac1f243718146))))) (q (q (q (q (w 0x10e41c683cf17aa 0x12d2246c529196e 0x23240fe84c1161a 0x135c0ca44b5856e) (w 0xdc425a84c9091a 0x21844748633030e 0x4ae095899311ca 0x4341b8c05713b9)) (q (w 0x93c13687030da6 0x6fc4df829f01ba 0x4ac168832f15f2 0x218415b8623016e) (w 0x23940c287ed0ca2 0x3f468a412b9326 0x123612c883319f2 0x236c32881850256))) (q (q (w 0x4ae02081d1070e 0x4e20e8c6510919 0x3f415080ad062e 0xe1e328826108ce) (w 0x14c41a182370d1d 0x132425484a5094e 0x129429c8194846f 0x8dc54e886b0a52)) (q (w 0x23520cac6510146 0x1a2211bc4bf1986 0xcbc0ca861102c2 0x272c1508d150546) (w 0x5fc1c386510f4a 0x2be20cac0a3030a 0x1a2a246c32f137e 0x18642468bf71582)))) (q (q (q (w 0x65632881950c26 0xa5612f82950781 0xb3e19a82cf1311 0xcc414b820f03b9) (w 0x4dc34482cf0436 0xa54051817f030a 0x67c0128214826f 0x14e434084a10686)) (q (w 0xa5c3a386110a62 0x262419a831b0436 0x41432881370cde 0x28c0bf8185070e) (w 0x10941194025832a 0x12841a18009084e 0x4de28485310a72 0x14fc20e84010011))) (q (q (w 0x11a411b419f8942 0x14a42db8008846f 0x14d41e6419f833e 0xd0c0f184a100e2) (w 0x67e09b819f0682 0xa5665e807103c5 0xa52167c34f16c9 0x4dc65f819f0992)) (q (w 0x2be428d81bf053e 0x414012832f0666 0x74406c8387032a 0x28c0c2817f030e) (w 0x96328812b08d2 0x4ca09bc4250bc9 0x16920cac015097e 0x5860b0868f0a76)))))) (q (q (q (q (q (w 0x1b344d785a304d5 0x37409982b70222 0xccc57c848d037e 0x2e0c431816105a2) (w 0x6143f780b9032a 0x960958015004a 0x940958015108d 0x14a426484aa8267)) (q (w 0x656199868e82c3 0x2f5465b8bcd0689 0x132421c838d02c2 0x21420cfc5290ca2) (w 0x7460998993004a 0x21244f686330fd1 0xc743f088551086 0x4ac25f82f30c42))) (q (q (w 0x142c27681d1004a 0x11cc2d586c4852b 0xe1e4bb89230d1e 0x196c455879b05a2) (w 0x210c4248633069e 0xbcc310883910aa 0x4ac25f831d142e 0x9414a8cfb03a2)) (q (w 0xbc43644295830a 0xa5424c85b10d1e 0x126441c42f1804a 0x66a1e0c025052a) (w 0x1cd445986eb05b6 0xd441a5860308ae 0x22e44bb846f08e2 0x103c319865b0f36)))) (q (q (q (w 0x1f8442a8843107e 0x2ac05186210cd6 0x74425f831d0502 0x285c28484ed0a96) (w 0xa5424c82f10a16 0xf040958015004a 0xbc43308c0485e3 0x7440128469052a)) (q (w 0x2e24686412b8256 0x3400780090682 0x65464a41d18992 0x19ac0cac5090b6e) (w 0x4ac01280a3033e 0x545f840258266 0x185425040a3971a 0x107400683a08267))) (q (q (w 0xbc61a08984852b 0x41a098c5250261 0x132468643518a56 0x4c45c483410783) (w 0x12fc63e44018992 0x14a464c83d4884f 0x2e242008c3f001a 0x26aa200c4c90262)) (q (w 0x12361ca84c90092 0x1a1c24cc6071665 0xe5426485090b6e 0x100620083e1091a) (w 0x1002246c4bf0cb5 0x41a255c00f0012 0x3f41a044b5800a 0xb74507451b820a))))) (q (q (q (q (w 0x45400b81108a9b 0x166e2818480802f 0x169637a85a386de 0x298a092c6190249) (w 0x26822dcc1ad15a2 0x186425040d181a2 0xd1425045d78c1a 0x12ec5fe45dd8686)) (q (w 0x1abe35187688cc3 0x2b3201ec5270079 0x97c5da45279422 0x1d9426c80f48d67) (w 0x248c4958779069a 0x25cc36686cb0826 0x15d425b8497022a 0x3d61c085950a86))) (q (q (w 0xff61ef83fd194d 0x1d9205ac2510169 0x1b2c4d7892b12ae 0x12dc05b81110d9a) (w 0x15ec10d44138566 0x13665be825916c2 0x218a364ca2d1ab1 0x1a8c3ae46eb8082)) (q (w 0x10541be83b48de7 0xed620e83a086fb 0x34220ac2ad1291 0x270c2ad40d18a0e) (w 0x2cc05e86b48dff 0x2f626184808167 0x1202380c5070901 0x14a40a7470b89a6)))) (q (q (q (w 0x1c96292814e8e37 0x1ce600a86271235 0x1e5a39dc0411235 0x3123abc88b04a2) (w 0x12bc48f80c585ba 0x23a23b1c01508aa 0x24743bfc66509a2 0x50e1cc81428f03)) (q (w 0x7ac102820f1359 0x11ae01b846a8f2f 0x17823e1c363100d 0x83c102879700b2) (w 0x1f3e2d9856a840b 0x6ca3e1c7c31901 0x1e5e13383630f2e 0x1f4607d81010ed1))) (q (q (w 0x7d23eac04111ed 0x33a23f4cd1504be 0x2dc15b897901ce 0x23dc3288d148fe3) (w 0x1fce6228d4b01ba 0x2b4c14f81c70b51 0x236422f865102c2 0x1fcc25c84c111ee)) (q (w 0xcd457e82ff0582 0x4fc15b82670436 0x105a3f9c24b004a 0x1f6c61a88d90982) (w 0x92c3f9820f030e 0x9ac38186d31036 0x2dc012891f05ba 0x1e5a3f9c2b70326)))))))) (q (q (q (q (q (q (q (w 0x112c42d8b9f006e 0x23dc46c810d00ae 0x12b425c84c10da6 0x25e407387f10e06) (w 0x64c40d87f31116 0x21523cbc0b7056e 0x12408347f3834e 0xf3c3e8809b0ca2)) (q (w 0x2d3c69084a902c2 0x117c4c184fb1712 0x335c42a47f5898a 0x2d3a401c33d0a8e) (w 0x14a4292836f0b36 0x69c3b4459b88be 0x2152401c80310aa 0x20764388809834a))) (q (q (w 0xcc3fa4833856e 0x23a45a3836318b2 0x2c44282898c8feb 0x94466348379146) (w 0x2f5c16e888b067a 0x354043891f196e 0x166c28385050ff6 0x21c446c84c1015e)) (q (w 0x10f4668447b88f6 0x219e06a80870016 0x130c2cd853f030a 0x20de019883708f6) (w 0x166c29f815510cd 0xcc41b847b0986 0x1fd43c088e91012 0x1374211836e88f7)))) (q (q (q (w 0x193422f8bd7094e 0x137c0a1836e8847 0x193421180a50c36 0xdc22f833d1006) (w 0x1fc440e40a58ad2 0x13040c985070ff6 0x206c28d888b0906 0x11ec24280370fa2)) (q (w 0x1e0422f87f511b2 0x10a425144df91d2 0x153440e4569884a 0x222c32d87a30d82) (w 0x1fec48f86510c3a 0x166c2838af714d6 0x29426f8423198a 0x117c2428483006e))) (q (q (w 0x2364260847b11d2 0x2963c088330fea 0x292211c22f0ba9 0x2d42052c8e90986) (w 0xe6454a447b81fa 0x13ec24144df8c9a 0xdc5d1459b88be 0x200e2e18c348feb)) (q (w 0x2bdc576820503b2 0xd7424184fb1712 0x81601b845f0fea 0x243466285430f3d) (w 0x130c102479f8c3e 0x1fc44e5888a840b 0x32404f88710ff6 0x129c1ce8769178e))))) (q (q (q (q (w 0xdc22f81930c9a 0x27e40d820508fa 0x27c3cfc0f90f3d 0x27e1a489030326) (w 0x23641ae85251711 0x129c25287f58982 0x11f401b845f0ca2 0x2944748855040a)) (q (w 0x2b6441a48098f02 0x23641ae83950952 0x21c406584c10ed2 0x2154102847d006e) (w 0x20764748781014a 0x243440485430ead 0x2bc1a489030326 0x23a40528855040a))) (q (q (w 0x1fd42534757903a 0x11f422f864d17ae 0x1fd407c87568feb 0x81401b809f0eaf) (w 0x23a43c080a510aa 0x21c432884d8813f 0xae415b888b1146 0x215404f87f58562)) (q (w 0x1e7c481409f8f02 0x8143fa87568f3f 0x215401b88e9014a 0x14ac5eb47578f02) (w 0x27c3fa87570f3e 0x11f401b83490326 0x1e040528855040a 0x2bb446c409f91d2)))) (q (q (q (w 0x240c30f8c7d0982 0x1d5e102847d015e 0x78c1ea85db01b5 0x1243ab8adf01f2) (w 0x1da4158805300a2 0x146c04d888b1856 0x81423e809f01ba 0x2943c088e9006e)) (q (w 0x26c650409f90aa 0x2d3c3b4805f09ba 0x110c014804903ae 0x1e0c1e683d30876) (w 0x13143268b790726 0x32a202fcadf01f2 0x6ca0ebc1eb0baa 0xe4c1e281d717a6))) (q (q (w 0xa403387691a1a 0x215404f885b08be 0x78a0ebc8e9014a 0xe740e484a70092) (w 0x2d5c02242058c9a 0x61c3ed84c100c6 0x187c22f86a51146 0x27c02f81d711b2)) (q (w 0x1e04052890310aa 0x261448f405f91d2 0x17e474809f00be 0x143423d82c7169d) (w 0x210424284810066 0x2c44451403388be 0x15fa019c033014b 0x92c1028cbd08f6)))))) (q (q (q (q (q (w 0x30ac66281c70066 0x27c22f805f0c62 0x130c474878110aa 0x11ec26c403391d2) (w 0xadc45188710346 0xac444586510572 0xce3c088550066 0x17e4cd81c50ed1)) (q (w 0x27e12c8b61053e 0x75e5e98539090d 0x816201853b17f5 0x23645ef821d0bc9) (w 0x81424184cf0a7a 0xd242b0876d0ef2 0x26c364823903ae 0x23dc020891f0c3a))) (q (q (w 0x167c486854301f2 0x86c04f860b1206 0x1da402489dc83af 0x86c04f829b03ae) (w 0x2154438819d0346 0x75e0c98833056e 0x3e414d837116c5 0x68c10d859f013e)) (q (w 0x187431b81a5033a 0x37425c8041123e 0xcc47b81d710aa 0x10da04fc8e90f02) (w 0x30c42a4205899e 0x26c102833d0a8e 0x151c42e42058ed2 0x1244ee8854843b)))) (q (q (q (w 0x1fcc102405180a2 0x15dc61a405180a2 0x2b7c07c81c70496 0x9aa028c05110aa) (w 0x1b0469880b705ba 0x64c020891f0f46 0x18dc25c887118da 0x14647b81d700a2)) (q (w 0x75e0c287970ff5 0x23a4019809f00a1 0x5fc0eb40518f02 0x17a04fc87110aa) (w 0x86c4df829d145a 0x27c42a819d0346 0x1463c088e900a2 0x93c13c80af1375))) (q (q (w 0x196c3d1870f051a 0x10448f861d0c6e 0x17e15880ef0972 0x17c56f8b5b01f1) (w 0x267418083191036 0x23dc3c0899b0ed2 0x23a4028888b0066 0x17e0d1819d034a)) (q (w 0xce424884190b99 0x1ff41fa801f075a 0x1e1c486879f0a86 0x15c01f80031882) (w 0x31f45b180170162 0x240c0778193118a 0x1e8c36a870f042e 0x196c3cc87791256))))) (q (q (q (q (w 0x10448f861d0c6e 0xcc47b84b90562 0x28b417687fb0f02 0x14444581a500be) (w 0x7e2318bd28007 0x36c3b483c3078e 0x27445148c410ba2 0x8e40018adf01f2)) (q (w 0x68c02f8a2d05c2 0x1e0447481a5033a 0x5fc3f8881a8007 0x12e40c981850ff6) (w 0xcc47b800310e2 0x21543c080511116 0xfe23184848007 0x23dc02080030149))) (q (q (w 0x1bfa001c7810066 0x234c23982d10bfe 0xce31789771246 0x14655f8d610d31) (w 0x343202fc5250ced 0x32c241409f8726 0x181c27540b188c6 0x166c02f8525013a)) (q (w 0x180c3a4409d88be 0x17ec1fc41d78bfa 0x12fc15b81d7018a 0x21c04e80d483af) (w 0x13ec26184831876 0x285c597409d88ca 0x93e2dd8d76840b 0xa6e5c4838d0011)))) (q (q (q (w 0x2e5a163c369098d 0x8c404642e189f6 0xc6614d84a6811b 0x13da19cc04110dd) (w 0x264c43143698892 0x3ec2ee43398672 0x352080cbd70202 0x21c5d14371800a)) (q (w 0x10f42238b96875b 0x13b4285820487a7 0x11543c78822840b 0x215c25b84d110c2) (w 0x275442f88c70cca 0x264c431833914e2 0x11ee375809687eb 0x11f6328810314d5))) (q (q (w 0x16a21c2c3850775 0xfd2262c5df047a 0x1c4a1fac86d140e 0x1acc19a44c7873a) (w 0x131626285e889b3 0x26226ec44317fd 0x2b204cc23d15f2 0xd745cb426384c6)) (q (w 0x117c26f809f0816 0xf6c4c182e089ef 0x117c27b816318b2 0x168c5cb42e18986) (w 0x17c04d848287b7 0x16b400883db09f6 0x151c26f883919ae 0xb841ab8b1b0c9a))))))) (q (q (q (q (q (q (w 0x50a170c45f0986 0x16cc34c41438c9a 0x10b404644f786de 0x18402d86b0811b) (w 0xfd43508858885b 0x15fe57c897e8ac3 0xce42cdc30d10d9 0x92c0b845a38cea)) (q (w 0x20e417085a310b2 0x21b40b186eb0726 0x2e5a0b1c6750672 0x17a445a853b131e) (w 0x16c404c857f09ba 0x32ec0b144dd82c6 0x16c44b188388aff 0x132409845a382c6))) (q (q (w 0x3ec00845ad8dd6 0x10a425481891932 0x112c14d8b9707aa 0x462ef85090992) (w 0x16b422586a917f2 0x8ec12685a309ba 0x16c441c8d490cde 0x58e2bf86eb02c6)) (q (w 0x1bac2d6850b0021 0x35243378bf90a76 0x26441c8963049a 0x2002008ccbb0b62) (w 0x5fc25f8a1702d6 0x2c640b18c5710c2 0x215c15886390022 0xce443686eb004a)))) (q (q (q (w 0x21620b1c1850cea 0x58e0b184dd8d46 0x21b437585ad0536 0x15fe43886750672) (w 0x19d419c816310d9 0x2cac282815082c7 0x15fc0088163172e 0x1bac264844b0b5a)) (q (w 0xf4c29f401190e2 0xf4e1ce8c7482c7 0x194413080fd0545 0x168e48c87348aff) (w 0x44437869f0ac1 0x4600880968ac3 0x15922d6caf7012d 0x117c2d6456583f6))) (q (q (w 0x215a2d6c67310da 0x45c1bc82b11532 0x130439786d30776 0x18c0c387c88bb7) (w 0xd406a85db09ba 0x176e09f80af0692 0xb842ed8985012d 0x16b62d6867310da)) (q (w 0x46339801110d9 0xac4437812b10ad 0x1e8432d869f0716 0x4442f84c10b5a) (w 0xf6c58c863305c2 0x21b41f1845f07be 0xc2426e40118ce6 0x19cc4368985080a))))) (q (q (q (q (w 0x21b404b80110fc6 0x2c1b840118ce6 0x120467884ea8257 0x14942948b9685c3) (w 0x21bc282816286e3 0x19cc43681638d3e 0x4fc04e801106e2 0x58c0a5886e813b)) (q (w 0x2743f184690d3e 0x19cc436801106e2 0x101c1b940118986 0x81c11140318062) (w 0x2dc3f7409d857e 0x37c07286b08297 0x193c1cb8d1281bf 0x58e15f835881cb))) (q (q (w 0x2840b180a715cd 0xd6404d8ae68143 0x28430d82c50592 0x28612c85470c9e) (w 0x151c0e58c0903e9 0x9642b140a78142 0x9f20b1c64f014e 0x81e0d5856d0422)) (q (w 0x58c10386e303e9 0x193c05080a70b12 0x2b82050c2590a8e 0x29e0d68829186e) (w 0x22820b1cd17123d 0x3941a042238d46 0x81c2b78035186e 0x28412c85470356)))) (q (q (q (w 0x193c0e689bc8357 0x1cf2103c2590a8e 0x28410382bf8c8e 0x29e12c8547014e) (w 0x11841b787cf0019 0x14c15382c90c36 0x7d412c8585073e 0x29c2a387951812)) (q (w 0xd02103c5cf0c9e 0x1cf21acc56f14c6 0x7341ac81ad18ce 0x151c05082070b1a) (w 0xd62103c64f014e 0x161c0e68343035a 0x29c05085470b12 0x20a415f40a78c9e))) (q (q (w 0x151c053820701ca 0x69468240a78142 0x3962a380a106b2 0x736327839d1a25) (w 0xd041b685cf0011 0x81c682856e840f 0x72c0d581f513ca 0x193c2c68c670b0e)) (q (w 0x73407280a104b2 0x1a320e5c547014e 0x15bc1b6800913ca 0x193c0d58343035a) (w 0x73407280a104b2 0x29c0e583990a8e 0x29e2328a048143 0x23cc25c84c11195)))))) (q (q (q (q (q (w 0x41456e40e58d22 0x31622a80c48357 0x72e472801511e5 0x73627d85030cd5) (w 0x2a2103c0b7022d 0x296455f40a98b82 0xa3a15fc5b10d32 0x28520dec28d037a)) (q (w 0x1bb435580b308b2 0x2ce02d80610dd2 0xa3627d85030f4d 0x135a1acc6210e71) (w 0x80c03d43718a0a 0x80e295847c80f7 0x24a1cec2eb0af5 0x191438c40938a06))) (q (q (w 0x11f606985b887b7 0x1c9226bc4cf1305 0x1344380446588ca 0x27e264809e89bb) (w 0x1982275c02512bd 0x18ac16745638b32 0x1236310848c859f 0x22122b6c62b1911)) (q (w 0x1934080457b8c0e 0x16162e389528203 0xff205ac2ab0169 0x16c402843fd880a) (w 0x78632181e080a3 0xba078c20d01e1 0x188c296402f8c82 0x109e3108426841b)))) (q (q (q (w 0xca296c4b31a49 0x165c4854033817e 0x196400d45ad91ae 0x242c2c989008b73) (w 0x86c4c48bc88b83 0x167e0e3859f062e 0x171e43c85971101 0x31fa2edc0bf10dd)) (q (w 0x30240d28aeb1452 0x345c05245fb8a8e 0x186e34f88888bfb 0x8840e74631802a) (w 0x35c20e7c5e30b12 0x228c0c287fb14f2 0x115432a83591622 0x5448f85b90962))) (q (q (w 0x359a110c88b01ee 0xd640bc87fb14f2 0x16e425884550caa 0x88440d8015123e) (w 0x178e31882219116 0x214c318c1a518fd 0xf240da886f1a2e 0x115400a869f03e2)) (q (w 0x25820f8c5b90962 0x1a7c00a81f10d46 0x24320f8c2210bc6 0x13d40b942218d3e) (w 0x5fc3fd8a791036 0x1a7c58888a3030a 0x115432a8359002a 0x1fe20b9c5b90962))))) (q (q (q (q (w 0x22840c284eb12e2 0x5cc48f8b11002a 0x5ce0f885b9002a 0x542e0869f01f1) (w 0x294a0b9c01b02e6 0x75c438859f0a46 0x19541ac84f50172 0x5448f84b108aa)) (q (w 0x92c2f485ab1a62 0x2940b9844b0b72 0x25820b9c01510aa 0x6143fc80b90586) (w 0x1a8c68b84b108aa 0x540b9869f0b72 0x75e21e842e82e7 0x7c669185970de9))) (q (q (w 0x151c6a281a5183d 0x122c09e888a89d7 0x186c245813c8a47 0x258209ec0150a46) (w 0x541e4869f1622 0x16e40b9813d0962 0x540c280a48a47 0x5cc46c87630ff6)) (q (w 0x4f429182510b72 0x25c43840a582e6 0x11a427580a5027b 0x2960028173002a) (w 0x29442a80150bf2 0x2c7434f8ade814b 0x6c00a80a509d7 0x13ac00d40a582e6)))) (q (q (q (w 0x2082275c173002a 0x222c43886d5017e 0x125406185fb0eb6 0x23641c1805b10aa) (w 0x122c588869f1146 0x12c422a80150c6e 0x2940b980ed0a8e 0xa2c30240ed89d6)) (q (w 0x14b426a8679037a 0x3bc05f825704a2 0x30c2fd888b10e2 0x236448b88c510aa) (w 0x122c588869f1146 0x19541ac80150c6e 0x15d42dc817308aa 0x13ac2a3854b014a))) (q (q (w 0xf244b040ed81da 0x2c4468b85fb10de 0x247c42980c31112 0x294275854701da) (w 0x5cc25880150916 0x1a7c2d640a58b72 0x5cc05280c3867a 0xbca00dc01b002a)) (q (w 0xd7c0e840a58496 0x3b604f81430816 0x5ce475801511b9 0x45c08a80eb0481) (w 0x1adc12080e0837b 0x3860de806100b6 0x944155862904d9 0x74610d829e837b))))))))) (q (q (q (q (q (q (q (q (w 0x227c449801b1129 0x18a416e89548483 0x188425d865a84af 0xe0e0648c4a8517) (w 0x6b40d28389039d 0x30342a3864d0b0e 0x10447641cf8d32 0x12c62948b168713)) (q (w 0x4ec25084410741 0x184430383df0a7e 0x97c69781f48277 0x13fc0f844418c2e) (w 0x178420f89870a1a 0x92c19585b1185a 0x10442941f1980a 0x13ae5dd870289ab))) (q (q (w 0x1cd43ce842d0709 0x17d422b845906fa 0x25bc3b24385897a 0x275444444ff88aa) (w 0x44a286c8f501de 0x18bc15584ff0766 0x24044ff886f0bb6 0x1d943ad86d50b2a)) (q (w 0xece46b88e708aa 0x5a4079814d12c1 0x1d943ad870f0766 0x281c444891f1216) (w 0x115453888d713aa 0x23d4429891311ce 0x235a079cc290a1a 0x23d40798a71096e)))) (q (q (q (w 0x100c0a840f39326 0x141c6214169879a 0x2c21b83a28767 0x1d9c2d0886e8747) (w 0x297c3fc8391016e 0x320427d85070c32 0x2bc33182c70746 0x246c00d88e7099e)) (q (w 0x324a163c8f501e6 0x1d9c5e38951035a 0x30921d1c363003e 0xf5a201c46109f6) (w 0x100c68f8363099e 0x3cc48d801b11ce 0x105434b891e886f 0x24ac1d1849110de))) (q (q (w 0x13441086cb125e 0x15d4163843700ae 0x133c25c80ef0c82 0x3cc48d801b11ce) (w 0x247a163c37911ea 0x24ac41784910d36 0x170432d879903e6 0x15d41bc82c7162a)) (q (w 0xac425c80ef0c82 0xb1e47a80f31236 0x3bc5b1805715d9 0x170400d88e7099e) (w 0x190458a84b90aea 0xe8e079891b0562 0xd8c2018d1f0799 0x239c26782c70746))))) (q (q (q (q (w 0x23d4079891b0036 0x2c54318886e858f 0x6c48d43a38c46 0x69c0f2441581e6) (w 0x13fe57e8a18886f 0x89a286c9151449 0x11bc238845708b2 0x1d1c5da88b4844f)) (q (w 0x1a2c33786a302a6 0x28541fb879c82a7 0xf2a1fbc34f08de 0xfbc1de43cb838e) (w 0x1e1c3c486bb085a 0x1a8443843bd8b9a 0x19541fa88590672 0xfbe1b584888673))) (q (q (w 0x2f2a071c24701c5 0x15c5de424780d6 0x201c01489e287eb 0x17fc48344598c2a) (w 0x45c50a80610166 0x148e19c859a8167 0x124221bc06b086d 0x9409e452d81d2)) (q (w 0xce4436852310b2 0x84e1098ad4827b 0x74a099c13316d9 0xc3442c45238096) (w 0x2002186c33910da 0x285c0bf842701ce 0xac41868639030a 0x4f442b833910da)))) (q (q (q (w 0x11ec438801110c2 0x4f619c886d10e2 0x2ffa2b0c56110e1 0x11ec438459b888e) (w 0x25a23dc33910da 0x166c23d801100a2 0xd5c58d88390496 0x21c419c886d061a)) (q (w 0x24b2008c561027a 0x18c5b1409781d6 0x1e64672883081d7 0x4f607787a30e1e) (w 0xbbc04c8aa71769 0x164c476430d8496 0xb8e17186888673 0x421abc0991975))) (q (q (w 0x13f44c7447b945a 0x211c3d683388ac3 0x2e9c2ce860711d6 0xbbc4cf898d009e) (w 0x2cfc00884ed0673 0x109c47b83131482 0x1fbc31084bf0172 0x39c1588c5b030a)) (q (w 0x9443e817f101e 0x44467814c8b27 0x1fbc32b833911ee 0x203c07382b1030a) (w 0x1414012887d02fe 0x20a19cc59311b6 0x43428981fb00ba 0x1b4c3728bb106aa)))))) (q (q (q (q (q (w 0x1c2438680e5135e 0x2dc0a689db041a 0xc4c07382b10caa 0x19540a980e480bb) (w 0x3ac56988ca82a7 0x2e3430f85d302a6 0x1a3c33688eb0b6e 0x44177899f131a)) (q (w 0x1fbc45688ef00ba 0x316c0c387d3030a 0x5fc40780e70562 0x1d1c11e802510fa) (w 0xce42c988db0a0a 0x13d45df405d91ee 0x54e158861d097e 0x23da0fdc44b1a31))) (q (q (w 0x83602e88f50d3e 0x94416b896b04d9 0xce610685bc84db 0x22da177c2ef0021) (w 0x79402587670196 0x2bac4c4847d0c62 0x2dfa2c9c041034a 0x166e51686c91336)) (q (w 0x2f1c1e383c3007d 0x174403580db0ece 0x27442cd8c410386 0xfe2e08b1d0496) (w 0xb1e020848b058d 0x92c31884d71005 0x9641ce81d10c16 0x10448582c71112)))) (q (q (q (w 0xe8e02083a2858f 0x59c48a80810465 0x1a54373899d0496 0x29f44e0875b0b8a) (w 0x37467588191552 0xe7448f821b053a 0x12e424582590e4e 0xb1c46b83810b5a)) (q (w 0x242c2c989010a86 0x116c1de41678082 0x125454484190d36 0x24ac417872f0922) (w 0x6dc3cc87a103e6 0x3bc158802f0cb6 0xe041d181671112 0x242c16388d70b5a))) (q (q (w 0x12e446089130c6e 0x5fc55441678082 0x196a0f9c0410916 0x166a163cb15007e) (w 0x1b221d1c1c90386 0x2c5425c8637127e 0x3bc1d18631007e 0x1042cf88890562)) (q (w 0x11c00b86f0877b 0x2304248883107b6 0xac407785750972 0xef410b81f31256) (w 0xb1c3d187990daa 0x18c42cf88890562 0x10425c86370746 0x78409e891e802f))))) (q (q (q (q (w 0x12e431b803f058e 0xac407781b51216 0x164c00b81670082 0x6fc0e2859a807f) (w 0x5c0b3803f1112 0x17ac32d40178082 0x1b2c369892f0f42 0x1c6c006403f8c72)) (q (w 0x151c604404788ca 0xe4c2648132827b 0x134c1ba41338c9a 0x34ba0b3c483090e) (w 0x13dc5a641e18a8e 0x118433889f883e7 0x7842a381f503e6 0x2c9421285470f2a))) (q (q (w 0x85e28183ee83c3 0xb1e0588c3b0eb9 0xdd647a841511cd 0x81e12b86fd040d) (w 0x2d21d1c9931195 0x5dc40740b58626 0x21f446d87ef1482 0x9cc00a88e8877b)) (q (w 0x13d46b743c38cbe 0x5fc3f58a371016 0x5420a8627030a 0x199425684d11192) (w 0x16a21e3ca7111b2 0x29c41d143db845e 0xe441e643a3878e 0x91c06085c2878f)))) (q (q (q (w 0x941258c35086e 0x13fc3f442478896 0x86c3288b7d053a 0xbfc1608c1287df) (w 0x136436e42c195fa 0x112c24e8bcc85ff 0x940c283ef0992 0x102620485c28833)) (q (w 0x179a243c3931799 0x1246225819f0b52 0x844204841918a1 0x9c4fa4419804a) (w 0x106416081ad104a 0x9417f82530422 0x112c24381850ca2 0x12420d6c4c9048e))) (q (q (w 0x6b418b831b176a 0x6b622584c9090e 0x94e0088a171991 0x2112127c245049d) (w 0x2d52160c8470036 0xf7c002806b0796 0x6b422582c106c2 0x24c0bf852e85ff)) (q (w 0xf7c1f182ff0127 0x9c42d42ff835a 0x133c00484fb0912 0xe3c686436186ca) (w 0x179c19885828797 0x112c212817f0212 0xd841e58247000a 0x133c5e684cf06ca))))))) (q (q (q (q (q (q (w 0x2fc45c41098896 0x23dc00d88e8848f 0x30421b85c28663 0xb04012824b186a) (w 0x3060d682ff0212 0x4262d583490999 0x6b61ba869f0661 0x6c3f642c1804a)) (q (w 0x2f9c52f42ff8fde 0x1a7c3fd4331804a 0x1e8c36a853686c3 0xf2e31b84b90cb6) (w 0xa7220cc259180d 0x157c21bc04b0092 0x28ec20c83e50436 0x10662678259054a))) (q (q (w 0x121e50585cf02ad 0x4405b83cb0f86 0x133c22580250832 0xf341c8806e8833) (w 0xf2c24383630abe 0x943f08419015e 0x61c30e84cf0896 0x2b21c8c18502fe)) (q (w 0x4e419a8261052e 0x7b410883e50aee 0xcfc2e180670d92 0x2ec41b1847907aa) (w 0x5ec2148c55084a 0x92c5698c35116a 0x61422580250722 0xa5e0bf8331099e)))) (q (q (q (w 0x315417e83630b81 0x5c569817b0022 0x1fe4267844b0496 0xa5c4b08853030a) (w 0xb0419880250652 0x16a40e38c7e852f 0x30d42e181eb041e 0xbf6012824b15a6)) (q (w 0x1bc0058a250a39 0x29a41f4433187aa 0x84419883970b02 0x11840c285c3041e) (w 0x282c3278bb109c6 0xf9c20182fd004a 0x112c26784fb030e 0xccc2c78bb485fb))) (q (q (w 0x139427182fd186a 0x170a17ec4fb1762 0xbf42d484c503d6 0xf9c22580251416) (w 0x1e41fd42fd8806 0xb0417e82968663 0x9434f88f4852f 0xa5e060829711ee)) (q (w 0x167c2e1836303f5 0x30d40128259073a 0x4217ec4cf0496 0xb0418e82fd056e) (w 0xd0c1e64297852e 0xb0608280fd0a36 0x3c17ec3410799 0xb0402f829b001a))))) (q (q (q (q (w 0xcfe32884c9033e 0x3f454c805f0535 0xcfa1c8c6510992 0xa5e06082970896) (w 0x2e5430c810512f5 0x16ec653433f8992 0xc5c10d831b176a 0xf7c225833f062f)) (q (w 0xa841ef83168637 0xc6c1f0826101fa 0xc5e328844b0aea 0x61412782c107dd) (w 0xc6e264844b004a 0x88601282211215 0x18641a0804b10e9 0x25f404f8b9f1532))) (q (q (w 0x93c10d82210726 0xf82110c4c90896 0xc5c110810501fa 0xf8c1ef8092820b) (w 0xa5c0828025035a 0x1a7c46c40938182 0x24c01280c191ae 0xdd400b8852820b)) (q (w 0x10402e401791ea 0x88601383e480bb 0x336214bc04111d5 0x22129c26704a6) (w 0x6143f2431786da 0x288c25e8472867f 0x21fc008862d1a6e 0x18b451186c510f2)))) (q (q (q (w 0x1a3a1b6c87f0022 0x13b41c343978a16 0x18ac08b8b2f0d9a 0xf2e1ae866a870f) (w 0xfee3f680150fdd 0x36a20cc6a101e5 0x25f2239c5cf0732 0x70c66642c18582)) (q (w 0x84610885c288f3 0x121e0e1823903b9 0x2112248c2971201 0x2f3224ac843069e) (w 0x3bc5ec408f811e 0x34c2358c92898b 0x39c08a44cd9696 0x224c00a889489a7))) (q (q (w 0xa26288828889b3 0x452271c2ab1265 0xe8c448411583fa 0x8e4382848683fb) (w 0x1f72243c1eb0386 0x39c031818102ea 0x5d61948111022e 0xaac08886fd0379)) (q (w 0x2dc45882568303 0x3bc16c8180837b 0x12cc00a8415017e 0x232c00a841889cb) (w 0x30a446486650996 0xe8c53888d91122 0x119c07d84a489ef 0x14463248a9689ff)))))) (q (q (q (q (q (w 0x4228dc5250cd5 0x291c24b42ed85da 0x147c07b8187096e 0x20ec67b88470702) (w 0x212c18e89d50ce6 0x3de42a83a3140e 0x215418e89711815 0x132c42380f7108a)) (q (w 0x3de194848f0cca 0x58228ec36f0901 0x4229bc64908be 0x2ec0894577964e) (w 0x18e40b540bb80c2 0x18e407380ea8227 0x211c34f84d482d7 0x135607b885110aa))) (q (q (w 0x55c29283cb013d 0x117c0e68c251762 0xd5c2768cfa82af 0x29044298b3f0022) (w 0x18840a98043097e 0xc4c18e8157108a 0x215426a817f0ffe 0x3dc42880931076)) (q (w 0x109a0a9c1850fc2 0x2154319831d0086 0x17e20abc0f710a2 0x55c422885509ce) (w 0x24c41d80e702a6 0x5fc3ff80f710a2 0x146c5d843cb830a 0x55c42281cd0796)))) (q (q (q (w 0x20ec0c280e702a6 0x1ffc07b88510126 0x1ba049c4d502fe 0xe345e683d51932) (w 0x132404981870a52 0x23a049c44b09aa 0x154c51f41538816 0x1e8c36086010bfe)) (q (w 0x55e05f879b12ee 0x736602814305e5 0x3172068c0d10021 0x1a8442a42f38c52) (w 0x20f4423804110a6 0x273207bc99301ee 0x3dc5fa43cb888e 0x16c41b786988817))) (q (q (w 0xa4c60281cd126e 0xc4c626803f0b32 0x123c26087c701ce 0x24c41d8843030e) (w 0x1a7c42980250262 0xc74205883d10aa 0xf72049c0f710a2 0x89c27984ef01c2)) (q (w 0x20fc3f08043012e 0x614207884d063a 0x1e8c3cd86d512ee 0x210c18e81cd0cb6) (w 0x10e012883b0c42 0xb440e6c9230dfd 0x55c24a88b30f36 0xa4c12880bf18da))))) (q (q (q (q (w 0x267c5fc80111092 0x10c335866d09fa 0x20f4012883b032a 0x12b418e86330d46) (w 0x211431084c91086 0x3dc42880930986 0x214c020884710aa 0x10e07b885117de)) (q (w 0x42049cc1b120d 0x67400840f784ba 0x89e13b8010833b 0x4212ec27b0021) (w 0x9e400841a98352 0x9e6175801084ef 0x4213dc27d0021 0x99c06a427d84fe))) (q (q (w 0x336066801081ab 0x42063c0c70021 0x34c00840cb8196 0x68e0d1801081a7) (w 0x4212cc2590021 0xb94008425b84b6 0xa4e173801084ff 0x6ba0d2c1a50021)) (q (w 0x99c0d941af84ce 0x9d613a80108367 0x42172c2f90021 0x289400842e785ee) (w 0xbde1338a3c85d7 0x4217cca030021 0x27bc008440b93e2 0x12563a88010891f)))) (q (q (q (w 0x4226acae10021 0x2cd400844e7959e 0x154e2c580108a37 0x42152c2a50021) (w 0x274c008458192a2 0x162e4cf80108b07 0x3622c7c267100d 0x99c66040d984ce)) (q (w 0x166e2d380108b27 0x422cfc26719a9 0x2d8400845a195c6 0x16e61338a168b4f) (w 0x422ddcd4f0021 0x321400845bd8f1a 0x176e4cc80108b9b 0x422f1c9ff0021))) (q (q (w 0x2804008454f8a9e 0x17e641480108bd7 0xe2a03fc07f0021 0x3fc008438b84ce) (w 0x17ee133871c81ff 0x5021cec39d0021 0x1674008414184ce 0xd6e1ad80108b3b)) (q (w 0x21a23ec47d0021 0x2c4008408784ce 0x7e00f80108163 0x812300c99b0021) (w 0x99c1d6420584ce 0x18163b78010875b 0x42095c2670255 0x73c00840a18142)))))))) (q (q (q (q (q (q (w 0x14362868010839f 0x4222cc26708b1 0x5c00842c7858e 0xc361868010802f) (w 0x4230dc2670f85 0x99c1b6413d827a 0x46266801086db 0x23ca133c267090d)) (q (w 0xfcc47244878672 0xb3c4dc89ec87e7 0x1a2434585ab09da 0x131418984e2899b) (w 0x190c0a5817f101e 0x19942568a0711da 0x4fc0ba463184e6 0x2fc26888da827f))) (q (q (w 0x12b438686d3027e 0x5dc4078665029a 0x9cc15583a30c62 0x3400482f4827f) (w 0x203400a880e82eb 0xfcc00a88ec82ef 0xbd62648b9e84e7 0x18de259845517b5)) (q (w 0x9fe12d827f04f5 0x1476261845f0a39 0x228a320c5290519 0xd74385889f0d3e) (w 0x191622f8c571142 0x22fa18dc0070635 0x4144ea845f1876 0x132422f8b95074e)))) (q (q (q (w 0x191c18d83908c8f 0x1c2c5888d748637 0xe4462b835d0c8a 0x2c3a323c31b08be) (w 0x1a9418d864518ae 0x1c2c6ba831b0c8a 0x117c62b835d0c8a 0x11340c446458636)) (q (w 0xecc00485250a7e 0x19440b084c90406 0x80e322831b08be 0x1a7c178c2f10ecd) (w 0x80c3b4812d117e 0x191c264845f172a 0xc6e56d88888407 0x3a1d9c45f09ad))) (q (q (w 0x35425484a305c2 0x13243038c3b010e 0xc62170c3b308be 0x1324023810700be) (w 0x12a456c800c8633 0x2ec2322c3950992 0xd0424fc645093e 0x132418c8c3b0902)) (q (w 0x19161d9820308be 0x3c29282e10ced 0x2c058809b0952 0x2ec2170c3b30992) (w 0xb8617086450a56 0x1bca24fc3b3093d 0x127c45f8769030a 0x3242648c430c92))))) (q (q (q (q (w 0x5e418c449f85c2 0x117c17080c9093e 0x1da2064c3b30406 0x32424142038d3e) (w 0x1532064c45f0992 0x2bb43fd805709d6 0x2dc1b042e18d3e 0x2d6457642e185c2)) (q (w 0x53405b870d0da6 0xb8440c891f0ff2 0x95a170c2b70636 0xaac128814d12ea) (w 0x1fdc48e88171236 0x30d2170c2e1110e 0x8440c483618496 0x175c576806d04ee))) (q (q (w 0x14a406e80fb05c2 0x1324283829b0a6e 0x3c254809b168e 0x1414281839109f6) (w 0x3ec17082a50192 0xe4414d853701ba 0x3c25484c90a0e 0x324282850309f6)) (q (w 0xf3c64c822081f7 0x271c083422188fe 0x13241c684a901f6 0xa9622f81610ca2) (w 0x117c110894f07c9 0x132415283eb071a 0x14a422580fb0192 0x241a182fc8443)))) (q (q (q (w 0x3ec2258221001a 0x132406484fb0a06 0x2af425f846e8193 0x142414d40fb901a) (w 0xab4147422189fa 0x3dc18c42a584a2 0x2612170c60d0c32 0x3246198731188e)) (q (w 0xc6600a841485fb 0xece0fa825f0541 0x94c36685571055 0x12fc3108c4518fa) (w 0x26c57b8d1684a7 0x117c0a78a6b0bba 0x281c44f864d0986 0xfac3988d1687d7))) (q (q (w 0xfae4518a07113e 0x281c44f89851a01 0x30cc45044159146 0x2a3c0c1869f0bf6) (w 0x18c13087cd054e 0xdac5ef83bb0686 0x1e8439784150692 0x78444b859918da)) (q (w 0x21cc1bc883d038e 0x37407384a707a6 0x32444884c10c9a 0x14945a6852b100a) (w 0x18cc22f84c309be 0x786503889f1146 0x1b5462281830fcd 0x31b407587a30f9a)))))) (q (q (q (q (q (w 0x18cc06488910982 0x227c1c586231146 0x225a075c1e1140e 0x281c44f859903e6) (w 0x224429280eb03c3 0x117c26184df0192 0x225c057894081d7 0x120c06e88730562)) (q (w 0x12041e984c706de 0x140c0f080eb058e 0x14944518b4d0c66 0x130422f84c309be) (w 0x281c44f80c91122 0x2fe445040eb87d6 0xa9c192869f0592 0x1b6c23c849d0882))) (q (q (w 0x281c44f864d0a8e 0x296c43988a30a56 0x17ec2f7825283c3 0x1a3c3f38cbf05a2) (w 0x345c4eb82890b6e 0x111c31981e1112e 0x296c43980bf0716 0x14a42928b4d1482)) (q (w 0x12fc451852b100a 0x281c44f80eb1126 0x3ac2848d1681d7 0x2d344518a07113e) (w 0x3402075c5290a4a 0x228c503889f0a12 0x7862948525169a 0x228464a823b06b5)))) (q (q (q (w 0x227c07581e10d3e 0x14945a688a3140e 0x972075c83d0a52 0x27cc5a641e18c1a) (w 0xbfc3fb41f38536 0x26bc4bb83fe84a7 0xd7c3e742898c5e 0x1fbc1cb88f4854f)) (q (w 0xb1e16882d705b2 0x3432164c3fd06ed 0x10942f342ff86c6 0x3540d7800f03b2) (w 0x15ac6408029041e 0xd8c304860b184e 0x157c28184030896 0x3204013806e86bf))) (q (q (w 0xd8c0fd8459030e 0x3c1a1406f8abe 0x151c28a810b0052 0x42c03785fc8217) (w 0x100c281850506be 0x3202085c2ff0abe 0xd8c035802708b2 0x42e064810a83f7)) (q (w 0x32a40d781d915a5 0xe941e281fb084a 0x32417f83631272 0x6bc1c7828c835f) (w 0x35a20d7c10b05fe 0x14543b0891b00de 0x3240858363035e 0x19c2af406f94e2))))) (q (q (q (q (w 0x1bc002812b0c36 0x118c23b80d480df 0x1bc24084890c2a 0x13a4006406f86c6) (w 0x163c1a282a700ce 0x33c1c1861508c2 0x33e03783630902 0x42e006843b078d)) (q (w 0x1be0378507019d 0x1bc00f83431a19 0x110c27c401f86c6 0x18542c040cf8216) (w 0x33c00f410b8bf2 0x7e037810b06c6 0x1be14884c510f9 0x60200fc403003d))) (q (q (w 0x133c00f40cf81de 0x14e0298054803f 0x25202ac0cb04b9 0xedc247410b8426) (w 0x76602088f2835f 0x6608881b50031 0xe820fdc0bf082d 0x1924265851108ca)) (q (w 0x14fc09d82948427 0xf7209dc6110942 0xc6214ac5190a42 0xf9c10942a78d42) (w 0xd2c60d4213940e 0x11bc010819b08ae 0x25dc05f824708e2 0x8042b240218f36)))) (w 0x806172868e8337 0x2ce31580b90165 0x123c5091361 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,11073994836),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,990910679572586548),(10,16979255381),(11,9298122889581065871412),(12,413507639679874832168900542484),(13,8120885333),(15,15369674953),(16,34437925917127255576941339574838957011891940401196),(17,126034243265919892595023877),(18,16980123831),(23,257522661258232982507394359334),(24,116561655931021),(25,567633029321879689881552235532509650624565),(30,1139531112919277652),(31,695758875921746175213257023510),(32,2072663),(33,168),(34,299617157098853705930374283272),(35,9076770979996205940871),(39,139103456428220),(40,76473081517828225705246889),(41,9076694405056833142919),(42,959364588171845684),(44,1076487319165960318),(46,139102583791737),(47,1108005919353659542),(50,139103590588585),(55,117659959279639),(61,1207024624592855044),(62,130302598054029),(63,9335165016312028405812),(65,389300641935207681905832873525591345864708),(66,38365811920806453636391324482660539411576364630033),(67,702644564997996597),(69,138555311210682),(70,131402243891334),(71,981903479513071749),(73,32519705018131110293363342434643316903332446371844),(75,84628054328774577925292039),(76,139103590424753),(78,12819341489),(79,127008023060676),(80,127008962437172),(81,9335034403677772824780),(82,8412616123651780976745),(83,9335160511064878801074),(84,1139531665762689197),(85,7181353014),(88,990910679572701236),(89,32522202938429873100103604693471094697913043288093),(90,314471832037259129113675030548),(93,84628054328774577791090693),(94,990910129817403588),(96,138551887863880),(97,1135033563357323369),(98,309511609399492896150295822365),(99,86321663205428),(100,14430150857),(101,117107988783156),(102,86321663090740),(103,37782178881760291212140564),(104,118211795460148),(105,117107988668468),(106,702643465285042229),(108,116558702747701),(109,130857387475110),(111,1787965338030366724),(112,1012719580189823891987524681783),(113,12483698833),(114,136353804779609),(117,1040454123899060288),(118,127008962699465),(120,8052963399303364421297108674666500),(121,16913473660),(122,20937876489859058136833828507609120776),(123,12013690932),(124,1035953267077488745),(125,841863305612371917638380060702),(127,1139531663682142260),(128,8523395679932774604932),(130,106115153993800),(132,125901396811813),(133,586846449257846766231025156228),(137,299616552193149965660466700308),(138,693310502447598725504080216086),(144,389329884951174371177438964367626783047694),(145,314463369556566863255616004127),(146,972894631259168916),(147,76473819383089774087209160),(149,85771907293237),(150,16711868617),(151,84628054328774577791148049),(152,139102919524567),(153,1071983719807115465),(154,96768164405305),(155,1062963875161890992),(157,5091493946537323656627694314643656),(158,127008962355252),(159,75264745926459507545137205),(160,76473007681314534593249333),(161,127008962699471),(162,105565331071033),(165,963856087936049173),(166,1396185707164639263),(167,9076798002144061571207),(168,68916741666351189388239046),(169,8523368657784315363461),(171,933441852196633759156661583925),(176,1108003719927685321),(177,138551351017593),(179,616563056453364185377967079556),(180,68916926151808524284928198),(181,2454458795566284595252288240738321),(182,139102583947348),(183,109963444428887),(184,9335020891778640822448),(185,1139536064413335652),(186,981897982155931678),(187,1139528367697281054),(189,127007486189744),(192,37782178760160352359596052),(197,3434472669205577010997255577311419462680887300),(198,139102651064468),(199,139101979811997),(200,114362968047789),(202,16980222145),(204,139104932765884),(205,107598678058756988312461357),(206,95119098552372),(207,118211393167543),(209,92919806599220),(210,125905424130100),(212,95118292983860),(213,1040449723704950919),(214,138552828133497),(215,9335115465172194926644),(216,1139532214645030940),(217,1026915284114505781),(221,9335115477815639122096),(222,309511608255650645092082040840),(229,1139547059529613432),(230,8458391268880481546256160301793348),(231,589330793846625478553500041268),(232,9076667379610442629286),(235,1071978770998018190),(236,139104865665144),(239,15839125671),(240,135800693096500),(244,1783483730447679532),(248,76473044552275886439604329),(249,539807147055703786364347678784),(250,12483674284),(252,3969701444668359264244805556172129060753260593),(253,84628054382827119369953297),(254,136902620020800),(256,1139540462862049332),(257,657599221734547577),(258,626464456276945927689220825096),(259,37782178742144854137217032),(262,117660697174102),(264,1135037413527748797),(265,136903896260808),(267,972894631258914949),(269,106115691372716),(270,1040457421293019302),(272,1139532216189657287),(273,1135012667737473145),(275,103366039732276),(283,136352864346197),(288,1117010369560707136),(291,16980222140),(295,112713432309933),(297,1117010369560412188),(299,11363757330148387864605),(300,12282388532),(301,12550823988),(302,97867541938228),(305,7748474768760792842387),(306,116561185243166),(307,8523422688883470835765),(308,1139546508028608564),(309,11363464596172608667668),(310,2352920464969117355703745498030100),(311,9335169513865214296184),(313,9335088446873300566118),(314,103914923008052),(315,103366039601204),(316,106115557072948),(317,846774597487591476),(318,103365100077108),(319,842263300809064500),(324,1032469801304868081667202785300),(325,113643491687322916473086008),(326,1117014217918627960),(328,100066162040855),(329,139100906020916),(330,123315119551120690450546719),(331,139103523487844),(333,981902929958609095),(334,104465886920854),(338,93696215663654594907783190),(339,69824827531329),(351,9335092958719869878472),(352,571993588077150698958384193668),(353,38386641791579700494327828),(355,8707827020394528219189),(356,69521647298010223811608708),(357,1139536614974398665),(358,2056441),(359,107598382910852910686052425),(361,549947482372259778042607226537179384807430),(362,1116978477548609557),(368,64987289981191984310894644),(369,9335178530960208158913),(370,139100905775156),(371,139100905906228),(373,103366375276596),(374,106115556941876),(375,139101174472756),(376,7933059298689079607420),(377,93091900066591641499508756),(378,1040449725382860936),(379,105565330546741),(380,1139511321575858228),(381,9334917296341015314576),(382,139102651064508),(385,1139540462862409921),(386,35666558688430239680733215),(388,139104060186781),(390,139101174374452),(392,16710942774),(395,1031444175261311109),(396,8322211925),(397,138550679904310),(398,1376313),(399,108203214782563847118823494),(400,105015642783903),(405,1035953272043544681),(408,1062185198098547110719674097681),(411,702630816807034901),(412,14362288214),(413,9335043411976606220476),(414,1035937873914699881),(415,106115086336028),(416,108311694327940),(417,109411205955716),(419,124804368744580),(422,107599010100150317097787465),(424,8228216230860037439622),(426,11363739317949035880468),(427,139103590490305),(428,136347294294101),(429,139102986289204),(432,129755862540457),(436,139101979672721),(438,59157542396255108832378981830990676021),(439,1031444175731146949),(440,139103053660244),(441,954875284611965060),(442,138552828133500),(446,59489605733910268203474826212166672452),(450,32704756601788517444756623521200286780203114971140),(451,42040648717225507789936767258648018952),(452,139103657705574),(456,968386083561070739),(462,869292596228595764),(463,963883583378350214),(464,1035941177416278150),(465,16711688264),(469,15839076497),(470,4624924244112600568734388795244597),(472,1026935627428962436),(473,9076653868811292082326),(474,1035942826683719814),(478,4340960600095500455215493919711260),(480,118210990489796),(481,139104932757630),(484,314463369556634417250026561567),(485,139103120851149),(492,139103590383803),(493,131407076245695),(496,112709740839044),(498,113809252466820),(500,120406322233476),(503,76170259604968678054133910),(504,37480722203628425615786021),(505,116556286443604),(506,1896090763427758100),(507,462802131894104388263474821567616265535492),(508,309521886043722871594081992733),(509,1139528367697264668),(512,1139528916714799236),(516,1135037413527888044),(517,103363288014900),(521,31133049917344037193621526),(523,10330573038180490182673),(524,138555176247361),(525,130568047225458517709733902),(529,131407076188351),(531,36574359943365022238031892),(534,1787969188669833225),(538,126035128835749417312296977),(539,104465886683271),(546,7969916788280344584325),(558,12618104422856315822099),(565,990910679572848773),(566,1139547607807819828),(567,12544200349672429617172),(569,127008023109798),(570,126456790040604),(573,106115557081140),(574,125908376657972),(579,16644751446),(582,13872496543862660702264),(583,139100905914420),(584,125358687879268),(585,232759326963686729115865628692),(586,1107986125392363572),(587,28413003779752412733161480),(588,1130522268155822230),(593,999917878962077846),(596,118211393167510),(597,9335034404227125969097),(600,120960776331471),(602,819742003734659205),(611,8523368657785120546951),(614,5132068656566866215977299596615709),(617,10330573028834574327816),(618,1031422181135917108),(619,117112082899145),(620,1139528367697559616),(621,126035128804232467466305562),(622,1121513419298078877),(623,1040450275608510671),(624,26598581893041405596696584),(625,35666558584841950558601236),(626,391859901187940405),(627,124807187562548),(629,1391643072659619848),(635,2039880),(639,9076798002144061153427),(640,39382618891470494255621747568169001028),(646,7121267466852214210612),(647,76472970778817538450620616),(653,968361341596360756),(654,8449599697538193727694),(657,1035927981531652233),(659,74357461126311749398634631),(662,12617996333166656798751),(665,99135754586078869688205317),(674,1040437629076996246),(676,15436906723),(678,11363757365882650009629),(679,8449563658843757813812),(680,68627683121560512525266279196591964182),(681,8412688192242478899252),(688,16980418779),(689,99136381775375726545518600),(691,129756265054383),(692,1076479072627450006),(694,107598235323386772274618404),(696,762647537207484560066054889492),(699,103366039478324),(701,1139548709937578153),(703,118209782268051),(705,139104999415860),(706,314468205850267250514920595478),(709,1139548159443738676),(713,64080447956946829586268213),(717,135802303840308),(718,139102986395700),(719,864795044049289269),(720,9335183005420361007156),(721,2150158273491347520844867620093956),(722,567042432419825985219523575880),(723,9076667382909313032244),(724,131407076245678),(726,9298194951023394496617),(727,1639378441399271468),(732,85767611654165),(733,1031427681043161140),(734,1139531664957014068),(736,9298194966416557285481),(737,1135037413527748780),(739,8486403093895547002934),(741,1648378493358686254),(742,9113723013288842002484),(746,131407076188334),(747,999917878962077875),(749,103364630306868),(750,74357129233564148096352388),(753,9187509989583680249908),(757,139098758209588),(760,139103052660764),(766,16913006713),(768,117110606028852),(770,9076662876008936013876),(792,616568798629556324294751346741),(795,1531292598621872157),(800,9150589484787306242168),(809,1108007568553976006),(814,74357645706351824906617007),(819,122609909473438),(825,16711868629),(829,1393954483208468545276599381456186535232176150),(840,136352864346199),(852,139103590269085),(854,38386641651953267430907912),(855,657599221734514753),(858,1823994134176776196),(859,1842008532686258180),(860,9924825742699498405954),(861,14499618272979467206722),(862,1032474637598514425730978979908),(863,11400358069474808725516),(864,3547445),(865,136352327213109),(871,3449113),(873,3514649),(874,3547417),(876,3416349),(879,3547421),(882,3514655),(883,3547423),(887,981897982156128310),(890,981897982156275784),(891,1819512527466643500),(892,3088693),(899,38386641791564856886026269),(903,3547447),(905,7969961830873688367239),(911,93090424349583742872231965),(912,139102919516314),(913,84930507212178157044432951),(918,3481929),(919,3514697),(920,139102651064453),(921,1026930674659663941),(922,14610298737421724516418),(923,126035018231867610875183154),(925,136347764326487),(927,1026900988382969956),(928,900800198816596040),(929,954843394345042004),(931,139102986444974),(932,309521886043736398337828888605),(934,3514709),(938,15973605552),(940,3514711),(942,864771401797632064),(943,13872496536165005320245),(944,139103590449316),(946,103366958002694580072947734),(947,1134987379439861884),(949,963850593599782998),(952,3449189),(953,3481957),(956,3383655),(958,3449191),(959,16711139412),(965,819735405523927094),(968,1035908187637710950),(969,1139531116745236680),(978,968374537145360519),(979,1117012568181407864),(981,3416445),(986,3383679),(987,139102986289309),(992,12618104421207048380447),(1000,968361341193584766),(1002,16980295806),(1007,1139547059999326328),(1016,36573252918026624395632669),(1039,11437512786193771020319),(1043,120960709157065),(1045,1032468592268291441402105470996),(1046,136352394838046),(1063,9076770979996205637767),(1069,118760746287240),(1074,36573252940545723184889876),(1095,74357461301979076927676551),(1102,128452648465125391567962180),(1109,36574359943365023043649589),(1119,1116972980930379896),(1160,126034243319974085320441909),(1169,3416421),(1171,1387155418501275701),(1172,139103590695076),(1173,3383639),(1175,3383607),(1179,626461740326408911024217202788),(1189,1117002668415320073),(1190,105015575683230),(1196,139103590703292),(1197,1067469668241670228),(1198,139104798736604),(1200,138546787123230),(1202,136350113136704),(1203,136347495432222),(1208,4685864854622809874461),(1211,3416405),(1212,11363739315200122454036),(1215,1139536613296578748),(1218,139102651064516),(1220,106115355779241),(1222,139103590645948),(1224,262470492037476332793191841836),(1225,2040023),(1226,972887478728573000),(1230,106115624304809),(1234,16643973207),(1239,3416373),(1241,139101979771037),(1243,103064062361404433429315613),(1248,2231322579063310946033274303594518),(1250,3088725),(1252,139104194699472),(1255,9224480048822248685746),(1258,2039991),(1262,106114214838408),(1265,1031448573777617060),(1266,9076816018191838306482),(1268,21103969179244283185913056284169977878),(1270,12544240884268099248157),(1283,2040039),(1284,8412616123095850721344),(1285,1135037963283595468),(1290,102762421305909871135760404),(1292,106115489980583),(1294,16711139400),(1295,1135037963283333292),(1301,13208332683068834390054),(1306,139104060407869),(1312,4685869358222370316319),(1317,139101979844796),(1320,3210116313280453992468),(1321,287229897655069168272557654036),(1322,287229897655069168270275936264),(1323,139104999669917),(1325,1040437078246555702),(1328,954875284611965093),(1332,9224480046622218576019),(1333,1108007568553975958),(1336,2040009),(1337,121510330089500),(1339,972895731307806868),(1340,85770363379733),(1342,12618144960200697258015),(1344,819740899793092629),(1349,2150128559605231334346751075393563),(1350,27808540860936797097721864),(1352,1116998269227999352),(1353,2109620689267213655184984040980488),(1357,9150553435095270719608),(1360,139103590645956),(1362,6896583826352857004366684597256212),(1365,1107994922022486151),(1367,287233222348656069942127542292),(1370,85837127803408787481796628),(1372,108505593847455487841943602),(1375,139103724937380),(1377,534852968530387162199607001220),(1378,386578382959305066761281567924922548912145),(1379,138552693170293),(1381,1135023662853726292),(1385,15973556400),(1391,1026930674659958889),(1394,108203214782563847118823462),(1399,2924825),(1401,116558702747783),(1404,139101174472878),(1412,8412616104406569263134),(1413,8412616117600708796470),(1414,8412670170691841892436),(1422,9298185943824139755625),(1425,126456051982423),(1430,10367484548974702526484),(1431,27808540860936799379423240),(1438,10330573044777560039443),(1439,2352987321590326536416801969135636),(1446,981897982156210240),(1447,119860593524862),(1449,3137817),(1452,1261083215968518164),(1454,9298127387684947132540),(1455,136354877857879),(1458,107598678076773038438522948),(1460,37480722217145821701881900),(1463,71637267500358471861739718),(1464,108312969494662),(1467,1026940575633997924),(1479,869298094457880751),(1481,614085362838499057492575682680),(1489,68916741670855888258367620),(1494,564566552341255224669725327508),(1495,609133602681357536392912289938),(1496,122060556378313),(1497,8412697195593711812805),(1505,120960776274015),(1519,1067478469435760772),(1521,99139259408901681300668424),(1528,981901280825409620),(1532,139105000005852),(1535,125908041703600),(1536,16711876819),(1537,4990042280206309504225034221305990),(1542,129757876101284),(1543,9076770979996407218326),(1555,135805055565988),(1556,2040021),(1557,12214804599),(1559,21103888044648668034536139977004335124),(1560,2576158208575276859684587399536660),(1561,139104060350652),(1562,15839338672),(1563,8449626715836416032917),(1564,76473671809139382561579140),(1565,990910679573217413),(1566,27808540860936799379439636),(1574,10330573038180490199057),(1575,93091900089111838659616788),(1576,122060556394697),(1578,72241804197143180798927044),(1590,13872496543862660726837),(1592,93090424349583742737989661),(1595,124825059259460919809736759),(1601,255046176938117856474140295190),(1603,136353804632183),(1610,16980222128),(1611,999917878961823879),(1612,999917878961578119),(1618,8486529194685113376822),(1622,136905774579814),(1628,1139536613766340777),(1629,139103590490288),(1631,139104060407987),(1633,136353669652553),(1634,15436030071),(1637,116558701961237),(1638,1108012517094187174),(1640,549710667369995835210221011076),(1649,9076694401208206639236),(1658,139103590645924),(1665,125357278396444),(1672,1135043454063018049),(1678,9150337241971252297848),(1681,1035947774888738918),(1683,105557411479580),(1693,122060556402769),(1695,107598678058758090038738980),(1696,1035937327917416615),(1700,12483698857),(1714,136347831435329),(1717,136352394838044),(1718,9150454324015550668885),(1722,138555109081153),(1723,129756131041456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfe3af86f912f1 0x5c2089c2b10225 0x215407c824b0726 0xd5c096891d0192) (w 0x61453c8110868b 0xd1424687a30daa 0x23a415884bf01ce 0xa0448e881b1856)) (q (w 0x1f540bf812d0192 0xd2e00a820c868b 0x2dba1afc77d063d 0x26741b08ad30846) (w 0xadc18e830d05de 0x128218ec3570896 0x1a3c30386110a62 0xccc52543618d12))) (q (q (w 0x27e04f85b7186a 0xd8e26481310955 0x2dba1bbc94d0669 0x13241b18439071a) (w 0x1c25a43838192 0x53407d8816800f 0x1b343658977125e 0xf541a48057021a)) (q (w 0x1fc1558ccb079a 0x119c09681611586 0x1c20083830016 0x5fc06e818509da) (w 0x10e42548827030e 0xa042db8363071a 0x2e26480c9068a 0x209c1b0868305c5)))) (q (q (q (w 0x2c264838d0872 0xd8c284830280ff 0x197a005c00b00fe 0x1740ec407f827e) (w 0xe9c00584f701f7 0x219424988f28017 0x2c1688c2901ca 0x5fc140806f0556)) (q (w 0x58611c8042827f 0x24bc14781b50466 0x44427186cb0602 0x19bc64380e503ea) (w 0x30cc34581990b7e 0x10a4037813f0333 0xa0428985290856 0x5fc15582510016))) (q (q (w 0xa040cc42398a0a 0xaac28282510016 0x321c07280188333 0xccc57c8c290466) (w 0xa040378199065e 0x5fc15582510016 0x1cc404384a28033 0x108420f841d0032)) (q (w 0x14140c282390a7e 0x10f45e14019815e 0x184422f868b027e 0x2c05780190a1e) (w 0x259a00cc50507be 0x219448e88f30586 0x1040a5413f8556 0xb4461480e5027e))))) (q (q (q (q (w 0x114c22f868b00de 0x5fc00c84830c22 0x2c1948281030a 0x130c0ec40198a0a) (w 0x130c02e801909a2 0x264c47f40198032 0x20b4520891c80bb 0x4fe00588e5046e)) (q (w 0x264c03f414b8032 0x1c1c4744199802a 0x236c1fd84b70032 0x640cc8993030a) (w 0x13dc0cc82650296 0x9920a5c0190296 0x61466541998032 0x188c2cc81990226))) (q (q (w 0x66600c814b0982 0x66433a895b0611 0x2afc46f42338032 0x44c3f885970326) (w 0x188c1198ccb0fda 0x66446e814b0982 0x66600c82650032 0x24dc119c43d1971)) (q (w 0x5fc3e28063008a 0x64005854b030e 0x130431186390556 0x8e60cc80bf0296) (w 0x248c2ad809707ed 0x55c0cb86d512ee 0x123417f87a30f36 0x20544088b09069e)))) (q (q (q (w 0x130431186390556 0x103c11c817f017e 0x25e0a581990016 0xcac05285cf0ea9) (w 0x166449b8233032f 0x44c0a580190016 0x13040cc80bf012e 0x164a04bc14b0c46)) (q (w 0x25c46484bf02fe 0x2c14080190296 0x2364520880a8033 0x325204bc17f0016) (w 0x169437a80a5814a 0x232c22f84c30262 0x30a446a414b8082 0x12fc04b414b8296))) (q (q (w 0x54465899311aa 0x64005814b1192 0x52e1338746812f 0x32542cc8b7709fa) (w 0x6404b80430496 0x92c64a800b00a2 0x158469140518086 0x92c64a80510656)) (q (w 0x10c2cb80190016 0x19414b4051812e 0x5040528bb28333 0x6644c284c30262) (w 0x2c2cc804300a2 0x10a028c0970032 0x165434389090af6 0x1e9c47f8bdf0152)))))) (q (q (q (q (q (w 0x130c33981310282 0x29628289850e62 0x2a63d38a071a45 0x13f4109814b1211) (w 0x25c02885950152 0x92c64a800b0032 0x52e028805d0086 0x19b464a831706e5)) (q (w 0x1f7c34380991542 0x2940a589930b62 0x2c00c809700a2 0x5dc3838630812f) (w 0x197c25683fb0786 0x1994614817f030a 0x14404b81d9012e 0x10403f88f280a3))) (q (q (w 0x25e29287a680ff 0x1d1c098823d04dd 0x643ef813f0986 0x1fe03f899300fe) (w 0x2322052c6551985 0xd52052c0a5097e 0x63c34782d11996 0x1e8c36085090b6e)) (q (w 0xab400580a50cb6 0x1fc02886230c72 0x20340a688e8827f 0x156a01ecbf1007a) (w 0x202c408834f02ae 0x16ac089879b1246 0x2fc005868f131a 0x1e8c360892705a2)))) (q (q (q (w 0x188c31c82ad0cb6 0x5d20a5c07f00a2 0x640a584fd0226 0x2fc03f862300a2) (w 0x1c3c09f803d02fe 0x2c052865b0f46 0x188c31c80510032 0x143a01ec07f055a)) (q (w 0x130c0988141032a 0xf4020820d08be 0x6600c800b00fe 0x10401ecc2911e5) (w 0x1fe2a78b0c80a3 0x10a09fc31311d1 0x61c08a407f80fe 0x45646489931986))) (q (q (w 0x45401f813f04c9 0x1fc15888c91986 0xbbc0b6899311ca 0x99203fc00b0032) (w 0x3ea03fc07f01ce 0xd0207dc07f1852 0x130c52580b1008e 0x184407d89850e62)) (q (w 0x1fc282858b0c0e 0x4ea03fc01905de 0x1844303852909be 0x17741a884988163) (w 0x11c004800f0686 0x181c30880b10b6e 0x2c140858b0d1e 0x11e098801905de))))) (q (q (q (q (w 0x41c66840b18a62 0x3ee0068009001e 0x41e07b82ef04ed 0x45617782690949) (w 0x15a408a824b0bcd 0x6423381070136 0x142405880fb087a 0xa040058131008e)) (q (w 0xe6c2eb82768137 0xbbc04d80d707ca 0x142c03f84690032 0x11c28480b101f6) (w 0x26e140800b0262 0x15a406bc30d0bcd 0x3ec21e809b000e 0x6400582810162))) (q (q (w 0x5fc02385090262 0x1c450c81e2800f 0xe742bb898901fe 0x162c57986130cde) (w 0x6140c385390b7a 0x1fc00c846905de 0x1e02180070016 0x72c00585e30085)) (q (w 0x1fc23480190696 0x18c5494047800e 0x89c0c381930fa6 0xd3c2ca84cd0c26) (w 0x1bc1fd804702e6 0x281c476817f030a 0xd2c46581cb097a 0x1fc2348015000e)))) (q (q (q (w 0xa04005801905de 0x295c26683fa800f 0x281c32a82730b2a 0x30a402088db059a) (w 0x121a005cc2902e6 0xe12005c00b0082 0x27b450a806109e6 0x1de4397874d022e)) (q (w 0x1ddc3b687750daa 0x2e41a785430b2a 0x35240ef81dc8033 0xb3c2b685ab0326) (w 0x236c2ca85430032 0x45038c2911da 0x225415788ef0502 0x1fbc2478487000e))) (q (q (w 0xb94149804111d6 0x30a444f400b8016 0x5f43e9404789b2 0x203c01986cd03f6) (w 0xaa41a78643060a 0x26dc3f7407f8b2a 0x1fc276850b08de 0x10446d834f017e)) (q (w 0x5cc0e58a0704e6 0x1c02382a900a2 0x10419c800b04a2 0x1a2c52581268017) (w 0x236a023c5050676 0xce400584bd007a 0xf6021800b8082 0x29da028c1a10085))))))) (q (q (q (q (q (q (w 0x16ec021407f804e 0x2c60e380428137 0x21f207dc595059d 0x1f4a07fc87b0036) (w 0x1c0c36981fb0756 0x178c25e82c7124e 0x2c2d8806511b6 0xabc02184f7074e)) (q (w 0x21f2005c007112a 0x21f2005c00b13aa 0x1e6a032c007004a 0x2c24341078512) (w 0x49e0d18042822b 0x10a09dc1e50085 0x724021413f833a 0x52e0d280428283))) (q (q (w 0x10a0b6c1db0085 0x169c02141738386 0x10c1258bfe82eb 0x15f41d48b6482ef) (w 0x6564ee8042831f 0x10a0ccc2450429 0x10a0cec2590f4a 0x4fc17541a1838a)) (q (w 0x94003878a8347 0x70e0208766834b 0x70e0e182f10ed5 0x1d9c0d286af0eb9) (w 0x6944c987a6834b 0x1d9c1f481c30146 0x2a051c3e507c2 0x18dc18c41a58082)))) (q (q (q (w 0x716154871e8387 0x8020e3c6390549 0x9640e841c98a16 0x5c606481708397) (w 0x7ea0abc5ed02ad 0x12f407041d1897a 0x76e154826c81c3 0x6ba0b5c4c102d5)) (q (w 0x12bc33d41af8d0a 0xc64313859508aa 0x90c02141df869e 0x7ee124804283cb) (w 0x10a100c24b0085 0x754021420d849a 0x84e11d804283ab 0x10a036c06d0085))) (q (q (w 0x6fc021406780ce 0x7060e08042837f 0x10a0d3c1a70085 0x774021406b80d6) (w 0x10e0f1804283bb 0xca0f1c5950999 0x12f40594033897a 0x8560a5856e8167)) (q (w 0x22fa101c2030145 0x1632119c2031326 0x1a9445f42398162 0x8e632782388477) (w 0x1212121c203117d 0x35412183411802 0x1372124c185048b 0x8ec1a082451802))))) (q (q (q (q (w 0x8ee05182490eba 0x8ee11d84d10485 0xaac121c9d50f15 0x2754528878a848b) (w 0x1dac1d18381048a 0x8ec3a180bf0466 0x33a122ca070f22 0x8cc3b584b3017e)) (q (w 0x28c11d874305b2 0x28e122875d0486 0x1d0c119801b0ed5 0x28c45f401b8476) (w 0x3bc0ef401b8036 0x275439f878b0147 0xd045388741042a 0x281c3c8801b068e))) (q (q (w 0x287c10781dc8037 0x8ce2e281b50bc2 0x22fc00d8c290e85 0x6c4c9876a8037) (w 0x80e101801b917e 0x16b211dc0b102d9 0x58a10ecb1d043a 0x90e03380430402)) (q (w 0x90a122c2010445 0x1440b642438342 0x86c111424983ca 0x9240fa825f00a6) (w 0x151c026891f199a 0x2c742d6821d0c9e 0xa8a029c1a10486 0x333412481f504be)))) (q (q (q (w 0x5b2111c64f0a8e 0x88c5ae81a7048a 0x17640ee4223923e 0x2d74014802b0ae6) (w 0x151402881dc8487 0x15fc10142458402 0x9142fe42498052 0x10941cf82230486)) (q (w 0x87432785470b12 0x58a10ecb1d0b5a 0x58e10e83a7020a 0x58a10ec44b05e9) (w 0xb5455a405380a6 0x84c0fa41638fee 0xb64627422383ca 0x3941c0852c8487))) (q (q (w 0x25a072c8d511e6 0x1c843d340978a52 0x1a842f4891b0b6e 0x2f622f80bc848b) (w 0x92e3eb820d0bd1 0x9364958a7d1239 0x16420bbc44702ed 0x4a413142298452)) (q (w 0x74e42781d28253 0x21a12fcc03181d 0x1c4c00d40879876 0x117c12f401b99c6) (w 0x1360268c0e84bf 0x13203fc02b00fd 0x2c4021404d8092 0xa7c04e81dc84c7)))))) (q (q (q (q (q (w 0x9960c98226813b 0x86a09bc41d026d 0x2e40894267827e 0x34fc1be83f084d3) (w 0x41a136c54301f6 0x41e32a8c6d0d86 0x652137c2b102d5 0x4ea0d0c0670342)) (q (w 0x70402581f5027e 0xa5e09f81dc84e7 0xafa152c2b70089 0x16c40dd898d12fe) (w 0x5cc66640998132 0x3400782028377 0x142427e80098012 0x24a464a8a60801b))) (q (q (w 0xb1430782230ad6 0x3e2d8898d17f2 0xafc662833d0515 0xad419b82890f36) (w 0x88c1ec829305a2 0x142c006843d0bd2 0x236425d800f09da 0xa2e2d886a311d2)) (q (w 0x12a404787d10311 0x84c2d485d50d52 0x32ec09889c9041a 0xa2c264844b01da) (w 0x1a8c19480410672 0x1fec2d581c8811f 0x248c01980b301f6 0x1e8c3cd86d512ee)))) (q (q (q (w 0x243446282b9091a 0x27b2059ccc50d46 0x1fec15c848d138a 0x331435184ed0a16) (w 0x2b7c39989030166 0x2272059c6a311b2 0x28542f4874b0b56 0x17cc2fa8451041a)) (q (w 0x1e6c20b848d0fb6 0x1a8c05f80330d9a 0xa2e15c84bb0c42 0x15042f085010bcd) (w 0x17440dd821301b6 0xa2c1ad42a982e6 0x193425d86210552 0x1a8c46c80410672))) (q (q (w 0x222c3cd875e8517 0x2c40ea86bd044e 0x11cc2d586850c2e 0x19342ef85870bce) (w 0x16421e839909da 0xa2c28484fd001a 0x1ccc56f84bb0166 0x240c020833911b2)) (q (w 0x84c2d440598d46 0x16dc059cd770bbe 0x112c4138b4f03ab 0x23a402c84c90262) (w 0x1a8c04780410672 0x142411081508517 0x112c264828b055b 0x1a8c474808f00b2))))) (q (q (q (q (w 0xbea145c0410672 0x177c1e585d10a56 0x5440b480910d1e 0xe4c10e8b6f0bd2) (w 0x164264844b0516 0xca435188e9011e 0x220202cc0410672 0x18d431c8899004a)) (q (w 0x24616d8020811f 0x224c003802510f5 0xb441a488aa82d3 0x2fc15b898d0ae2) (w 0xdf40cd8b68843b 0x244407d846f08ae 0x225c5048aa50a86 0x248c3bc872f043a))) (q (q (w 0x1e643d086c112ee 0x2fc63687a30f36 0x22343108675056e 0x2d320cdc8910b2e) (w 0x257465f83ed014e 0x1e142d581ff0b5e 0x248c07080fb0ada 0x196c3d1879b0daa)) (q (w 0x188433a8873028a 0x3862a18597111a 0x2d342db82130cb9 0x3843288259014e) (w 0x1640b480410672 0x248c07d40a786b6 0x1a1c1df85ab0e56 0x2d343e6866d00c6)))) (q (q (q (w 0x29c218844708a2 0x29e2cb805902d2 0x10ba070c2230bc9 0x125414f849b045a) (w 0x5140df865104b2 0x3ec491879b091a 0x12c42e980e10b56 0x28240538529087a)) (q (w 0x16740078549112e 0x22642cb819b06b6 0x5a402083391122 0x29e0528cc500b2) (w 0x21fc2d58a351221 0x25dc491821d06da 0x31b43d1879b0d82 0x75a0cdc879056e))) (q (q (w 0x18c116856306f2 0x1dd43e5872f066a 0x14a42e980fb030e 0x1a3c43f86ef0b56) (w 0x19b411e898d048e 0x66c2c5835b05de 0x9443c85c71102 0xce405280a7000e)) (q (w 0x331402c81690082 0x25dc4f68020814f 0x31b4083879b05b6 0x165c25d8621056e) (w 0x256449440218172 0x34fa083c14b035e 0x1d2c309877304ca 0x28240d789ed03c6)))))))) (q (q (q (q (q (q (q (w 0x165c0108107112e 0x226c44888990362 0x1640b48621111a 0x10f420784ed198a) (w 0x242010c0a7001a 0x1e6c4bb828913da 0x24631082b718da 0x1a040d7c1370941)) (q (w 0x14e40f186070c22 0x244177810710fe 0x22043f28a810402 0x29400088790b8e) (w 0x8400380250156 0x342078529087a 0x331405384ed0a16 0x1640b480410672))) (q (q (w 0x1e6c0ab81cc8043 0x16644558c6d05a2 0xadc00788971412 0x12ec45186330c42) (w 0x29e02c81691122 0x2862d880a1039d 0x225c50485990551 0x29c1ad85d10142)) (q (w 0x5a431088910976 0xce4010864d00b2 0x8a421740a18082 0x1bbc294843d0732) (w 0x183c33685d1048e 0x66c2c5835b05de 0x2640528c2b1616 0x5a40508007004a)))) (q (q (q (w 0xce4010864d00b2 0x166404840998082 0x22440d888970c66 0x13b444688a31136) (w 0x2443f240a1814a 0x2ac0008c2b10f2 0x2840038025032e 0x13b402c81690b72)) (q (w 0x29420782bf0a16 0x1040108099001a 0xac452d80da8123 0x16644bb879b091a) (w 0x6c444b863313da 0x35c27688a31122 0x10f42e783990122 0x8404c800d057e))) (q (q (w 0x1640b480410672 0x2cc0758c508043 0x4c402c8b4d0b6e 0x10419c84c9104e) (w 0x752048c0210896 0x209c0488363013e 0x8422580410672 0x51410281068123)) (q (w 0x67c0a880570692 0x5a425f81f30782 0x142426481310896 0xce4010800d0442) (w 0x26604880590082 0x27e29485cf0265 0x2a0418e8ca5084d 0x264003802506ae))))) (q (q (q (q (w 0x12a406e809f198a 0x1324048850b001a 0xce402c81690042 0x13404a40218082) (w 0x8942a981890406 0x3842d482310b3e 0x1a1c29581550cde 0xec41e5840712ba)) (q (w 0x12c41b7850f17be 0x14140c6845f05fa 0x4c44c287310192 0x10419c80210986) (w 0x624071836880b3 0x2f7c343866f0a1e 0x14ac0c6804702aa 0x137c1b783b10a7e))) (q (q (w 0x324098845f00b2 0x141426189850e62 0x16602083390042 0xbf417786230549) (w 0x63405781f1011e 0x1f2c03184c10652 0x840648879030e 0xce402c8007004a)) (q (w 0x187c152408f8082 0x11c585887f05de 0x23c26f836f1856 0x21e43e584c100c6) (w 0x1640038025030e 0x3244c280af0262 0x8422f818d0986 0x1ea010c0410672)))) (q (q (q (w 0x52408f801d0d72 0x47c0494047828e 0x19f40a48147003a 0x1dcc1be8d3f16ca) (w 0x1d2c36f87790e5a 0x189c237874f0e8a 0x1dcc1a6401d8a86 0x2e44f6874b003a)) (q (w 0x842fe401d8a86 0x23e205807080b3 0x772048c0b70301 0x354092409384e6) (w 0x84061409984c2 0x28601081ac813f 0x2960108acb11d1 0xc6a053c0210181))) (q (q (w 0x44c40d40b38042 0x1f6a060c69f14f2 0xfc62640c3830e 0x20643ec831301ce) (w 0x29c2608021123e 0x5ac3ed40d58562 0x35430e869f1036 0xac4053817f030e)) (q (w 0x61c3ec40d580b2 0x27c06a80b281af 0x1fe409780d681ab 0x31b43d186d5030a) (w 0x16401084c1056e 0x35e04f8cc5014e 0x6143fd812f0185 0xadc06b869f00b2)))))) (q (q (q (q (q (w 0x27c63687a30daa 0x30e66280a70982 0x2e3c10d813f0a19 0x19441008175066a) (w 0x30c01080d5002e 0x99c17540d780b2 0x3861008175066a 0x26c48187330039)) (q (w 0x29432884f502ea 0x130404f8cc50142 0x243448b88c5014e 0x5fc40d81850ff6) (w 0x1a7c02c80c301aa 0x10dc0b6401d81ae 0x34c0658203037e 0x974197833308f6))) (q (q (w 0x742348003044e 0x30c12c80d70d3e 0x4ea00ec05901aa 0x27e2b983730056) (w 0x39c18980b709c5 0xca40c289610ff2 0x18cc05384c100b2 0x112061c021123e)) (q (w 0x14c02b87f9016e 0x22240588263030a 0x7402c82010186 0xadc05384c10c46) (w 0x116010891f0c66 0x24bc0b681b5038d 0x15340de86fb00ae 0x81a029c251056e)))) (q (q (q (w 0x61c3fd87db00c6 0x1640598251030a 0x1a7c15b80a70982 0x2dc27040c3808a) (w 0x15c3fd819305ba 0x2c40ca818503ba 0x7402c82010186 0x1a7c15b80a70982)) (q (w 0x52c58e4045808a 0x31340da803f03ba 0xac407383130d5a 0x23a01fc0630982) (w 0x9640ba82630356 0x61c3ec803f1112 0x5c0bf864d1032 0x740538021123e))) (q (q (w 0xfe02280590402 0x774015814100e1 0x151c0a582150276 0x2c414b81ca8057) (w 0x2b7c137888b0c9e 0x206c0c387db0056 0xfc30e869f02fe 0x11400e80a70402)) (q (w 0x290440c401d80b2 0xb74432402b923e 0x1a7c40d87fb01ce 0x29466584bf0056) (w 0x414059817f030a 0x16400e83a70042 0x206438387f88057 0x804029403f923e))))) (q (q (q (q (w 0x1a7c00187fb00de 0x32419c84b9007e 0x741d381050166 0x8402c818502fe) (w 0x1fe2015c02b08d2 0x2b1c194896104d2 0x41405980a5097e 0x61400e83a70042)) (q (w 0x5fc56380c100b2 0x41405980a5097e 0x61400e83a70042 0x8ac23d403f80b2) (w 0x52c17081dd044e 0xe9c08285c102ee 0x179c01580a102fe 0x7422580590402))) (q (q (w 0x74a022c03f0042 0xd24229822b184e 0x52c61e8a5303ba 0x29e407c80e709ea) (w 0x11434f881b0ff6 0x2840bf84c9158e 0x2cc15880a5097e 0x61401583a7020a)) (q (w 0x112c02c82010bce 0xfe01f8021003a 0xfc076839316dd 0x112c02c8201186a) (w 0xfe00e80a10992 0x1ac101847b0c01 0x77409d804b0456 0x112c10085e70006)))) (q (q (q (w 0x16401080170d3e 0xfc06484690056 0x83c09d401d803a 0xb9c0d140218412) (w 0x7ec036813a8057 0x7d412d825c807f 0x4f40a581bb186e 0x5cc02140458a8e)) (q (w 0x127422240538426 0x23e12d89e480b3 0x1440cc80310ae5 0x64c3b040318b6a) (w 0x20ac13588ff0692 0x1464d780bf1222 0xbf2050c3210765 0x2394052c18d02aa))) (q (q (w 0x24744c98d111326 0x88c64a40a79326 0x12c43d389b305d2 0x60c3eb40b38262) (w 0x1eda060c2b303a2 0x13c484864d0376 0x14401982d10b2a 0x23fc1a780c10d9a)) (q (w 0x12b426488d5001e 0x13b423482b30166 0x264c6888993014e 0x3252019c993123a) (w 0x25c6ba8189041a 0x22053c3290a56 0x30e1e581310962 0x264c01980a71aea))))))) (q (q (q (q (q (q (w 0x1cc35f40d589da 0x20410c809505a6 0x912039c2d702ca 0x148419680730232) (w 0x15c37087150616 0x7443eb820d08a2 0x103c02d8b3d0d6a 0x45c03080df0e6a)) (q (w 0x246c02886cd0222 0x22f415980b705ae 0x37c3df86a7121e 0x1f5c030817d102e) (w 0x23fc08881d1022e 0x246c028800f0d9a 0x235427784f309ea 0x12b426184c911ca))) (q (q (w 0xacc16b88bd01aa 0x264c01987f7016e 0x21c241403389da 0x1ce0b08b8e80b7) (w 0x221a040c64d111d 0x1472012c007004a 0x3342043c5250a52 0x30ec241805b0256)) (q (w 0x239426184b108be 0x246c27687f709ea 0x614019889f004a 0x16e1d38033113e) (w 0x2aaa06ac3a9063d 0x97c60780050132 0x101405e40998ca2 0x1fdc27a88e50bd2)))) (q (q (q (w 0x804012891b09da 0x25c2238033113e 0xcc44f818500b6 0x3246b688e480b7) (w 0x235206bc0251236 0xcc44f80d700b6 0x13ac17940339326 0x16e16e80b70556)) (q (w 0x1324254805f0011 0x16e073805a80bf 0x1bec497814d12cd 0x9448d825104ae) (w 0x35ac48e82ab113e 0x1fc09d40d7913e 0x2c409a407f834e 0xee41468d3a81c7))) (q (q (w 0x16ac2ac8555026e 0x1eac396826b0cfe 0x23fc36686d1135e 0x3741bc807f021a) (w 0xcc53586531726 0x194446a82010c52 0x6143fb82dd016e 0x9448d80d7110e)) (q (w 0x61c4a584c308be 0x10cc20d40eb913e 0x2a2c0c580ed86fe 0x1a5418a815f00ee) (w 0x8c04281470292 0x1b5436786d9135e 0x2dc314810d0d9a 0x6441f740f985ba))))) (q (q (q (q (w 0xfb447f80f901ba 0x190404b8535010e 0x1f5c4a580eb0a26 0xcc0bf8187102e) (w 0x235410088bd121e 0x35c44381850fee 0x227c012891b0cd2 0xa24366812e81d7)) (q (w 0xcc07588e51986 0x1fdc16e80b711aa 0x1f5c012891b030a 0x15e2075c89f030e) (w 0x1b9c3bc80830d26 0xcd43d987a90602 0x1024108867f03ee 0x14fc1ef81370b56))) (q (q (w 0xe8431d85430b2a 0x38c47f8909076a 0x3741bc801300fe 0x29ac329814f1726) (w 0x194446a88bd121e 0x61c3eb81850fee 0x9448d86690402 0x130c22f817f102e)) (q (w 0x2a2c07686b48027 0x57c08d80770dee 0x52434a830f062a 0x1b640118085028e) (w 0xb7436686d50d9e 0x1de43b8818e8047 0x6d433f87a90f5e 0x9c206816d0b56)))) (q (q (q (w 0x11ac10b836b005a 0x18ec2a185951536 0x18a401989090132 0x19a43fb82dd11aa) (w 0x38c038402d8986 0x1fe2618263098e 0xb406e8023021d 0xfb447f807f0132)) (q (w 0x190404b8535010e 0xcc26180130a26 0x235431488bd121e 0x9448d82dd016e) (w 0x8040c387d71296 0x5fc40b81850fee 0x227c06b888701d6 0x11bc084867e8027))) (q (q (w 0x26bc4bb87ab04e2 0x43c52a86cd0c06 0x82c04f40238c52 0x3741f780310b6a) (w 0x61410081770046 0x17dc2aa82708047 0x1724219869d077e 0x1e406f81e90e6a)) (q (w 0x56c0ae807500ee 0x5240b1867f023a 0x1cb43d8810f028e 0x1b5436086df0f6a) (w 0x1d3c3a2874b0e9a 0x8c47f89ed069e 0x205c00988e51986 0x243c019866902fe)))))) (q (q (q (q (q (w 0x2dc46a8629117a 0x252c012891b05ba 0x6143fb81870fae 0x247444f80d7110e) (w 0x247433483f88027 0x246c44382510556 0x16ac06488e5004a 0x80461a81850fee)) (q (w 0x216a011c89f0026 0x80c035813b16e2 0x3f412783ee805b 0x8c0d0802d0722) (w 0x80400984c9030a 0x1292009c89f004a 0x130c39883ad014e 0x8e00988e508be))) (q (q (w 0x130c28280870185 0x10f40e8824a8063 0x3c02887df0d9a 0x16c401888e51986) (w 0x14646a80130566 0x1d648e86a10025 0x1fdc16b80511ae9 0x141461c40518026)) (q (w 0x23940118731130a 0x1ec2ca8b648047 0x10b411d86c71212 0x83444382550326) (w 0x714638826b0292 0x15c4a5806100c6 0x2cbc36086df0ee6 0x27b41a7874f0e96)))) (q (q (q (w 0x235415988bd046e 0x18631682d7016e 0x8c03ac0751235 0x1fdc02888ff00c2) (w 0x3a011c0130066 0x8c03a850b014a 0xd3c59680c080a3 0x2944728cc3017e)) (q (w 0x23fc03a80130066 0x8e46a802300a2 0xf5c2b9844d00f9 0x1ac1b381a70072) (w 0xb2c30a8b928067 0x194454d805f014e 0xcc01184c90026 0x8c06480d90992))) (q (q (w 0x221c18381da8067 0x18bc65d8033046a 0x1fdc06488e5017e 0xce011891d0026) (w 0x4c464a829b02e1 0xab462840398992 0x8340c4852b00a3 0xca422580330072)) (q (w 0x8c26480c90026 0xe4c0a9403380ea 0x132428580b280c3 0x3444019802300d7) (w 0x4e4c98013123a 0x8e0ee85230275 0x23ca019c94b021d 0x24203ac0130e76))))) (q (q (q (q (w 0x934365407785ba 0x61c3fb80b70066 0x205c0748909030a 0x235400988f312ca) (w 0x87c0904079913e 0x1b5c3c485cb03ce 0x1f0422e869d01e2 0x1b943ac87bd0176)) (q (w 0x31dc386870f0d96 0x1dc189814d06f6 0x19a407482ab0246 0x124293407b8a3e) (w 0x61c0ee802900e2 0x221c32780b104c6 0x15d448e89a500f6 0x4c479820100f2))) (q (q (w 0x9448d8965102e 0x1d22014c8d5113e 0x2d4c34e404988aa 0xcd402b8301021e) (w 0xd742e182110042 0x239400f84cf18aa 0x3a4334851f0092 0x23cc5af80251236)) (q (w 0x171461a85ab0026 0x804014844b0bce 0x227c0c287f7016e 0x8648e8965102e) (w 0x7c0ee820f0365 0x124c47280b101c6 0x1dc16e8049110e 0x246c33480e9016e)))) (q (q (q (w 0x205c48e851f004a 0x16ac00988f312ca 0xa40108201186a 0x8644f8d6b113e) (w 0x15c0b68d4107a9 0x29a2014c88700b6 0xa642d483e70116 0x68419a81dd005a)) (q (w 0x7ac0f6820f0052 0x15241ae85c30422 0x246c4b2881718aa 0x1fdc00f84ad004a) (w 0x30d425988e5030a 0x227c22582010bce 0x4c47980210d22 0x221c05881dc8053))) (q (q (w 0xf8c2e1820f016a 0x24741468bb10a5e 0x80461a802902f6 0x7c3148965102e) (w 0x6143fb82dd016e 0x8434884b311ca 0x9448d801311e6 0x359403a401f913e)) (q (w 0x47c26d401f803e 0x4c0d240218a2e 0x30a40b44029803e 0x7c0d280f28093) (w 0x2c47a405b8026 0x236c614801e80eb 0x5fc40740778026 0x249c37d892f029a))))))))) (q (q (q (q (q (q (q (q (w 0x1dc009889511ee 0x1e416e83bc80f3 0x23dc234807510fa 0x4c44a83a3097a) (w 0x7c4ea8077003e 0x7c00980750d42 0x3ca03bc01311ee 0x33a024c01f0092)) (q (w 0x61466587ed05ba 0x12dc26889d510f6 0x7c03b83a30cca 0x1e4614889280f3) (w 0x2202024c01f0092 0xb7427a80cf155e 0x12cc05f83190c5e 0xcd418084e280f3))) (q (q (w 0x2fc18c80cf05a2 0xa4403c833f0966 0x27545038b2302fe 0x1dc00f83a30402) (w 0x9440628d2680f3 0x1dc259831910e6 0xf24451407b85ee 0x12cc43982f700f6)) (q (w 0x2754024807900ee 0x14144ae4049803e 0x104c2f840798cbe 0x16c403c8389001e) (w 0x7c5038013007a 0xe9c03b80ef0092 0x120c05780ce801f 0x32b420987fb0a0e)))) (q (q (q (w 0x134432f860b0d42 0xb6403b80ef003e 0x1a8447440798092 0x3c079807900f7) (w 0x59a007c01f0092 0x1e605780b714e6 0x282c62a8365019e 0x23644f1844b09ae)) (q (w 0x182430586a10006 0x281c00984d10cbe 0xb6433a801f00ee 0x1ec024407d8092) (w 0x3e007805b00fa 0xf540b682130ba9 0x1b4c14781b516b2 0x90c37d8703125e))) (q (q (w 0x282c62a836500f2 0x23644f1844b09ae 0x182430586a10006 0x12415980130cbe) (w 0x94400f8a071646 0x3c25b84ad01de 0x3e02d867500ee 0x3c024807b00b5)) (q (w 0x1240148418801f 0x2754007801f1116 0xa9c03b400f803e 0x222a009c00f0092) (w 0x1dc024800f09ca 0x3e00f89d50026 0x4e18c8c2910f5 0xc646148a711191))))) (q (q (q (q (w 0x3a428f8496803f 0x12622480088053 0x3a02dc01502d1 0x19444a400f803a) (w 0x8340ee406591ea 0x30a03bc1b50fb6 0x6ba03cc4c30a0a 0x2600482110a52)) (q (w 0x1ee11c86150581 0x179a032c04100c9 0x194402f407d8402 0x6fc192405f8206) (w 0x119c2bf81290542 0x23a03fc65104c2 0x19cc48d4083801e 0x33d2018c031003a))) (q (q (w 0x762043c00f0296 0x22e00e891b0062 0xc40d2408f81e6 0x2f8a018c08f0116) (w 0x11ea045c0db0862 0x325c2cd816d02c2 0x23e007814f1932 0x8622d84f10041)) (q (w 0x15600780f700a9 0x11f409d8d1d03b9 0x3c0a580550402 0x35940184055913e) (w 0xc600e8055003a 0xc4c28f872309a5 0x5fc014881680ab 0x134433280308053)))) (q (q (q (w 0x24bc2a840318062 0x176c20582028123 0x30da04cc00f05da 0x139c09d809900ce) (w 0xc4176820104fa 0x41a04cc00f0296 0x3c043800d087a 0x2960078226813f)) (q (w 0x6a2053c00f04b9 0x3c13b40b3801e 0x2de0078278816b 0x9f205dc00f04f5) (w 0x3c06540bf801e 0x30e00780d28183 0xaea062c00f01ed 0x3c12c40cb801e))) (q (q (w 0x34e007825a819f 0x9d206bc00f0525 0x3c17240d9801e 0x37e00782f881b7) (w 0x123a071c00f08f5 0x3c24a40eb801e 0x3c600784d481db 0x154a07bc00f0a35)) (q (w 0x3c2bb40f9801e 0x426007846c820b 0x1682089c00f0b35 0x3c2c14119801e) (w 0x47e00785cc823b 0x1672090c00f0bd5 0x3c1ad4123801e 0x34600780d0824b)))))) (q (q (q (q (q (w 0x1812094c00f0c01 0x3c00b412b801e 0x4be007813c802f 0x42063c00f018d) (w 0x3c0664011801e 0x4ce007827e819b 0x52a09ac00f03c1 0x3c0e44137801e)) (q (w 0x49e0078126827b 0xaa04dc00f0135 0x3c049402b801e 0x41e00781068127) (w 0x672070c00f01c1 0x3c0ba413f801e 0x3e00780448293 0x21c1b8843d020d))) (q (q (w 0x246a022c03111ce 0x1a844c9809f003a 0x27e00e891c810f 0x2a2043c993010e) (w 0x30340fa85b30106 0x4bc0a1864d0376 0x20e09b89090a8e 0x112054c0cd0405)) (q (w 0xc41ba8115002a 0x47c32f40158d42 0x52022c1370062 0x29c448e4015810e) (w 0x21c022891c810f 0x77200ac01d002a 0x80403e80230456 0x175c01380f08047)))) (q (q (q (w 0x11441da80710a7a 0x25c011804b0896 0x5dc2ba81dd0276 0x7444f80830402) (w 0x12e4c98015026e 0x112038c313167d 0xc4120804594e2 0x15c27a8a548107)) (q (w 0xd64348845500af 0x4ec12982d50896 0x8c47988e501de 0x4dc02282010132) (w 0x21e018800706ea 0x12c00e85750106 0x281c1204083802a 0xb5402b40cd9132))) (q (q (w 0x80404c813b04a6 0x11543138031026e 0x23cc07788f30966 0x1c1ba83a70746) (w 0x7401883f3019a 0x21c08f800e80af 0x33402b8031026e 0x12c00e80310106)) (q (w 0x114443400f802a 0x3c018804b01fe 0x12e079891a801f 0x242202bc99311c9) (w 0x7444f40839326 0x38c0df81dc810f 0x264c04340998402 0x3c04d86510292))))) (q (q (q (q (w 0x26412040f1802a 0x26c09b8031008a 0x3e0788015001e 0x5604a843f0091) (w 0xc6319863f110d 0x11609481050405 0x12606080c30405 0x2560618127014d)) (q (w 0x80c06080fd0255 0x1944067813f012a 0x80c05983208133 0x33c08180f70542) (w 0x80a04dc13f0ca2 0x2fa059c12101be 0x7040ca40c1824e 0x52402240df80ce))) (q (q (w 0x1160678651027e 0x4a410180c30181 0x19c0a081948183 0x2a606380a881e3) (w 0x3c406f82c907a1 0x8040028067072a 0x16541364067801e 0xca063c7790e5a)) (q (w 0x23408540df815e 0x179c03385e9024e 0x804036844f007e 0x6fc191829c807f) (w 0x23602088a080db 0x270200bc0171235 0x150c2ca8c830466 0x1242078c00f0702)))) (q (q (q (w 0x112c02840f7801e 0x14600780790992 0x88c294800d0245 0x17201cc03900a2) (w 0x14600788eb003a 0x1a84028848b01ed 0x23744b88d0280bb 0x225c0bf88111852)) (q (w 0x7447f805100ba 0x70c681405d801e 0x225c3b2875312ee 0x237415780ef08aa) (w 0x275425684d110fe 0x1745388665119a 0x7447f8a0711f2 0x159a028c00f00a2))) (q (q (w 0x8fc075800d0d0a 0x112c03e405d81d6 0x3de05b837680fb 0x3c22f80f9175d) (w 0x17e1e5805e820f 0x15fc08c80b1139d 0x414101846701fa 0x33c328813f0056)) (q (w 0x49c099402b801e 0x2a401682030446 0x42c07e807e8217 0xe4c03d40fd8152) (w 0x18622584c900c2 0x1ee264813f01f9 0x12461d84fb1759 0x14ac040810109be))))))) (q (q (q (q (q (q (w 0x20600784c308be 0x2244ae804d0029 0x101c02481890426 0x143c3c980eb17be) (w 0x1cc44c2818d0a0a 0x117c26180d105fa 0x313200ac00f0072 0x24243eb80fb15de)) (q (w 0x181c2d581bb0306 0x47409e87b7009e 0xe446a850b01b6 0x207a027c04b1326) (w 0x25dc4978a150c06 0xb5408886cd0d96 0x544728cc3009e 0x2354003815901ce))) (q (q (w 0x5602589930072 0xe44c9817d1295 0x17fc20881f8809f 0xcb450a83bf0776) (w 0x25dc491872d0e2e 0x1b4436982d109de 0x45c1c38b2f0d9a 0x2e4315834f009e)) (q (w 0x1e43fb88e51986 0x5440b852b02f2 0x12c4c9803911aa 0x14418382810002) (w 0x227a03cc01d0c7e 0x1c03c80898212 0x31a003c01d0096 0x13bc279863b0032)))) (q (q (q (w 0x30f448486cb0da2 0xd3c06e82a90222 0x3b43fb862b05aa 0x3ac06d88e51986) (w 0x221c328802b0132 0x264c01c88bd11aa 0x66194804b00a2 0x12a400680ed0249)) (q (w 0xd405d400d8ca2 0x91c14d83cf006e 0xd626481310896 0x1746288059012d) (w 0x3454d8069006a 0x4b4264806b0312 0x17a006c0cf0096 0x1324443800d0a56))) (q (q (w 0x4b4012804b025a 0x264c012400d8096 0x1c05580190112 0x23ca003c01d0096) (w 0xe4025400b8016 0x5cc04585e68033 0x1cb409282130ba2 0x45c59786d109da)) (q (w 0x239466182d5069e 0x205c0408179009e 0x23542ca80151212 0x9444f863f0032) (w 0x27200ac9930096 0x3ac02980b10492 0x1654015813f1212 0x221c46a80cf0ca2))))) (q (q (q (q (w 0x1c4c98015001a 0x74028804b0016 0x24241af8084800f 0xfb41bc83930a26) (w 0x10242e18b6f18a2 0x3dc61a85c50fae 0x19d4100807d007e 0x243c14080010c7e)) (q (w 0x1fdc27a844b0992 0xc4c06488e5030a 0x2e007817f102e 0x5fc16a881701ce) (w 0x2394350889f030a 0x1a84003400d8192 0x144c3da869c802b 0x179429f86cb0b8a))) (q (q (w 0x2bc5ef83b1021a 0x117c05e84830022 0x2b1200cc00f0986 0x2442ae81b70cfa) (w 0x1b3436586d91246 0x2940578193021a 0x150c04a80e31746 0x242430685c50ba6)) (q (w 0x103c26f81070bca 0xa3432084090a76 0x1f5c4a5801909da 0x19d422f84c3030e) (w 0x431f86250cd2 0xa0410080f7121e 0x6143fb831301ce 0xd6007817f102e)))) (q (q (q (w 0x330c16a84f500e1 0x205c3fb803511ca 0x2354312817f030a 0x1440068015113e) (w 0x2cba006c007003a 0x264c0064035869e 0x2a6c03f8202801b 0x2a4201bc13f0152)) (q (w 0xe600e8007030a 0x52403e80730b51 0x13e0308651033e 0xd2029c6a1113e) (w 0x239466182d509ea 0x13ec00440358fee 0x30c00882170666 0x130c07c801b020a))) (q (q (w 0x61c4a5803508be 0x14c46a86a1113e 0x221c06786510072 0x1c33a801d00a2) (w 0x264c9800f001a 0x144c42d83f50109 0x1f5c29f83ed080a 0x10242e182d509ea)) (q (w 0x112c61a88e5007e 0x243c33a80c90992 0x8043fb8817117a 0xa3400c400d801e) (w 0x173c0c3894b006a 0x3446a85950106 0x19d410080f7143e 0x227c18980e70cd2)))))) (q (q (q (q (q (w 0x205c01888870d42 0x252c01a400d801e 0x61c027804511aa 0x3600686a1113e) (w 0xe4006817f1521 0x240288007003a 0x61444a40099326 0x2252006c009002a)) (q (w 0x1c200ac17f0d42 0x134446d84f50172 0x18944078665095a 0x275443e8051000e) (w 0x343f7801d11e6 0x2400380150012 0x2609f80b2800f 0xae4157804b110e))) (q (q (w 0x22840048144801b 0x1a840c2800d113e 0x1792004c185010e 0x12c41d88bdf07b6) (w 0x3c06484c3017a 0x5040268042801b 0x35469f40158c9a 0x1b54491877d0066)) (q (w 0x663de87b90f76 0x19f435b811b028d 0x34fc2ae829506a6 0x189436c8923086a) (w 0xcc44c8401b8a86 0x1b7c562867d05be 0xebc69f87770eea 0x6dc01986250752)))) (q (q (q (w 0x1b343bd8ae5063e 0x6434e85190036 0x17141178327057a 0x103c04785e50326) (w 0xa3432084090a76 0x243c2ba800d09da 0xc400487f7117a 0x3dc40b831301ce)) (q (w 0x9448d86250cd2 0x80419a81870fae 0xec44382af113e 0x3040028ba3015e) (w 0x3c064845f0986 0x1400a8082800b 0xabc44f82010182 0x23a002c4c3110e))) (q (q (w 0x2545d1820301b2 0x3e422f8baf0c1a 0x2f7c2f4400d801e 0x14d405e8011002b) (w 0x2654002800d0c82 0x227c10084c30192 0x160078887055e 0x1d3c36a81870065)) (q (w 0x2c46a823713da 0x1402b82d509ea 0x39c44f80251236 0x243fb8887055e) (w 0x9c0b64005902e 0x3b454d8127014e 0xac0758213037e 0x2632880cf0096))))) (q (q (q (q (w 0x2e32880e11522 0x1c028801d000a 0x221c3508008800b 0x5fc00e889f055e) (w 0x162438007000a 0xd34031867d008d 0x43c1be80fb0ada 0x1b7c3bc872d0ee6)) (q (w 0x1d3c3a2874b0daa 0x1bc05c84f508de 0x6140bf87ef101e 0x236c157834f112a) (w 0x150c25684d110fa 0x1d446589d50c76 0x23b433288ad11de 0x14503899314e2))) (q (q (w 0x272002c00700a2 0x165405f89090162 0xdc05488d5024e 0x194404d813f00f6) (w 0x227c1578887019e 0x3640564009830a 0x7bc1178139066a 0xe4c2ea849d0046)) (q (w 0x170c5b78c5107c6 0x30d406284670812 0x13242258067005a 0x80407b8a1f0192) (w 0x5405e400d801e 0x41c14680950a6a 0xd3c5464011801e 0x239466182d509ea)))) (q (q (q (w 0x130c00840158fee 0x61c069894b002a 0x19342e785d103ea 0x3446a85950106) (w 0x80448d80f7143e 0xabc073889f004a 0x3c0048817110e 0x13fc01640098016)) (q (w 0x7942ca88d50992 0x1b405880a11212 0x194409f81030546 0x227c1578887019e) (w 0x74004852b02fe 0x264c002800700a2 0x23b42ca88ca800f 0x1c2438a0714e2))) (q (q (w 0x232002c051000a 0x1e2458065002e 0x1a84004c0410095 0x2ec2005c005003a) (w 0x17a420485c30cce 0x252a006c00f0896 0x343488055030e 0x19d4245828101ee)) (q (w 0x25c447282010012 0x6143fb817f102e 0x3405b80c08023 0x56100817f0342) (w 0x23544a583810051 0x193c48480150d22 0x44443818701c2 0x1fdc40b897111ca)))))))) (q (q (q (q (q (w 0x2c44f818502fe 0x122c00e80090cea 0xf400f4009800a 0x2754245801301e6) (w 0x77c43c4011801e 0x4e4ea831110f6 0xfcc449820101e1 0x70c23a8898802f)) (q (w 0x31dc3a2801703be 0x20340ef88128033 0x147c18980188037 0x4c35081fd0036) (w 0x195450380510522 0x199426884ad14e2 0x24008867513aa 0x1a840084019800a))) (q (q (w 0x21ca00fc0050012 0x7f406688930146 0x134400c817f003e 0x144538866513aa) (w 0x2600480050916 0xa1c1428ab91455 0x6622a854303be 0x5fc10080f70019)) (q (w 0xd342d18736801b 0xa0c0dc80210a66 0x16143a987290eda 0xe04072824d1906) (w 0x18f424585430b2a 0x243c02886250cd2 0x147c46a869101de 0x37c05a401f800a)))) (q (q (q (w 0x7d43de80d30daa 0x17142e8869d01c6 0x7c4848a1f030e 0x3dc348851f0626) (w 0x80400687f7102e 0x227c077818502fe 0x19d4334801d110e 0x431e848b000e)) (q (w 0x3c00280090016 0x7e15880fe801b 0x12cc16a84f5185d 0xa4400f88e5102e) (w 0x6140bf862504a6 0x3402d824106ea 0x1431e848b00a2 0x1aea006c00b0012))) (q (q (w 0x16143a98021086a 0x24242a1859501ca 0x235428f80e90fae 0x1fdc40b81870c9e) (w 0x38400a816f0e22 0x227c065818502fe 0x19d400e890f117a 0x142458051000e)) (q (w 0x34140800b0012 0xb5427a8c30800f 0x7447288170966 0x6140bf862504a6) (w 0x1c02d824106ea 0x1431e848b00a2 0x6444940078016 0x3624580cd10e6))))) (q (q (w 0xc4c2e289e9002d 0x4c00d8a1f0a3e 0x5fc100829101ee 0x189425684d1001a) (w 0x7f44ea86750cd2 0x195453880110cca 0x240058007140e 0x3c002863d00a2)) (q (w 0x3d2003c09f000b 0x24a004c00500c6 0x12407580d70426 0x247c32f81350226) (w 0x5c005000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,11073994836),(2,127),(3,248),(4,2535556246633138598867308193693713),(5,14295531644),(7,229),(23,257522661258232982507394359334),(59,90168409514000),(81,3800484190580992712759),(112,16510361783),(825,16711868629),(959,16711139412),(1225,2040023),(1258,2039991),(1283,2040039),(1294,16711139400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x360028a1d000d 0x12dc017800900ed 0x3bc00685950702 0x2434000867311ee) (w 0xabc4818007140e 0x23a4001800b1116 0x240a000c00f000a 0x23da001c005001e)) (q (w 0x281c48689930146 0x144458003000a 0x1c000800d0007 0x14451800713aa) (w 0x143bf80068003 0xc32580e0800b 0x140068001000e 0x0))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h64 h80 h81 h92 h112 h116 h120 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3964,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z300,Z4058,Z300,Z300⟩,Z1341,(R Z2164 u122 122),Z3192⟩,⟨⟨Z556,Z4146,Z556,Z556⟩,Z1553,Z2365,Z3568⟩,⟨(R u80 Z817 80),Z1773,Z2632,Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u101 Z1988 101),(R u57 Z2949 57)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1390 u92 92),Z2217,(R u64 Z3268 64)⟩,⟨(R Z643 u5 5),Z1591,Z2402,Z3637⟩,⟨Z922,Z1814,(R u37 (R u21 Z2720 21) 37),Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4021 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1219,(R u112 Z2048 112),(R u57 Z3013 57)⟩,⟨⟨Z476,Z4099,Z476,Z476⟩,(R u85 Z1478 85),(R u12 Z2243 12),Z3339⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z2488,Z3688⟩,⟨Z968,Z1845,Z2799,Z3891⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4039,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u121 Z1277 121),(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u12 Z515 12),Z4118,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1527,(R u101 Z2311 101),Z3462⟩,⟨(R Z746 u16 16),Z1751,Z2565,Z3746⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1890 101),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,Z1362,(R Z2169 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z560 u76 76),Z4151,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1562,(R u112 Z2369 112),Z3574⟩,⟨(R u80 (R Z824 u76 76) 80),Z1785,(R Z2642 u116 116),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z449 65),Z4081,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1395,Z2221,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨Z650,Z1606,(R u112 Z2413 112),Z3652⟩,⟨Z926,Z1820,(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4026 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1225,(R u120 Z2053 120),(R u121 Z3028 121)⟩,⟨⟨Z492,Z4103,Z492,Z492⟩,(R u85 Z1488 85),(R u112 Z2254 112),Z3410⟩,⟨(R Z697 u16 16),Z1712,(R Z2537 u81 81),Z3710⟩,⟨Z972,Z1855,Z2826,Z3901⟩⟩,⟨⟨⟨Z180,Z4044,Z180,Z180⟩,Z1296,Z2117,(R u57 Z3106 57)⟩,⟨⟨(R u12 Z519 12),(R Z4123 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1536,(R u101 Z2322 101),Z3488⟩,⟨Z750,Z1755,Z2577,Z3763⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3973,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R u80 Z396 80),Z4067,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1366,Z2192,(R u64 Z3214 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4157,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1570,Z2375,Z3582⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,Z2646,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),Z2011,Z2999⟩,⟨⟨(R u12 Z460 12),Z4087,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u12 Z1404 12),Z2226,Z3321⟩,⟨Z660,(R u80 Z1640 80),(R u112 (R u80 Z2465 80) 112),Z3661⟩,⟨(R Z932 u81 81),Z1828,(R u120 Z2790 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4031 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R u120 (R u112 Z2057 112) 120),(R u121 Z3041 121)⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,Z1500,(R u112 Z2261 112),Z3436⟩,⟨Z704,Z1727,Z2548,Z3716⟩,⟨(R Z985 u81 81),(R Z1867 u116 116),(R u120 Z2839 120),Z3907⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4049 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1313,Z2140,(R u121 Z3150 121)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,Z1541,Z2339,Z3505⟩,⟨Z763,Z1759,(R Z2592 u122 122),Z3778⟩,⟨(R u85 Z1068 85),(R u37 Z1908 37),(R u57 Z2918 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1132 21),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨Z429,Z4072,Z429,Z429⟩,Z1385,Z2196,Z3227⟩,⟨⟨Z618,(R Z4161 u127 127),Z618,Z618⟩,Z1582,Z2398,Z3619⟩,⟨(R Z904 u20 20),Z1808,Z2661,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4017 u20 20),Z87,Z87⟩,Z1213,(R u112 Z2042 112),(R u57 Z3003 57)⟩,⟨⟨(R u12 Z472 12),Z4092,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u12 Z1413 12),(R u12 Z2233 12),Z3328⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1666 1) 37),(R u112 (R u80 Z2474 80) 112),Z3668⟩,⟨Z956,Z1841,(R u120 Z2794 120),Z3882⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4035,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u121 Z1265 121),(R u57 Z2074 57),(R u64 Z3070 64)⟩,⟨⟨(R Z508 u76 76),(R Z4113 u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1513,(R u37 Z2287 37),Z3452⟩,⟨Z724,Z1734,Z2560,Z3722⟩,⟨Z1027,(R u37 Z1874 37),(R u120 Z2889 120),Z3916⟩⟩,⟨⟨⟨Z262,Z4053,Z262,Z262⟩,(R (R Z1337 u92 92) u122 122),Z2148,(R u64 Z3162 64)⟩,⟨⟨Z550,Z4141,Z550,Z550⟩,Z1545,(R Z2353 u48 48),Z3525⟩,⟨(R u112 (R u80 Z807 80) 112),Z1765,Z2615,Z3784⟩,⟨(R u21 Z1080 21),(R u37 Z1915 37),(R u57 Z2923 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3965,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1086 21),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z305,Z4059,Z305,Z305⟩,Z1343,(R Z2166 u122 122),Z3194⟩,⟨⟨Z557,(R Z4147 u127 127),Z557,Z557⟩,Z1557,(R u112 Z2366 112),Z3569⟩,⟨(R u112 (R u80 Z818 80) 112),Z1774,Z2636,Z3810⟩⟩,⟨⟨⟨Z61,Z3987,Z61,Z61⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),(R Z4078 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1391 u92 92),Z2218,(R u64 Z3271 64)⟩,⟨(R Z644 u5 5),Z1596,(R Z2406 u48 48),Z3641⟩,⟨Z923,Z1815,(R u101 (R u85 Z2736 85) 101),Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4022 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1221 120),(R u120 Z2049 120),(R u57 Z3014 57)⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,(R u85 Z1481 85),(R u112 Z2250 112),Z3341⟩,⟨Z681,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3694⟩,⟨Z969,Z1848,Z2804,Z3896⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4040,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u121 Z1280 121),(R u121 Z2100 121),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u12 Z516 12),Z4119,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1530,(R u101 Z2316 101),Z3463⟩,⟨(R Z747 u16 16),Z1752,Z2566,Z3749⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),(R Z4064 u127 127),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1363,Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 Z573 12),Z4152,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1563,(R u112 Z2371 112),Z3577⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,(R Z2643 u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u57 Z2954 57)⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u12 Z1397 12),Z2222,Z3317⟩,⟨Z651,(R u64 Z1610 64),(R u112 Z2415 112),Z3653⟩,⟨Z927,Z1821,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1226 120),(R u120 (R u112 Z2054 112) 120),(R u121 Z3029 121)⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,(R u85 Z1490 85),(R u112 Z2255 112),Z3432⟩,⟨(R u80 Z700 80),Z1723,Z2541,Z3712⟩,⟨Z980,Z1857,(R Z2829 u56 56),Z3902⟩⟩,⟨⟨⟨Z183,Z4045,Z183,Z183⟩,Z1309,Z2135,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z520 12),Z4125,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1537,Z2325,Z3491⟩,⟨(R u80 Z751 80),Z1756,(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨(R u80 Z397 80),Z4068,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1367,Z2193,(R u64 Z3219 64)⟩,⟨⟨(R u12 Z589 12),Z4158,(R u12 Z589 12),(R u12 Z589 12)⟩,Z1572,Z2382,Z3613⟩,⟨Z883,Z1799,Z2649,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4011,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,Z2018,(R u57 Z3000 57)⟩,⟨⟨(R u12 Z463 12),Z4088,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u12 Z1406 12),(R u12 Z2227 12),Z3322⟩,⟨Z663,(R u80 Z1646 80),(R u112 (R u80 Z2468 80) 112),Z3663⟩,⟨(R Z934 u81 81),Z1834,(R u120 Z2791 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),Z2064,(R Z3050 u127 127)⟩,⟨⟨Z505,Z4109,Z505,Z505⟩,Z1501,Z2263,Z3437⟩,⟨Z707,Z1728,Z2551,Z3718⟩,⟨(R Z988 u81 81),(R Z1868 u116 116),(R u120 Z2842 120),Z3908⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,Z1314,Z2141,(R Z3155 u127 127)⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,Z1542,Z2347,Z3506⟩,⟨Z776,Z1760,(R (R Z2593 u116 116) u122 122),Z3780⟩,⟨(R u85 Z1073 85),(R u37 Z1910 37),(R u57 Z2920 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3980 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),Z1983,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1387,Z2205,Z3231⟩,⟨⟨Z619,Z4165,Z619,Z619⟩,Z1584,Z2399,Z3620⟩,⟨(R Z906 u20 20),Z1809,(R u37 (R u21 Z2710 21) 37),Z3859⟩⟩,⟨⟨⟨Z88,(R Z4018 u20 20),Z88,Z88⟩,(R u120 Z1215 120),(R u120 Z2043 120),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z473 12),Z4093,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1416 u20 20),Z2237,Z3330⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R u112 (R u80 Z2476 80) 112),Z3670⟩,⟨(R Z957 u20 20),Z1842,(R u120 Z2795 120),Z3883⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4036,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u121 Z1268 121),(R u57 Z2076 57),Z3076⟩,⟨⟨(R Z511 u76 76),Z4114,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1517,Z2299,Z3454⟩,⟨Z736,Z1735,Z2562,Z3724⟩,⟨(R Z1036 u92 92),(R u37 Z1878 37),(R u120 Z2895 120),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4054,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1338 u92 92) u122 122),Z2156,(R u64 Z3172 64)⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,Z1546,(R u112 Z2356 112),Z3563⟩,⟨(R u80 Z811 80),Z1770,Z2616,Z3786⟩,⟨(R u21 Z1081 21),Z1931,(R u57 Z2924 57),(R Z3960 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u57 Z2929 57)⟩,⟨⟨Z308,Z4060,Z308,Z308⟩,Z1344,(R Z2167 u122 122),Z3204⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,Z1559,(R u112 Z2367 112),Z3570⟩,⟨(R u112 (R u80 Z819 80) 112),Z1775,Z2639,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u57 Z2951 57)⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1392 u92 92),Z2219,(R u64 Z3277 64)⟩,⟨Z645,(R Z1603 u127 127),(R u112 Z2409 112),Z3644⟩,⟨Z924,Z1817,(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1223 120),Z2050,(R u57 Z3015 57)⟩,⟨⟨Z478,(R Z4101 u127 127),Z478,Z478⟩,(R u85 Z1482 85),Z2251,Z3372⟩,⟨(R Z692 u16 16),(R u101 (R u65 Z1703 65) 101),Z2511,Z3707⟩,⟨Z970,Z1851,Z2806,Z3897⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,(R Z1282 u81 81),(R u121 Z2102 121),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z517 12),Z4121,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1532,(R u101 Z2317 101),Z3465⟩,⟨(R Z748 u16 16),Z1753,Z2567,Z3752⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),Z1957,(R u121 Z2938 121)⟩,⟨⟨(R Z352 u69 69),Z4065,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1364,Z2188,(R Z3209 u122 122)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4153 u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1565,Z2372,Z3578⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R Z2644 u116 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R u57 Z2955 57)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1398,Z2223,Z3318⟩,⟨Z656,(R Z1627 u16 16),(R u112 Z2417 112),Z3656⟩,⟨Z929,Z1822,Z2770,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1227 120),(R u112 Z2055 112),(R u121 Z3039 121)⟩,⟨⟨Z502,Z4106,Z502,Z502⟩,(R u85 Z1493 85),Z2257,Z3433⟩,⟨(R u80 Z701 80),Z1724,Z2544,Z3713⟩,⟨Z982,(R Z1865 u116 116),(R Z2830 u56 56),Z3903⟩⟩,⟨⟨⟨Z186,Z4047,Z186,Z186⟩,Z1311,Z2138,(R u121 Z3137 121)⟩,⟨⟨(R u12 Z521 12),Z4126,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1538,Z2329,Z3495⟩,⟨(R u80 Z752 80),Z1757,(R (R Z2589 u116 116) u122 122),Z3775⟩,⟨(R u85 Z1062 85),Z1905,(R u57 Z2916 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,Z1379,Z2194,(R u64 Z3220 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4159,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,Z1573,Z2394,Z3615⟩,⟨Z901,Z1800,Z2650,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2024,(R u57 Z3001 57)⟩,⟨⟨(R u12 Z470 12),Z4089,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1407,Z2231,Z3325⟩,⟨(R Z665 u69 69),(R (R Z1654 u92 92) u128 128),(R u112 (R u80 Z2470 80) 112),Z3665⟩,⟨Z936,Z1839,(R u120 Z2792 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4033 u20 20) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),(R u57 Z2067 57),Z3052⟩,⟨⟨(R Z506 u76 76),Z4111,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1511,(R u112 Z2266 112),Z3439⟩,⟨(R u80 Z709 80),Z1729,Z2554,Z3719⟩,⟨Z1016,(R Z1869 u116 116),(R Z2858 u127 127),Z3912⟩⟩,⟨⟨⟨Z258,Z4051,Z258,Z258⟩,Z1331,Z2142,Z3158⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,Z1543,Z2348,Z3521⟩,⟨(R u80 Z805 80),Z1761,Z2594,Z3782⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u57 Z2921 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3981 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1388 u92 92),Z2214,Z3237⟩,⟨⟨Z621,(R Z4166 u127 127),Z621,Z621⟩,Z1585,Z2400,Z3632⟩,⟨Z920,Z1811,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4019 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1217 120),(R u120 (R u112 Z2045 112) 120),(R u57 Z3011 57)⟩,⟨⟨(R u12 Z474 12),Z4097,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1447,(R u12 Z2238 12),Z3331⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),(R u112 (R u80 Z2479 80) 112),Z3672⟩,⟨(R Z959 u20 20),Z1843,Z2796,Z3886⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4037,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1519,(R u101 Z2304 101),Z3456⟩,⟨Z737,Z1749,Z2563,Z3735⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u120 Z2901 120),Z3940⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4055,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1339 u122 122),Z2158,(R u64 Z3173 64)⟩,⟨⟨Z554,Z4143,Z554,Z554⟩,Z1547,(R u112 Z2358 112),Z3564⟩,⟨(R u112 (R u80 Z812 80) 112),Z1771,Z2618,Z3787⟩,⟨(R u21 Z1082 21),(R u101 Z1932 101),(R u57 Z2925 57),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨Z309,Z4062,Z309,Z309⟩,Z1349,(R Z2168 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z559 u76 76),Z4149,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1560,(R u112 Z2368 112),Z3572⟩,⟨(R u112 (R u80 Z823 80) 112),Z1782,(R Z2641 u116 116),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u101 Z1997 101),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1393,Z2220,(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨Z648,(R Z1605 u127 127),(R u112 Z2412 112),Z3651⟩,⟨Z925,Z1818,(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1224 120),(R u120 (R u112 Z2051 112) 120),(R u121 Z3027 121)⟩,⟨⟨Z491,(R Z4102 u127 127),Z491,Z491⟩,(R u85 Z1487 85),Z2252,Z3375⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3708⟩,⟨Z971,Z1853,Z2823,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z177,Z4043,Z177,Z177⟩,Z1288,(R u121 Z2106 121),Z3105⟩,⟨⟨(R u12 Z518 12),Z4122,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1533,(R u101 Z2320 101),Z3467⟩,⟨(R Z749 u16 16),Z1754,Z2573,Z3756⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z365,Z4066,Z365,Z365⟩,Z1365,Z2191,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4156,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1569,Z2374,Z3579⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,(R Z2645 u116 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4003,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2009,(R u57 Z2956 57)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R u12 Z1400 12),Z2225,Z3319⟩,⟨Z657,(R u80 Z1635 80),(R Z2434 u127 127),Z3658⟩,⟨(R Z930 u81 81),Z1823,(R Z2777 u56 56),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,Z1496,(R u112 Z2260 112),Z3434⟩,⟨Z703,Z1726,Z2545,Z3715⟩,⟨(R Z983 u81 81),Z1866,(R u120 Z2838 120),Z3904⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4048,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1312,Z2139,(R u121 Z3138 121)⟩,⟨⟨(R u12 Z522 12),Z4127,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1539,Z2336,Z3500⟩,⟨(R u80 Z753 80),Z1758,(R (R Z2591 u116 116) u122 122),Z3776⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R u57 Z2917 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,Z1384,Z2195,(R u64 Z3221 64)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4160 u127 127),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z1580,Z2395,Z3618⟩,⟨Z903,Z1801,Z2655,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4015 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R (R Z2035 u48 48) u56 56),(R u57 Z3002 57)⟩,⟨⟨(R u12 Z471 12),Z4090,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u12 Z1410 12),(R u12 Z2232 12),Z3327⟩,⟨(R Z666 u69 69),Z1659,(R u112 Z2472 112),Z3666⟩,⟨Z954,Z1840,(R u120 Z2793 120),Z3881⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u57 Z1251 57),(R u57 Z2070 57),(R u64 Z3069 64)⟩,⟨⟨(R Z507 u76 76),Z4112,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1512,(R u37 Z2278 37),Z3445⟩,⟨Z722,Z1732,Z2557,Z3721⟩,⟨Z1018,(R Z1870 u116 116),(R u120 Z2888 120),Z3915⟩⟩,⟨⟨⟨Z261,Z4052,Z261,Z261⟩,(R (R Z1336 u92 92) u122 122),Z2143,(R u64 Z3160 64)⟩,⟨⟨Z531,(R Z4132 u127 127),Z531,Z531⟩,Z1544,Z2349,Z3524⟩,⟨(R u80 Z806 80),Z1763,Z2604,Z3783⟩,⟨Z1076,(R u37 Z1913 37),(R u57 Z2922 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1145 21),(R u101 Z1987 101),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1389 u92 92),Z2215,(R u64 Z3265 64)⟩,⟨⟨Z622,(R Z4167 u127 127),Z622,Z622⟩,Z1587,Z2401,Z3635⟩,⟨Z921,Z1813,(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1218 120),(R u120 Z2047 120),(R u57 Z3012 57)⟩,⟨⟨(R u12 Z475 12),Z4098,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1475 85),(R u12 Z2239 12),Z3337⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R (R u112 Z2482 112) u128 128),Z3677⟩,⟨Z967,Z1844,Z2797,Z3889⟩⟩,⟨⟨⟨Z154,Z4038,Z154,Z154⟩,(R u121 Z1274 121),(R u121 Z2093 121),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u12 Z513 12),Z4117,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1520,(R u101 Z2310 101),Z3458⟩,⟨Z738,Z1750,Z2564,Z3742⟩,⟨(R Z1038 u116 116),(R u101 Z1889 101),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3941⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4057,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1340 u92 92) u122 122),Z2161,Z3183⟩,⟨⟨Z555,Z4145,Z555,Z555⟩,Z1551,Z2361,Z3566⟩,⟨(R u112 (R u80 Z813 80) 112),Z1772,Z2619,Z3789⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),(R u57 Z2926 57),(R Z3963 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
