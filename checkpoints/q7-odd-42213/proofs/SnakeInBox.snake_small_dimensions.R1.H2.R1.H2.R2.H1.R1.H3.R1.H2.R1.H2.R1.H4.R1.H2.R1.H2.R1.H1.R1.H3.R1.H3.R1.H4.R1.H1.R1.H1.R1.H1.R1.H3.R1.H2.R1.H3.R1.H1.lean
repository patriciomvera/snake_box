import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (lf 55528357437477) (lf 11806208975238779502624) (lf 1908841)) (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 1044945627757707400) (lf 132507057627309)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 53331750363153) (lf 208915598770268)) (node (node (lf 88521357615255) (lf 16107044950) (lf 88521357615255) (lf 88521357615255)) (lf 12685107379) (lf 14832738461) (lf 3506473))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 565315) (lf 66527500509225)) (node (node (lf 95117487743109) (lf 123155772080156) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 5436448837) (lf 132507192058031)) (node (node (lf 10268893319) (lf 125356405981236) (lf 10268893319) (lf 10268893319)) (lf 1532083) (lf 132506252353737) (lf 16779034814)) (node (node (lf 35736342749209) (lf 15772467302) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 15101321375) (lf 3178813))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 15369609413) (lf 128108474212521)) (node (node (lf 113809185431687) (lf 15771877406) (lf 113809185431687) (lf 113809185431687)) (lf 7449468943) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 87971199107208) (lf 131954281152576) (lf 87971199107208) (lf 87971199107208)) (lf 12819308711) (lf 6376054807) (lf 3383707)) (node (lf 88521357631633) (lf 103915996946589) (lf 123709958095056) (lf 3375433))) (node (node (node (lf 40133852209159) (lf 15771762704) (lf 40133852209159) (lf 40133852209159)) (lf 97318121808009) (lf 127007486173319) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 15033720928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 16040714439) (lf 991335)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416524441) (lf 68725987057741) (lf 3522841)) (node (lf 123705863905425) (lf 12953575611) (lf 128108474179749) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 1441187619047604256) (lf 62129454243881)) (node (node (lf 110511187370117) (lf 131951596797976) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 745551) (lf 139104127393965)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 122606218076303) (lf 126458870415456) (lf 122606218076303) (lf 122606218076303)) (lf 12550824091) (lf 53332690034775) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 1728707) (lf 128108608659625)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 6241755205) (lf 16040911023)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 8855446076609906966728) (lf 3187075)) (node (node (lf 53330676293663) (lf 16107044971) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 1843297) (lf 3375425))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 8412634141899923931268) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 11274616867) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 5436465223) (lf 1085498367919587504)) (node (node (lf 101165808427144) (lf 13423370312) (lf 101165808427144) (lf 101165808427144)) (lf 104465954128038) (lf 6241869851) (lf 3457297)) (node (lf 106113677910169) (lf 7084401006900703232156) (lf 123709957996704) (lf 3490121))) (node (node (node (lf 40133852209157) (lf 85772107743256) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123428) (lf 40136939708425) (lf 62129722662957)) (node (node (lf 1204243) (lf 15436374118) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 16040714383) (lf 25233924200)) (node (node (lf 85837127663781805736280076) (lf 125357748158536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288703129) (lf 15101305051) (lf 3408159)) (node (lf 8264866511433774596240) (lf 106115691307167) (lf 1044961022799544484) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 106115557171361) (lf 62129454227529)) (node (node (lf 110512261177481) (lf 10469269532) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 47830836387863) (lf 136350717116456) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 123709085573265) (lf 139105000063196)) (node (node (lf 8191210140627843104910) (lf 138553498501216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738222026805) (lf 53332689936415) (lf 3391789))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 55530236715013) (lf 136904835915977)) (node (node (lf 918820095555379332) (lf 98966650126366) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 14027432133) (lf 1974385)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328347742228) (lf 1728659) (lf 3260675)) (node (node (lf 35736342732817) (lf 16912449643) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3506497))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 89464347790445215167578120) (lf 56630687899719) (lf 9150634525732254580904)) (node (node (lf 44532435656713) (lf 12885426211) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 6375989319) (lf 1085497268139327664)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 104465551376534) (lf 14832853147) (lf 3293461)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 1876069) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 12101532526851584983048) (lf 68726792429613)) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (lf 91882494582086001678942224) (lf 62127843434569) (lf 16712007864)) (node (node (lf 990879889489084556) (lf 131954818023496) (lf 990879889489084556) (lf 990879889489084556)) (lf 136902151184553) (lf 14832853149) (lf 3309861)) (node (lf 303139) (lf 1564859) (lf 61029808136231) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3441009) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 869299194305118368) (lf 57731139051561)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 1794243) (lf 62129856897071)) (node (node (lf 87421443301523) (lf 13087703092) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 114912724066449) (lf 139104060407996)) (node (node (lf 18144022470673) (lf 131956697071716) (lf 18144022470673) (lf 18144022470673)) (lf 35738221977629) (lf 15101321435) (lf 3473717))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 125907840344261) (lf 132506789388489)) (node (node (lf 17043571204103) (lf 10603905054) (lf 17043571204103) (lf 17043571204103)) (lf 7449485359) (lf 14832738501) (lf 13577312605488510992464)) (node (node (lf 1261025489527668744) (lf 125357211287616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366442524850) (lf 14765670596) (lf 3350935)) (node (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472885) (lf 1585320401323032608) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 9664380944) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824421) (lf 98531217821735768159698950) (lf 909419)) (node (node (lf 97316511015053) (lf 13422362659) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 14966989007) (lf 1859795)) (node (node (lf 102815008776339) (lf 16107044931) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 1810525) (lf 3408153)) (node (lf 106113677893777) (lf 35738356146207) (lf 1603338648727093284) (lf 3178833))) (node (node (node (lf 110510650499207) (lf 13087473688) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 114912455614601) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 44535388905489) (lf 2056411)) (node (node (lf 1302559) (lf 15301640278) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 139103322218701) (lf 3326247)) (node (lf 1466531) (lf 1564831) (lf 1071984270166999206) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (lf 29139809902597) (lf 1441187619047702576) (lf 62129454243941)) (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 1044949476249747592) (lf 139104127590605)) (node (node (lf 29139004465157) (lf 11274993704) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 62127843385361) (lf 208915598770236)) (node (node (lf 122606352326807) (lf 16643981398) (lf 122606352326807) (lf 122606352326807)) (lf 12685107355) (lf 16980353181) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 581699) (lf 132506789404901)) (node (node (lf 112709673787525) (lf 125354795368476) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 6241787981) (lf 16175194319)) (node (node (lf 10671546515) (lf 126455917625396) (lf 10671546515) (lf 10671546515)) (lf 1466515) (lf 123709085524113) (lf 15973728446)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 14967070879) (lf 3211583))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (lf 15503581351) (lf 13758931077) (lf 136905372803273)) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 15906480269) (lf 132507192107241)) (node (node (lf 101165808427158) (lf 136352327729216) (lf 101165808427158) (lf 101165808427158)) (lf 12819308695) (lf 5839052823) (lf 3178761)) (node (lf 106113677910173) (lf 139100905971885) (lf 1013431976714698912) (lf 3408201))) (node (node (node (lf 40134925950983) (lf 131951059927056) (lf 40134925950983) (lf 40134925950983)) (lf 128105521160357) (lf 927851487757353094) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 15301640227) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 13893165199) (lf 991319)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 68725987057693) (lf 3490077)) (node (lf 123708011454617) (lf 12953575599) (lf 130307497435301) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 1441187618913386528) (lf 66527500755017)) (node (node (lf 110512261111941) (lf 136349643374616) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 9298240007368016167116)) (node (node (lf 17044108140563) (lf 11275165736) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 7010483411371519295630) (lf 15772418144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16845856923) (lf 53332690034719) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 1859779) (lf 136905372803303)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 7315497029) (lf 131407143362735)) (node (node (lf 13745439023113) (lf 136351522422836) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136010772) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 18143888220177) (lf 16108052592) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 53332690051153) (lf 3408193))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 26940786647049) (lf 1630279) (lf 9150666052579048063176)) (node (node (lf 113811198828687) (lf 11275624488) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 6376005711) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 704579) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 1558297154291458074) (lf 3522833)) (node (lf 123705863954585) (lf 9298023808194401697964) (lf 123709823778976) (lf 3539273))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 44535120453641) (lf 68727060930637)) (node (node (lf 1543675923) (lf 1925283) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 8781650092566125265038) (lf 2040040)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136902151184565) (lf 139103322218715) (lf 3522847)) (node (lf 8265006124671624773784) (lf 12953575599) (lf 1062975421309026468) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 106115557105825) (lf 62129454227497)) (node (node (lf 110512261243017) (lf 10940022812) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 47830433718279) (lf 138549740404776) (lf 47830433718279) (lf 47830433718279)) (lf 8855301943827497320616) (lf 132505178595473) (lf 139105000063164)) (node (node (lf 8191210140627843072142) (lf 126459138850916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311931) (lf 52232909938719) (lf 3178801))) (node (node (node (lf 882795696314450053) (lf 3187075) (lf 882795696314450053) (lf 882795696314450053)) (lf 10847144907794593103878) (lf 11953832472922519257092) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 105563719991326) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 14832771277) (lf 62129722695729)) (node (node (lf 1261025489527685140) (lf 109964048269376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 14765670596) (lf 3293443)) (node (node (lf 53328528777233) (lf 16913358972) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 1585320401457348640) (lf 3522881))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 10920940888539839889416) (lf 47833655336967) (lf 9150666052579047833768)) (node (node (lf 44533509398537) (lf 12886237248) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 7449731143) (lf 2056419)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 12953526453) (lf 14698569883) (lf 3277079)) (node (lf 88521223381137) (lf 9298023808193998979228) (lf 59930162274341) (lf 3260747))) (node (node (node (lf 79791760605864921497911300) (lf 98966247473176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 385069) (lf 12101532530700077023240) (lf 110016382146554406048989228)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 62128917192783) (lf 2072827)) (node (node (lf 990895282853224602) (lf 136352864600136) (lf 990895282853224602) (lf 990895282853224602)) (lf 136902151184537) (lf 15101305037) (lf 3211559)) (node (lf 319523) (lf 12819325087) (lf 131407277777063) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 869299194305052832) (lf 66528037642313)) (node (node (lf 9887797112474236461060) (lf 13087506460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307602444) (lf 1925339) (lf 13503516619794991923246)) (node (node (lf 10268893331) (lf 109963242962996) (lf 10268893331) (lf 10268893331)) (lf 1482931) (lf 132506252353741) (lf 16846282975)) (node (node (lf 35736342749213) (lf 136354743648356) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311925) (lf 123710025195679) (lf 3506485))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 11342766215) (lf 15369576645) (lf 132506789388457)) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 4228243495) (lf 15906480325) (lf 13577312605488510992432)) (node (node (lf 88520954929289) (lf 126456722931776) (lf 88520954929289) (lf 88520954929289)) (lf 101167217918116) (lf 1802436) (lf 3416479)) (node (lf 53330676293657) (lf 106115557073053) (lf 123710025212065) (lf 3342661))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 127007486189767) (lf 1941739)) (node (node (lf 114910844559501) (lf 13423108168) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688745) (lf 16040730831) (lf 1859763)) (node (node (lf 120407194820755) (lf 16107724912) (lf 120407194820755) (lf 120407194820755)) (lf 12953526441) (lf 68725987057755) (lf 3424537)) (node (lf 123705863938193) (lf 1432179320012783646) (lf 13134568226422339960868) (lf 3293521))) (node (node (node (lf 92919001325703) (lf 109961363914776) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 1044949476249747652) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 105564391079976) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 62128917192781) (lf 2056379)) (node (node (lf 52231030431767) (lf 15435874390) (lf 52231030431767) (lf 52231030431767)) (lf 4228358203) (lf 123709890863261) (lf 3408169)) (node (lf 1859747) (lf 12819226783) (lf 1044962122311188646) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 1441187619047702560) (lf 57731273498665)) (node (node (lf 110510650499205) (lf 10201423896) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 1044949476249731208) (lf 139104127590573)) (node (node (lf 10182728842672787832836) (lf 123156577386536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 62128917192721) (lf 208915598639164)) (node (node (lf 87421577519247) (lf 16912449622) (lf 87421577519247) (lf 87421577519247)) (lf 16845873339) (lf 9298167940976811278492) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 1614019) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 7315529805) (lf 16175194287)) (node (node (lf 10671546503) (lf 12080472116) (lf 10671546503) (lf 10671546503)) (lf 12550824083) (lf 132505178546321) (lf 137454927200446)) (node (node (lf 35736342749201) (lf 136354877866086) (lf 35736342749201) (lf 35736342749201)) (lf 68723570810909) (lf 14966972575) (lf 3277119))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 15503515783) (lf 125907840311429) (lf 136905372803241)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 8707854109071898083468) (lf 132507192074417)) (node (node (lf 101165338640520) (lf 138551351017536) (lf 101165338640520) (lf 101165338640520)) (lf 12416508055) (lf 1540282755446259734) (lf 3293449)) (node (lf 123705863954589) (lf 139100905971869) (lf 123709958095008) (lf 3424585))) (node (node (node (lf 13745036271621) (lf 136349106503696) (lf 13745036271621) (lf 13745036271621)) (lf 128104447385737) (lf 1035941177349128326) (lf 68727060930661)) (node (node (lf 7674638256168252850312) (lf 15302156388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 16040845519) (lf 843863)) (node (node (lf 51129237020685) (lf 13422477384) (lf 51129237020685) (lf 51129237020685)) (lf 16711622809) (lf 12839366271999406604316) (lf 3522845)) (node (lf 123708011454609) (lf 12953575583) (lf 1062977070778040516) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 106115691421873) (lf 57731273269289)) (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1695949) (lf 9298240007368016167084)) (node (node (lf 47830433718291) (lf 15771959336) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607913) (lf 114912858284177) (lf 139105067180221)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9224227824150620029082) (lf 53332690001999) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1613893) (lf 132506789404873)) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (lf 15906349229) (lf 7315628109) (lf 16040714415)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 169328817643556) (lf 8855446076609906966672) (lf 3227907)) (node (node (lf 35736342732825) (lf 16643981419) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 53332690051105) (lf 3440961))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (lf 10920688686960707141640) (lf 47834058006599) (lf 9150666052579048063144)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 32437673631771) (lf 1597526) (lf 32437673631771) (lf 32437673631771)) (lf 101167016493206) (lf 14967087323) (lf 3178773)) (node (lf 106113677910161) (lf 9298023808194401697948) (lf 15504023779) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 10200834072) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 12101532530700077023300) (lf 68727060930605)) (node (node (lf 1812111379) (lf 16107044899) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 1712209) (lf 16712007864)) (node (node (lf 121508719763613) (lf 13422649416) (lf 121508719763613) (lf 121508719763613)) (lf 136901614280857) (lf 123709890977949) (lf 3178789)) (node (lf 8265006124671624773776) (lf 12953575583) (lf 1062977070777794724) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 7121298999747529801888) (lf 66527500738633)) (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 1794255) (lf 1957999)) (node (node (lf 47830836371463) (lf 105565196386356) (lf 47830836371463) (lf 47830836371463)) (lf 8855234388183685070992) (lf 123709085556937) (lf 139104999932092)) (node (node (lf 1318945) (lf 15301697636) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 52232641437727) (lf 3391797))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 11745435815) (lf 11953940561512599404548) (lf 128108608430249)) (node (node (lf 918828892453707908) (lf 13087522846) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 15906513101) (lf 62129722499121)) (node (node (lf 1261021641035644936) (lf 12885606464) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447589) (lf 1802450) (lf 3318163)) (node (node (lf 53330676293661) (lf 136355548954736) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929608) (lf 56629748359175) (lf 9150666052578913616040)) (node (node (lf 82209907429036952849072136) (lf 1335363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8781505959783715618958) (lf 7449862223) (lf 2056403)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 16846119067) (lf 3293463)) (node (lf 106113677893785) (lf 1564735) (lf 1603340847951945796) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 483373) (lf 12101532530700077006856) (lf 110016824881924623630434348)) (node (node (lf 945853788618670227) (lf 16912449571) (lf 945853788618670227) (lf 945853788618670227)) (lf 97318524493969) (lf 53331750395977) (lf 16980599003)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 16980386013) (lf 3227943)) (node (lf 1351843) (lf 12819226783) (lf 128108608413863) (lf 3440993)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 869299194036617376) (lf 66528037642281)) (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 1053962173398220994) (lf 16175194343)) (node (node (lf 87421443301511) (lf 12080300084) (lf 87421443301511) (lf 87421443301511)) (lf 12550840499) (lf 123709085556881) (lf 16779165918)) (node (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 35738221912093) (lf 15101321423) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 15503532199) (lf 13490495621) (lf 136904835899593)) (node (node (lf 43432789794823) (lf 125354929586206) (lf 43432789794823) (lf 43432789794823)) (lf 7449468967) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 101715094462601) (lf 12885778496) (lf 101715094462601) (lf 101715094462601)) (lf 103366241173668) (lf 6376054855) (lf 3514795)) (node (lf 53330676293649) (lf 139101174472877) (lf 123710025113761) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 125353990062096) (lf 13745036271623) (lf 13745036271623)) (lf 128104447402149) (lf 113812943986823) (lf 1958123)) (node (node (lf 6493974569610265067656) (lf 704547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622097) (lf 14027448463) (lf 1728691)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953526425) (lf 53332555816989) (lf 3473689)) (node (lf 123708011454621) (lf 12953575611) (lf 130307766132933) (lf 3342673))) (node (node (node (lf 110511187370119) (lf 10201251864) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 936859236700815496) (lf 139104396091597)) (node (node (lf 15944596496389) (lf 11274838056) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849681) (lf 53331750395921) (lf 2072701)) (node (node (lf 86441664234464075638292494) (lf 876630) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1414164371881811994) (lf 139103322218653) (lf 3424553)) (node (lf 1351717) (lf 1581121) (lf 1071984270166769830) (lf 3539297))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 11806208975238779502624) (lf 62129454243913)) (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 745549) (lf 130307497500845)) (node (node (lf 10182836931262867980292) (lf 125355600674856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (node (lf 122606218076311) (lf 125359358771296) (lf 122606218076311) (lf 122606218076311)) (lf 12819325083) (lf 1826911) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (lf 8412490009117514285188) (lf 1630403) (lf 128108608659657)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 5436448781) (lf 16040911055)) (node (node (lf 711652314142883974) (lf 15772057652) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 132506252353681) (lf 3162371)) (node (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 95509714816837451367415836) (lf 1008928926708908190) (lf 3350935))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 8486285992611741450374) (lf 15369543813) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (lf 11879702671) (lf 1695823) (lf 1085498367919587536)) (node (node (lf 828750302635278472) (lf 13422362691) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819161239) (lf 6376104027) (lf 3326221)) (node (lf 88521357598865) (lf 139100905906333) (lf 1013431976714698912) (lf 3457353))) (node (node (node (lf 22541666164741) (lf 138548129792016) (lf 22541666164741) (lf 22541666164741)) (lf 6789194545579406164104) (lf 1646665) (lf 62129722662989)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 14966972559) (lf 2039929)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 106115288703145) (lf 12839492372788972978204) (lf 3359007)) (node (lf 7084274890716363292816) (lf 1581247) (lf 1062977070778040484) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 106115557171377) (lf 66528037642341)) (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 1679555) (lf 8855504637150434525356)) (node (node (lf 17044108140551) (lf 131952670539816) (lf 17044108140551) (lf 17044108140551)) (lf 132503030800529) (lf 132506252353743) (lf 139104127525053)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 53332690001951) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 55530505183301) (lf 132506789404841)) (node (node (lf 112711552966797) (lf 92369580261406) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 7315496973) (lf 8855513644349823500462)) (node (node (lf 10330320810210796666888) (lf 12885450816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328817643540) (lf 1794259) (lf 3252619)) (node (node (lf 53328528777241) (lf 16644923512) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 1585320401457348688) (lf 3473729))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929636) (lf 56630151028807) (lf 8855486620552901755048)) (node (node (lf 927837191354310790) (lf 12080930868) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 5436465167) (lf 1085498367650955440)) (node (node (lf 50029859676187) (lf 15033983072) (lf 50029859676187) (lf 50029859676187)) (lf 104465954029718) (lf 14832853203) (lf 3277077)) (node (lf 123705863954577) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 99135754491495030974873608) (lf 68726792429645)) (node (node (lf 10403111059) (lf 16107462768) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 53331750412361) (lf 2039992)) (node (node (lf 846764701413228684) (lf 15772221512) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115288604825) (lf 16980353243) (lf 3227941)) (node (lf 8265006124671490523280) (lf 12819325087) (lf 1892455) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 869299194305118384) (lf 66527500738601)) (node (node (lf 7379454317793297612932) (lf 98966515908636) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315234853) (lf 1925327) (lf 62129856897103)) (node (node (lf 10256777031044682629126) (lf 12080144436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8855301943827497287824) (lf 132505178579145) (lf 1139548160517701820)) (node (node (lf 18144022470681) (lf 15772450916) (lf 18144022470681) (lf 18144022470681)) (lf 35738221977645) (lf 12913148743045081579550) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 13758963909) (lf 136905372803301)) (node (node (lf 1171471) (lf 109961766567966) (lf 1171471) (lf 1171471)) (lf 4228259887) (lf 14027432077) (lf 62129454063665)) (node (node (lf 1261025489527685128) (lf 123158187999296) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163571364) (lf 1720516) (lf 3326211)) (node (node (lf 35736342700049) (lf 138554572243056) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138589) (lf 1585320401457250336) (lf 3178821))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331913224) (lf 98531217785703672605851654) (lf 893035)) (node (node (lf 82209907429036952849055752) (lf 1597603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 14027448519) (lf 2056371)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 12416622745) (lf 9224371956933029675162) (lf 3375385)) (node (lf 123705863938201) (lf 35738356244511) (lf 1603340847951945764) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 876591) (lf 110514274869385) (lf 139104396091621)) (node (node (lf 15944596496403) (lf 16912769148) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 62127843418185) (lf 16980598971)) (node (node (lf 990895282853224588) (lf 15033172054) (lf 990895282853224588) (lf 990895282853224588)) (lf 9150449853405299277976) (lf 15101304989) (lf 3309863)) (node (lf 1368227) (lf 1564847) (lf 1071984270166999238) (lf 3473761)))) (node (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 869298094524989600) (lf 62129453998121)) (node (node (lf 86321394720901) (lf 10469687324) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 1679437) (lf 132507192058063)) (node (node (lf 10671562903) (lf 123157382692916) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 132505178579089) (lf 16779165886)) (node (node (lf 18144022437905) (lf 15435915366) (lf 18144022437905) (lf 18144022437905)) (lf 68723839311917) (lf 123710025097375) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 125907571875973) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 126454441230366) (lf 87420906365063) (lf 87420906365063)) (lf 7449600047) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 828750302635278472) (lf 15772155968) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366442524836) (lf 52232641372183) (lf 3547567)) (node (lf 88521357631641) (lf 139101174472861) (lf 123709890896033) (lf 3342663))) (node (node (node (lf 22541666164743) (lf 126453501706256) (lf 22541666164743) (lf 22541666164743)) (lf 128104984289447) (lf 127007083520135) (lf 1925347)) (node (node (lf 7674566190327676371080) (lf 1335382) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 14966972615) (lf 137454121795762)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711688377) (lf 68725718605853) (lf 3490073)) (node (lf 106113677861009) (lf 106115691405471) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 123155503644696) (lf 110512261111943) (lf 110512261111943)) (lf 1532077) (lf 8560226109437932765320) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 62128917192777) (lf 68726792364093)) (node (node (lf 86441664369572614550798358) (lf 1925206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341499) (lf 16980353229) (lf 3457321)) (node (lf 29140078370853) (lf 35738356162593) (lf 1071983720075411622) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6438b85831151 0x20ac3fa49bb871e 0xc6c1a549bd8eb6 0xa94153816e937f) (w 0xf841f5828a9383 0x1ffe41d87fe87c3 0x1f7c2a249c3902e 0x4dc3a0c7570e82)) (q (w 0x2ca4e3c58f138b 0x163c2a240b3897a 0x272e1b483389393 0x1f044e6c8450fbd) (w 0x273e41d88388f83 0x274e38089d18fe6 0x19bc2b089d58b66 0x276616980cc93af))) (q (q (w 0x1c724edc6db0bf1 0x14bc29a49dd8daa 0x5dc1c1816093bf 0x1b5429a49e182e2) (w 0x14da4f2c71113c7 0x27a636a89e7887a 0xcba4f5c9cf102d 0xc840af49ed81fe)) (q (w 0x4444e449ef8646 0x250c1ba88fa93e3 0x27d64f2892c93e7 0xfa61ef83e90515) (w 0x1eaa4fbc6f30e29 0xdcc4f949f99076 0x27ee41a87ce86e7 0x27cc1b9836f1221)))) (q (q (q (w 0x27ce1f6818a86e7 0x1fc24fec3b913ed 0x18c437549ff908a 0x1e5e41587969403) (w 0xd3a501c69d0e3d 0xfe41a54a0587f2 0x1f7e4ff87de940f 0x1fe24ffc23d0bf5)) (q (w 0x28263d887f98ff6 0x28362038a0b8b6e 0x1004507c9f90f29 0x1e54198432b8656) (w 0x7244f94a118e76 0x284e21b853293e7 0xa2a50ac6f30e25 0x10dc29d4a1785fe))) (q (q (w 0x286e29085ca9433 0x28762ac86630e2d 0x1d5250fc6770e31 0x1cf43b147358e6a) (w 0x1e343f787d48e7b 0xce23aac2790916 0x84419f4763863e 0x7241f6841c9443)) (q (w 0x9e439c878e9447 0xf9411d834e8f1f 0x289e191834a944b 0xa2a514c3c50e29) (w 0xf542044a2b8dee 0x28be0df8140945b 0xce2518c5830a69 0x28242044a338636))))) (q (q (q (q (w 0x12c42414a358b6e 0xa741454a378902 0x28ee41d87949473 0x257e479895f0031) (w 0x14ea51ec7fb0f35 0x28a251fc4370b02 0xa2a520c5830de6 0x283c2054a4387e2)) (q (w 0x291e36e8538948b 0x29264bb81e31269 0x292e0fa81f704d9 0x20a63d6882b1051) (w 0x9e2526c1d70281 0x15d44fb478d8f1a 0x72c2d085c8949f 0x28a62be8a2894a3))) (q (q (w 0x62529c1d50291 0x5aa45ac8ad116a 0x7e41a6416b8ac6 0xaa43644a5583ee) (w 0x296622d896494af 0xcbc3cbc7971079 0x158c1d2870514b7 0x20ac41e4a5d81fe)) (q (w 0x29863cb870494bf 0x14da531c2050666 0x29141994a658972 0xcba533c20505d6) (w 0x23c0a04a69941e 0x29b62ac870494d7 0x1dea4fcc9f91071 0xcb412787951076)))) (q (q (q (w 0x29be10282eb0c26 0x1eb23cbc7970659 0x17a2538c77d1056 0x29841964a738876) (w 0x29d61ac86f094c3 0x1f1253bc1a910d5 0x29ee3fa8a799056 0x29fe2db8a7d88e6)) (q (w 0x1cb2540c6f30e39 0x2a0e00287891046 0x17942f482a90d21 0x2a1e1e1828a950b) (w 0x20643bec82b0ef9 0x2a1a545c24f1513 0x20e43824a878762 0x27443824a8d8e76))) (q (q (w 0xcb2548c5b9151f 0x20e43814a938736 0x208c3e848398e76 0x2a5e18d833a952b) (w 0xce254cc6830bc9 0xf1c1454a9b871e 0x8142ec43b38766 0x1cde39c8736953b)) (q (w 0x1b7a39cc31f01e9 0x8141274a9f8642 0xa2a551c6131543 0x27442dc4aa58642) (w 0x81430c85d8954f 0x2aae1ee84189553 0x2ab62d98a090809 0x1272557c4ff0b71)))))) (q (q (q (q (q (w 0x1b3c36484d70d02 0x2a3c2d94ab1884e 0x1b3c15186c69567 0x2ade2fa86ea956b) (w 0x1b1e3638ab50d25 0x1c0a55cc6fb0515 0xe6c2058abb93f2 0x271e08889c6957b)) (q (w 0x1f2255fc2d70815 0x2b063c087c98ff6 0x4e43b0c73f0ec1 0xbac3328abc9587) (w 0x10741dd83e8958b 0x16da563c1c3083e 0x1cb40024ac98a0a 0x12d4349472d8e5e))) (q (q (w 0x11c2349c6c90d9e 0x54c0c7472f8c32 0x2b3603581369597 0x1c02397c0710e5d) (w 0x2a941a544ab8956 0xcda567c1f70486 0x1cfc3c14ad18636 0x2b4e11c828a8f07)) (q (w 0x2b5627f861f08e5 0x54c0ba4ad780e2 0x1e7639f879c95b3 0x2a5a541ca8304f1) (w 0x29ec2dc4a9786b2 0x2b7627f846c95b7 0x11c23c4c78904f1 0x18644cc4adf80e2)))) (q (q (q (w 0x1f463e8848a95c3 0xa2a571c3a90515 0x1c2a572c3c1075e 0x207440d4ae793f2) (w 0x1b04574c7f71037 0x5542ab4aeb8b72 0x4e2576c6f90b46 0x20ec3ac4aef80b6)) (q (w 0x1ffc3e14af18f2a 0x2bd61758aa295e7 0x208257bc7ff0ef5 0x1cfe3d986c10e7e) (w 0x1f1a57cc2a50671 0x2bee3ae87c7903a 0x62406e4afd8272 0x2bfe1ac8ad08313))) (q (q (w 0x213a580c7ad0811 0x2b52581c07100da 0x26fa57ec07115fa 0x1a142f34b0586b2) (w 0x6ec0d78898960f 0x1ca439380049613 0x1ca63d5840a8e4f 0x1dfa585cae50671)) (q (w 0x2c363ae877f903a 0xce2587c1090a89 0x2ae2588c31b06b2 0x2a343d54ab98cc2) (w 0x168c3924b138816 0x68c4e34b158df2 0x1d6e415875a938f 0x2c660998b178f5a))))) (q (q (q (q (w 0x1bcc38f4b1b8812 0x2c7e1af8934963b 0x4e4590caf10661 0x1cec3ca832e9647) (w 0x17a23cac7f30e77 0x2c5c09b4b25888e 0x2ca6038840b164f 0xf3a595c071026d)) (q (w 0x1c92596c2ad070a 0x40409c4b2f87f2 0x81430c82529663 0x2cd60a881729667) (w 0x28f63af8a3d065d 0x1f7c2db4b378266 0x2bec09b4b398a8a 0x2cee52e889e95f7))) (q (q (w 0x14ea59ec35f0de1 0x1c45994b3f888e 0x14c419186de9683 0x2d160a880f49687) (w 0x1ff25a3c5310646 0x109c2314ac39586 0x2d263cd832e88c7 0x14a25a5c5590a75)) (q (w 0x74c06e80e5014e 0x2d3e50485b8969b 0x37a3e0c7c115a9 0x42409f4b518102) (w 0x2d561b286f096a7 0x39406e84b70a51 0x2d66332870096af 0xe261c583890dbd)))) (q (q (q (w 0xe2e33683a30e05 0x165c24589fb0fd9 0x1fb616680dc8b2f 0xf2a4fdc09f16a1) (w 0xb3406643838706 0x2d4617784068797 0x29ba5adc2e90815 0xed45714b5d8736)) (q (w 0x2d7e15283ce95c7 0xf361e6827f07a5 0x179a1e9c83d0e05 0x14ea5b0c5e90976) (w 0x2a2412a4b63885a 0x2c6658c840a96cb 0x2d9e1d081ad0815 0x2da61b2811f0695))) (q (q (w 0x4e25b5c2cd019d 0x1c430f8255161a 0x2dbe038825496db 0x440934b718c3e) (w 0xbe45714b73802a 0xf825bac41d0832 0x2dde20c841f060a 0x6425bcc50308e5)) (q (w 0x30c0724b7b8196 0x5340a7875496fb 0x2dfe2e685fa829b 0x2e060048007024d) (w 0xa2a5c1c0a502ed 0xa7c18a4b858d52 0x2e1e20e84190592 0x1c0c52fca5f1001))))))) (q (q (q (q (q (q (w 0x2e2e297815e9713 0x2e361d583bb0515 0x22ca5c7c5a10e41 0x2e460848111140e) (w 0x2e4e02a80570699 0x17e25cac2a702ed 0x18c43784b978b9a 0x2e6e41588189733)) (q (w 0xcea5cec049028d 0x1aea5cfc1490052 0xf8c5c64ba19386 0x2aaa5d1c41d083e) (w 0xc1c17d828b171a 0x14542e54aab9746 0x20025d3c579174b 0x190c4d548019056))) (q (q (w 0xc1c1f4482b92de 0x17225d4c419083e 0x4841234bab8a1e 0xd241a581f70586) (w 0x2ebe0448148975b 0xd225d8c6650e05 0x2ece1f3871f0be6 0x176c52fca5f0e11)) (q (w 0x200e40e8802976b 0x14ea5dbc02b0a6d 0xdfc5af4bb98056 0x1f125afc33b0672) (w 0xb0c20e47c59736 0x107c18283e89737 0x30c16a4bbb8832 0xf8c183828a977b)))) (q (q (q (w 0xf7620c841f07ba 0xe325dfc2430691 0x15d438c4bc182a6 0x2f161f383489787) (w 0x2e725e3c15302e5 0x1c4c4d94b9d80a6 0xb161628a389793 0x1b0251cc04b0bf5)) (q (w 0x1c7a4f5c70113d6 0x11d25e5c5ff0da6 0x12d42e54bcd885a 0x1cde39b8004979f) (w 0x11d25e8c2a30bd5 0xbec5714bd380de 0xf8c5cd834897ab 0x2f5e122834c9737))) (q (q (w 0x107c20e83e315c5 0x2f6e061819297b3 0x290a5eec0bf01c9 0xa141e74a4387ee) (w 0x2f86111833a97bf 0x1c7c5f1c2cf0691 0xd325f2c6f307ee 0xb2e18d89bf0596)) (q (w 0xcea3e2c7c508e5 0x1a543924af995f2 0xbac174886297cf 0x2fae3328aba97d3) (w 0x64a3d9c7b50f65 0x2fb61fa834f059a 0x26fa5f7c5030d81 0xb40bb4bf19486))))) (q (q (q (q (w 0x2fd61f389be97e7 0x2a1a5fbc0c509d5 0x1c7a5f2c31b17ca 0xfa420e4bf99572) (w 0x14c1a44bfb83a2 0x7d40fc833a97fb 0x30062ba853497ff 0x300e1de83ad0515)) (q (w 0xf4613d828507a1 0x301660182c91639 0x17da603c6d70e3d 0x2b9c2034c098b9a) (w 0xbb44a044078cca 0x1ed43b54c0b90a6 0x303608f81428ed7 0x2ae2607c8290811))) (q (q (w 0x304639187210d4a 0x1ee2609c3d50e41 0x102254ac48b152a 0x47c5034c158f66) (w 0x2f541ee4c178636 0xc1c20f43dd97b2 0x1b4c2f54bd5876a 0xa2c1f9872097b3)) (q (w 0xa9c1134c199572 0x13a44ec4c1b805a 0x2ce01780b293b3 0xf2a5b5c04f16d5) (w 0x7d460d43cb809e 0x119621384649837 0x173a357c65d0d5d 0x109422445cf8856)))) (q (q (q (w 0x91e0fb82468893 0x1a3a345c65b0d15 0x196c348468f8cb6 0x1a3632d868c8d23) (w 0x892113c1f5044d 0x7d4114422583ea 0x8ae0fa822a8453 0x2fd2386c70d1659)) (q (w 0xd5c60b4b2d86a6 0xb160fa82c497eb 0x19ca33ac6570ce9 0x7cc11946738cae) (w 0x10d621084348467 0x115a22cc42308b1 0x108421944578846 0x1a6e32c869a8867))) (q (q (w 0x83a106c1f10419 0x494512420f83e2 0x294e1b48a52944b 0x2ac24fdc1d313f5) (w 0x7345dd4ab18502 0x1cce39980049777 0x12395c72b0009 0x1e1413c40058e62)) (q (w 0x1e163c382788e63 0xa6a13cc78b04f1 0x1e7c1be429b8f22 0x1e1e3e6848a86fb) (w 0x122a3c5c7cf0915 0x1f5424547918fa6 0x122e3eb848a8f3f 0x1d9a2a5c7e70a95)))))) (q (q (q (q (q (w 0x21142a54767908a 0xa6e41d829a8a97 0x1d221bec83b06f9 0x1fec3af4749903a) (w 0x1d963da87648ebf 0x20323a5c7b50e95 0x20cc39847b59066 0x1e1e41987868e63)) (q (w 0x1e12395c8350e55 0x20d43c54785906a 0x1dbe411876e8f17 0x1ee23bac8230ee9) (w 0x208c3de47b99046 0x1640880048f7b 0x1e4213cc81104f1 0x1fbc3a247919022))) (q (q (w 0x1d463f787508e8b 0x1cca3e6c7ef0fb5 0x1fbc3cf47338fde 0x1de63d387788f3f) (w 0x623a3c7a70e8d 0x10a400c44938926 0x109621280188853 0x62213c4270031)) (q (w 0x123c00c442b8856 0x126624c8018891f 0x623d3c8ff0031 0x252400c47cf92a6) (w 0x1f5649880188fa7 0x623ebc9630031 0x253400c47db92b6 0x1fbe4ab80188fcf)))) (q (q (q (w 0x623fdc8790031 0x246400c480d929e 0x207642a80189023 0x127200cc89b0031) (w 0x235c24e4017802e 0x36006849c9047 0x208a009c0130939 0x7ec2e7449d91d6)) (q (w 0x10ae0fd842a8b9f 0x1e9a411c35b1449 0x23943e747a79196 0x1f4e46d87d28f9f) (w 0x1f5a3eac8d30fa9 0x23bc3ed47d791ee 0x1f9e46f87e68fb7 0x1fea3f7c8e90fdd))) (q (q (w 0x238440647fb90de 0x20464678810901b 0x6240ec84d1039 0x2b3c1a740199126) (w 0x10362068c049067 0x10a241ac2050661 0x1a8c41dc013001a 0x17aa422c53113ba)) (q (w 0x156436c870b0cc6 0x176a426c53b0a6e 0x8141964855840a 0x21142ce883a90f3) (w 0x14c4297865b0cfa 0x20ee2ba853513ca 0x14ec298843d0851 0x22aa422c5750a6a))))) (q (q (q (q (w 0x25a244dc3990736 0x121246bc6210c2e 0x23ae29086390876 0xcec57c8029044d) (w 0x246651d887891ff 0x34009801712bd 0x1ffc2eb4931935e 0x148421f84849293)) (q (w 0x46c212494d8c72 0x46c4af494f8242 0x1e5c38149538242 0x4a3cbc2050cca) (w 0x1c524abc5990b3a 0x258e347895b855a 0x14d429d84bb0daa 0xce2512c57513ca))) (q (q (w 0x1b5c37d8af9079e 0x2b3e521834a879f 0x2fba602c8290809 0x1e7a5f7c2ef0cca) (w 0x120260bc5950b26 0x46c090894f084e 0xc6c10b833a983b 0xe6c1d08896983f)) (q (w 0x258e4b187109843 0x308e2ce850f0b81 0x1bcc29984bb12c5 0x276a612c57513ca) (w 0x1752613c69d0c5e 0x273c5d84c29885a 0x1e9a616c8171857 0x17e2617c1210236)))) (q (q (q (w 0x30ce34e8c31847a 0x141412b8a890d81 0x1c62544c2ed00d6 0xfac20e4c358b06) (w 0x1036601840d07d7 0xcb261bc6631375 0x160c38a4a45948a 0x103620684189873)) (q (w 0x102a61dc1bb155d 0x1edc2194c3d871e 0xbac5f5840a987f 0x310e27f84749883) (w 0x28aa56dcadb08e9 0x28ae38c87150546 0x2a0e11782311505 0xce2622c6f30e41))) (q (q (w 0xa2a623c7150dae 0x122a624c30505f2 0x1c5a625c4f309f6 0xcf43478c4d8dae) (w 0x5dc60d80a5014e 0x314633386b8989f 0x1b02629c0fd0271 0x16ca50ec5b9143a)) (q (w 0xf6c2ae8c558b16 0x312c3d087a3074e 0xdec3c787310f0a 0xc7618e8bc0874f) (w 0x1aea3d0c2eb0815 0x93a3d1c6570cb2 0x208262bc1f303e2 0x31244324c598ec2)))))))) (q (q (q (q (q (q (q (w 0x1d4a62dc8f3135e 0x22e23a9c117000a 0x6540d1841507ca 0x1874309899a98bb) (w 0x2b461a98ad098bf 0x318638984bf0d1d 0x313a631c1fd0679 0x223c4258c4f8b06)) (q (w 0x2164627889e98cb 0x2c24627885298cf 0x313e0dc81bb032a 0x6540d781b918cd) (w 0x1d3a633c6b10492 0x81c2194005800a 0xce23a7c5d50bae 0xcf2634c31b06a6))) (q (q (w 0x31b60fe8c6b8636 0x11f2637c2bb049e 0x318c1274c7188ba 0xa542eb4c638576) (w 0x287463183a70532 0x24d4204840b0de6 0x25e418d8a3306a6 0x206c62b87a31296)) (q (w 0x1ecc3c187ff0ff2 0x20c4413882f105a 0x317c1938c670dd2 0x12fc38a42958dfa) (w 0x12fc2b789308533 0xe9e3798a150e2a 0x260a509c57f1425 0x5c3ea4295852a)))) (q (q (q (w 0x1b02631c00d0026 0x13fc23a82570ba6 0x102c49a4c6780e2 0x317c37488310f66) (w 0xee41e28b09071e 0x39a14ac983052a 0x2f72639c09f010a 0xd4c20a4bdd80f2)) (q (w 0x3428680e698eb 0xd2a63bc09f010a 0xd4c62e4c7986a6 0x31d61f28c7498bb) (w 0x106a63dc4fb0b71 0x175c4714c7d87ce 0x31d46324c7f83e2 0x6540d781a3189e))) (q (q (w 0xbb416b86b10492 0x31f449a4c4f852a 0x319614a82eb05ae 0x1bcc63ac3e70e41) (w 0x1f443dc874e98fb 0x13cc27d858b0e9f 0x198c2dc85b309fe 0x22e44fb8a150ab2)) (q (w 0x25e449a8859039a 0x313c632894b12fa 0x1ffc14a82eb05da 0x1ba441787f9104e) (w 0xee449a4c4f98be 0x260c14a82eb189e 0x258433285d4852b 0x26c2627c42112a2))))) (q (q (q (q (w 0x1052632c6570e06 0x30a429c4c8187ce 0x1c042ad874e9853 0x319c36084f309f6) (w 0x209c4e787ff0cca 0x20c43c1882f0f92 0x1ba4416881b0f46 0x1e8e36e85348e9f)) (q (w 0x7640bb8c1b067a 0x15642b1889f076e 0xbac42c89350e02 0x25e4332824905da) (w 0x313c4bc89850e9e 0x1ba441387ff139e 0x175a14ac29518be 0x2f744af474f83fa))) (q (q (w 0xa544c14bdd98e6 0x313e1fc8c44852b 0x319e28387870fb1 0x2ef233ac2930ce9) (w 0xee46344bbd87ea 0x108c210872e9907 0x105c1da8c108e5f 0x1c02642c35307ce)) (q (w 0xa443854c878cae 0x322e1c987049913 0x1c02000c001022d 0x40834c8d8cde) (w 0x3ac2c587050742 0x1cbc09c81370eaa 0x1cd43e6850700e2 0x20c43b0878d0ea2)))) (q (q (q (w 0x32342658c870f92 0x322c41787f90b72 0x63748827139e 0x20c2002c005020d) (w 0x1a7436741078ec2 0x1d4603882528e5f 0x121e24484870a0d 0x176a244c3e7082d)) (q (w 0x17523e6c4a9095a 0x41c3744c8d895a 0x323e34e8722820f 0x324637986630e21) (w 0x1c0a649c07108e5 0x31e2148c6710522 0x13bc2394c798636 0x325e1218ae4992b))) (q (q (w 0x109264cc0eb0009 0x1c409c4c9b8062 0xe4c1eb8404993b 0x133e267817c993f) (w 0x1f3a650c02104a5 0x328e00680170026 0x95a644c2931911 0x4ca652c20700ce)) (q (w 0x2c3412b4ca7820e 0x1f244174ca98272 0x32b634e85fc9957 0x1762636cc6d04ad) (w 0x32c63bd8caf8ffe 0x1ba264dc1f51935 0x31b2659c40b1052 0x24fc6314c6d8f06)))))) (q (q (q (q (q (w 0x32d61ec840898c7 0x20c4382838f18d9 0x31b63748827139e 0x27428387470fb9) (w 0x7f42ec409d894e 0x14dc25c85848a0f 0x32de3518a808fbb 0xf0c65cc67f1429)) (q (w 0x31428980e29977 0x19d42ae8704997b 0xe3c405848b1966 0x81c6358c990e6e) (w 0x13d42ea85d903fa 0x11c423a80410992 0x2374193853b085a 0x273c3ff897d1296))) (q (q (w 0x1ba441787c9104e 0x4e40758617126a 0xa544b28071026e 0x185c37488310ec2) (w 0x1b64614467592f2 0x92e12585d69017 0x94c0fe8c9718d5 0x202c2fc822d0496)) (q (w 0x18b434e86cb0cc6 0xb5c44f88df12fe 0x24d417488590a4a 0x30a6370897a8497) (w 0x1ffc41887830496 0x92e30b86e9104e 0x18b464bc69d0bf1 0x1b84127897b045a)))) (q (q (q (w 0x1bfc635880b03fa 0x158c1258cb3071e 0x209c3ff88310f06 0x92e30b89350dd2) (w 0x1a9420283d51639 0x26144fb8a87071e 0x1ecc46f897f0496 0x185c49a86e91062)) (q (w 0x2a043528a868497 0xb84000480b93ee 0x1fe42d982e905b2 0x32fe30b86e9105e) (w 0xe7c0358c6f0001 0x32cc2048c6d071e 0x202c4c28001997e 0xc9c12585b30b0e))) (q (q (w 0x237446f897f1302 0x1fe441887830f66 0x185c49a86e9105e 0xb64170878c8497) (w 0x1a8412185f89017 0x25e414a824a98db 0xc9c000424b8cea 0x20c43c187b311ba)) (q (w 0x1ba441787f90b66 0x3112000c617126a 0x32ec46f897f1486 0xa544c08001130a) (w 0x92c2ac85b30b0e 0x185c374882f0ff2 0xedc634400192f2 0x26142b1889f0497))))) (q (q (q (q (w 0x304233ac55913fa 0x31be1f38c85060e 0x20bc3fc85b30b0e 0x237c33a86170dd2) (w 0x1f9a33ac9791302 0x25fc00b800d0026 0xa5433a8000990b 0xedc1888c5c8003)) (q (w 0x6e444f893510b2 0x260400081af0376 0x29ec23a4001852a 0x2f7233ac5b7052b) (w 0x1e941ed4a7b8382 0x1e96369872487b7 0x101253eca7d0b71 0x4e25eec75b0f5a))) (q (q (w 0x1f1c23a4c5d962e 0xf845fc4cbf8eba 0x14ca5fcc30705f6 0x15fc4984cc18daa) (w 0x33163bf82569987 0x24c2663c69f1261 0x260a664c50b0a2e 0x18ac37840018002)) (q (w 0x14dc25c84489997 0x333e0048ccd8a6a 0x144c2c281c101bd 0x2aca668c495018a) (w 0x342244cd38ac6 0x14d429b84b919ab 0x1c7436985f899af 0x17da66cc62b0d3a)))) (q (q (q (w 0x1a7455b871d0da6 0x101266cc62b19b2 0x29642fe4abb9576 0x29c42004a598d3e) (w 0x337631586ea99b7 0x2b8266fca090b65 0x2c3409b4ae18c3e 0x1b02671c25519c3)) (q (w 0x13843924ce58cca 0x33a627e85b899cf 0xa2a675c5630b65 0x1c72676c30705f6) (w 0x16da677c65d0cc2 0x33ce09c8cf1937a 0x175214ac2950b5d 0x306c0b74cf58ffe))) (q (q (w 0x4c3ed4cf7867a 0x102a67cc9ab002e 0xe7c3368ae795ce 0x33f603c848299f7) (w 0x14b2580c75b1601 0x173a296c483146e 0xd6437745cf8cbe 0x33fe16886ae946f)) (q (w 0x1b1a14cc2991429 0x29c0bb46c78d46 0x19f42bf89e49a03 0x651b80009a07) (w 0x341635283fb0e3d 0x341e1ac8be51621 0x1bba684c3f5177d 0x19bc2ea4d0b86d6))))))) (q (q (q (q (q (q (w 0x12ec2244d0d885e 0x108423689469a1f 0x9c0714d118846 0xb942054d1381ca) (w 0x345e2c885b69a2b 0x30ca68cc2350691 0x2adc2fc4c338c5e 0xe6c3814ab78bee)) (q (w 0x347626f84629a37 0x3bc0b04d1f80aa 0x348e3fc882e9a43 0x16da692c43b044d) (w 0x2d2693c1b90a02 0x9e07180e5004e 0x14ea694c5090b91 0x19dc3884d2b8aea))) (q (q (w 0x10361f3840c9a5b 0x14da697c5dd12c5 0x34c65cf802b0dba 0x2fe2699c8010ba9) (w 0x12451c4d358d3a 0x34de4e885b49473 0x34e61a680490289 0x52269dcd230b6d)) (q (w 0x2046174d3d8102 0x34fe28286c0985f 0x51a6a0c07d0851 0x350e03a81c7023a) (w 0x351635f8ae90b71 0x351e0a180470291 0x1c2a692c43d1a49 0x2be41134aa7954e)))) (q (q (q (w 0x2940734d498676 0x353634287169a97 0x353e0d4858f0b6d 0x4fa6a8c5cd0bcd) (w 0xb0c06e4d538102 0xb445f14d558186 0xc6c5fe8b0497c7 0x1bcc5f2871497fb)) (q (w 0x356622885449aaf 0x90c3548c071789 0x357602982469ab7 0xd3a4e9c66513a5) (w 0x31245634d5f845a 0x160c4fb4d618756 0x105a6b2c3bf1ac7 0x35845dd4d678546))) (q (q (w 0x1c8c1648b8c9777 0x2b1c0e183ed0832 0x73462484149ac3 0x35ae21d85329ad3) (w 0x175a6b6c5210da1 0x61c0b84d6f8c06 0x274438541878306 0x27462b0866b155e)) (q (w 0x32261cf8c890815 0x1e5a6b8c5210b91 0x6bc2dc4d738736 0x35de0dd81329aeb) (w 0x2b226bcc6a50e45 0x14842e04ac9834e 0x35f621e853a9af7 0x1084211861b15b9))))) (q (q (q (q (w 0x35fe29385c695bb 0x3606353845b0bed 0x27826c1c69d0e39 0x32ac2384d858156) (w 0x36262ce87229b0f 0x13740c94d8b8d46 0x108c31084709b1b 0xaa41124d8f8842)) (q (w 0x364e35385fe9b23 0x363c655ccab0dd1 0x14da6c7c0710c42 0x16843914d958876) (w 0x36662d287229b2f 0x160c38b4d9b8d46 0x1bcc1de87129b3b 0x17345394d9f8d0a))) (q (q (w 0x368e3798d049b43 0x29aa6d2c79d1009 0xdb419c4a6b838e 0x36a632186ea9b4f) (w 0x14d26d5c36b0671 0x1f7429a4a6594ca 0x29861cd8a608fbb 0x17126d6c2e90811)) (q (w 0x18943754daf8aee 0x36ce2b9853a9b63 0x1a3a6dac1cf0b91 0x19dc2f34db78976) (w 0x36ee0e285c49b73 0x279469585dd0dd5 0x36f603681368bbb 0x33fe38e8cff0e41)))) (q (q (q (w 0x2b7656e861b1955 0x32ae03d836f04dd 0x12126dfc399065d 0x1b5438a4dc18a16) (w 0x154c2a885349b87 0xce4131833c8aa7 0x37163318d9c84c7 0x171a6e3c5770a69)) (q (w 0x16842e34dc98aee 0x373621d853a9b97 0x25326e7c5310a69 0xabc3484dd18112) (w 0x37562988d949ba7 0x155a6ebc59f0b85 0x1c8a6ecc5990df2 0x1c426edc4d909b6))) (q (q (w 0x12d42998ddd8daa 0x78c2e44ddf8962 0x378e2bb85ca9bc3 0x1afa6dac5a11b69) (w 0x1a426f2c2ef0a06 0x18cc3784de7855a 0x377e2598dde9bd3 0x1bba6f5ca790f59)) (q (w 0xbac35f436d86da 0x37be04988fe9bdb 0x37c628f80a701cd 0x120a6f9c2490ca1) (w 0x6d42024df588b6 0x37e62c785b29bef 0x17926fdc6d90bc9 0x364636c85e91b22)))))) (q (q (q (q (q (w 0x25726fec5210909 0x38061b28dff8dc6 0x34e2701c57713ed 0x28b41a84d398242) (w 0x381e0de8cb29c0b 0x37fa704c6f31a59 0x1ba26ffce010dde 0x37fc4a54e01904e)) (q (w 0x382e1f3834e9bff 0x14ca706c3650ddd 0x15d44f24e0f8aea 0x384e11e834c9c23) (w 0x1bba60ac3d51829 0x24647004e1586ba 0x359c50a4e178c2e 0x37be6f781449acf))) (q (q (w 0x8ca65bc59d196d 0xa9c1124e198eea 0x38761fc83509c37 0x363e6ff8d8f10ed) (w 0x101270fc6dd1c39 0x21423e4e218736 0x123428786c69c47 0xc761f9831c8d8f)) (q (w 0xbf41458ab915ca 0x29c0b84e258612 0xbcc50b4e278af6 0x13840258464942f) (w 0x892714c47b090a 0x17941528e2b8062 0x38be2e689fe9c5b 0x29da5fbc50d17ed)))) (q (q (q (w 0x186c3744a778376 0x4c00b87fa9c63 0x1ce2719c887001a 0xe1c0af47398a62) (w 0x142428a8012870f 0x38de5218b1c9c6b 0x1c44156837f0515 0x3467c4e398e2a)) (q (w 0x16042b88cf99356 0x38f608e8a2e9c77 0x16da1c3c3870319 0x17aa71fc501034e) (w 0x18a47174e418d0e 0xb4c27486ae9c5f 0x2e6e36b8b9a9c87 0x2aca549c1f11525))) (q (q (w 0x1512722c5630742 0x2f740994e478896 0x392627f8a7c97bb 0x175a68cc3e31a31) (w 0x7cc3a845d78cca 0x1b8c46e41f183e2 0x31fa3a8ca3711e2 0x49a63fc7ff0cc6)) (q (w 0x307a725c23b01de 0x66c2024e4d86aa 0x2e5e1218b969c9f 0x394612183f70691) (w 0x394e29381e101c9 0x4e272ac5230909 0x1b7419d4e5780d6 0x396e34e8b1c9cb3))))) (q (q (q (q (w 0x1564331838f0e2d 0x6f42dc86c11966 0x16e272ec2ef0a0a 0x1a743494e5f8a02) (w 0x398e0d581389cc3 0x39962fc84e108c5 0x68c6fc4e6793fe 0x39ae30086ea9cd3)) (q (w 0xbac46c8da911d9 0x7c67358c5703e2 0xd2246cc69d156d 0xd8c3784c578642) (w 0x130c157868e9cd7 0x1c542c188909cdb 0x1dea448c38f0732 0x22444664a119422))) (q (q (w 0xbd45be48918ea2 0x370e6e18c009cdf 0x2f02738c4d90b95 0xf9c58e4e738642) (w 0x39de151868e9ceb 0x23c473cc35f0ddd 0x31fc50a4e7b8dc6 0x2bd41c788f50ef6)) (q (w 0x238c4648a6f16ba 0x7cc30086250c66 0x39ec4688751119a 0x1b8c4788ccb11da) (w 0x23c437886e511ce 0x1dfc0f84b5d8dc6 0x1d444668a930f32 0xd8c464836510da)))) (q (q (q (w 0x234437188f116ba 0x36c447141f19cf6 0x1d4446681f314de 0xd8c46486e511ce) (w 0x23c473d88d116ba 0x23d437988910dc6 0x7c673d88d103e2 0x239c0f88cdd11d9)) (q (w 0x7c637188f10dca 0x1baa0f9c62b11b1 0x7c446e47518c8a 0x1dfc3cc832c83e3) (w 0x22463548b9690db 0x23260f085270b91 0x374a43bcdff10ed 0xd645fe48cd8986))) (q (q (w 0x23660ed8e2691a3 0x2fba46ec56f13bd 0x1bcc1e748e38c22 0xa663798298879f) (w 0xf7224bc4970d8d 0xd646ab46c786a6 0x23b62468cd091cf 0xc62478c2e719f5)) (q (w 0x333a18bc31704f6 0xfdc6ad43198a62 0x2444048886491eb 0x12e425e817494df) (w 0x12e6736817682eb 0x1f44219c7b90865 0x2d7610583309527 0x8c6118805f04a5))))))))) (q (q (q (q (q (q (q (q (w 0x17625cbc5230b95 0x17842244bef9b4a 0x199455344498062 0x1ec2144bfd89fe) (w 0x7d436e802911fe 0x332e37289a498ff 0x265c6514ccf8dc6 0x334637986de9947)) (q (w 0x14842bb81dd0b95 0x1ec11d826c99f7 0x2abc4a487f29aaf 0xaf434d4d5b8cca) (w 0x37fe0f181489ba7 0x229260fc369183d 0x39b644f8e278dca 0x14e273dc6e5134d))) (q (q (w 0x123c24c84250b0a 0x39f60ce8cd28933 0x25fc73fc6e51341 0x7d463f84989d03) (w 0x3a0e354872498ff 0x263a3efc7df0a89 0x3a1e4bb8e858dc6 0x25da11bc23704cd)) (q (w 0x4840a24e898dc6 0x3a361b48a329d17 0x31fa52fca5f1add 0x307c1b4826f1956) (w 0x31fe10c83b70772 0x32ae20982610291 0x9bc63f80930631 0x31fe1b48cab0432)))) (q (q (q (w 0xa2a296c4650a59 0x126c03d8a17046e 0x1b7418f87dd0932 0xee41d483b703f2) (w 0xda419f833b076a 0x10a424c4237983e 0x8e4349852c8933 0x126c24a828b059e)) (q (w 0x126429883190fba 0x7d460f83b90752 0x97412c82110432 0x14c0a481df14a6) (w 0xda411b825b028a 0x261210cc3691466 0x3a2a12cc89f19a6 0x8647468c7f04ca))) (q (q (w 0x126212dc369046e 0x9940a2825b0236 0x3a341dc83b718fe 0x307c11b81f50432) (w 0x19745c2421986d2 0x171212dc5ff046f 0x15ec2e3425d9ce2 0xd6c1a742658a36)) (q (w 0xaf435f449987ca 0xfb45c7449b856a 0xd6c11e8bc48a5b 0x2e160db8d1494a7) (w 0x388a5bdc3fb16f5 0x73c0c64c1f887a 0x1474288800c831b 0x32ae36c853898ff))))) (q (q (q (q (w 0x345608881a1026d 0x388e2db84a30b65 0x2a0a0a6c1f10299 0x7c43934a8383e2) (w 0x1cae0f8872a8e4f 0x1cb239bc1f10e6d 0x7c4399472d83e2 0x1e360f8878c8e67)) (q (w 0x1e223c7c1f10f1d 0x7c4398478983e2 0x1e160f887848e63 0x1d4a13cc1f104f1) (w 0x7c43aa475383e2 0x202e0f8880a8eab 0x3262002c1f10009 0x15342d341f183e2))) (q (q (w 0x39c627787549933 0x1faa735c63f1cd5 0x36844bd47918f22 0x1e323f5c96512f2) (w 0x3b40bf4da18e66 0xb943aa4e8b81d6 0xd8c6f442e598ce 0x3a3e4ed834c9d1b)) (q (w 0x173411e86290bf1 0x25e410289029d23 0x25cc27f89b49d27 0xaa414e86ca9d2b) (w 0x1cc39387429d2f 0x83439987708e87 0x3a6e27f86be9d33 0x5c00680131019)))) (q (q (q (w 0x1cdc2454e9d9316 0x33ae0da8cea9d3f 0x11f2750c1d90835 0xa41344ea38966) (w 0x1b5c3884ea584de 0xabc15681769d4f 0x2b4e0fb8ad29d53 0x2e2a165c3570595)) (q (w 0x1fa42b240f381e6 0x8474c45658f0e 0x3723c3c32d065e 0x1fa60408c490142) (w 0x2e2e15682a30835 0x3a6613d82850791 0x3aae2c685890fa1 0xd3c1a582351549))) (q (q (w 0x3ab61ab8be0954b 0x118a757ca430e49 0x1b8c4bf4eb18096 0x197c32e8c309d67) (w 0x3ad631185f89863 0x115a75bc20504ad 0x4da22bc7d10f7a 0x19b43aa47bd833e)) (q (w 0xd246ae834a8cdb 0x31e46ae83489d73 0x18fc3784c798636 0x81443682569abb) (w 0x2f360388bcc9d77 0x17fc1a8844b161d 0x3ace75989ae961f 0xf9c32e86610e3d)))))) (q (q (q (q (q (w 0x179c71585e49d7b 0x27c22380329c57 0x3b0622385ea9d7f 0x197e32f865d156d) (w 0x25fc32f86e3135d 0x26be60786e88cbf 0x303e18d83570675 0xc4c32f862b1d65)) (q (w 0xa1e1438ebd0502 0xa1c61886331d65 0x197e18d8348850f 0x1d52618c2051489) (w 0x6ec51a4ec3873e 0x3b160dd8408946b 0x2e3a143c2871d01 0x4444e24e8187f2))) (q (q (w 0x3b2603882569d8f 0x19841c7839b1791 0x2a0c1274bc98cb6 0x3b2e3c788149507) (w 0x102a766c6990ea9 0x168438e4ecf8652 0x1dda768c65d0cc2 0x6ec5564ed38e66)) (q (w 0x337e66f840a9dab 0x102a5cecb9d048d 0x15f43884c5d98ba 0x101276bc65b0cc2) (w 0x43d989271792 0x29fc2db84510ffa 0x33bc2c386010376 0x18ac4d0863707aa)))) (q (q (q (w 0xa1c32d86cd09da 0x198438f83e7127e 0x243441580710cba 0x2f2637589ab0c8a) (w 0x23040db84511d8d 0x149c768886112fe 0x161c0388bc91316 0x196c366882b19de)) (q (w 0x2684322890d050e 0xf9c49f89ab0c56 0x197433086eb0e3e 0x20ae1b28886850f) (w 0x3b52143c6ef050e 0x1c7c1ea8cef0b0e 0xe3c75e893f0cba 0x196c3888559142a))) (q (q (w 0xd641e448618cc2 0x2854430898b1dae 0x1bbc32d82890502 0xd8c37742819d7a) (w 0x35cc1ac89268513 0x243414089b3132e 0x3af449f82870512 0x13fc51a465b8dde)) (q (w 0xbac32d863d12de 0x33bc2c38289121a 0x1984375871f07aa 0x3af449f82870cba) (w 0x265c3128e7e8cb7 0xd8c493890d158a 0x25fc46081a106b2 0x26cc32d898b1da2))))) (q (q (q (q (w 0xa1c37586ef0502 0x1bbc4158ebd127e 0x102c53882568503 0x196e5618aae850f) (w 0x31e22ebc2050bad 0x3e474f465d86a6 0x20ae01181f08cc3 0x201a430c2911b41)) (q (w 0xb8412b48078e62 0xa0475948878402 0xc8c0918b448503 0x12a42dc48c18a62) (w 0x16e2486c4f508ea 0x249e27a842f191a 0x170a49fc07108e9 0x156c625496f8a46))) (q (q (w 0x1cda4bfc5b30b6e 0x94a4c5c10d0226 0xe5438149978406 0x26fa4d5c7551343) (w 0x15423149b386aa 0x2b0e0dd8e20946b 0x39a562c4530e59 0xf542024b458132)) (q (w 0x31e62b08ce89793 0x416393874d0209 0x382a3a6cc050dd1 0x13fc2d74c0586ba) (w 0x33a60de8dac991b 0x4d2677c5590b71 0x1afa6d0c05f0226 0x313a26ac4d50996)))) (q (q (q (w 0xb341234dad8b42 0x38741fc8193009e 0x38744474e0b838a 0x382e2d08e0a9c43) (w 0x1c8a73fc5a11afd 0x1a742d08eb387f2 0x3b1e1fc8e5a9d7b 0x94c12b82b50465)) (q (w 0x3b5603582569da3 0x8ca76bc3ed1889 0x1ae44d4427384e6 0x3b6e17582549db3) (w 0x1b0276ec1530315 0xe641994edf85de 0x8241994ee1840a 0x2fd445d4209872e))) (q (q (w 0xd340fb8bf09dc7 0x3b9614083570636 0x3b9e316852108f5 0xd5c18d8af91dc9) (w 0x3ba61ab834c9dcb 0x1e22775c3930e05 0xf9c1a54eed9c32 0x17ea778c35d1ddf)) (q (w 0x6c6504ef3848a 0x6c01082569943 0x3bde18d8ee89deb 0x3b4277cc62d1959) (w 0xf9420c4efb8ee6 0x3bfe05f80589dfb 0x3026311869d1811 0x50a780c1d71435))))))) (q (q (q (q (q (q (w 0x234c5214f0386ba 0x1e22782c28107ce 0xd42171c2e305b6 0x18e42f64f079e0a) (w 0xe445414f098cee 0xe541964a83872e 0xf5c1ec87889e17 0x122c3bc82329e1b)) (q (w 0x106a3bcc44d08a2 0x1c3c2f54f0f877e 0x3c4602782468e1f 0x3c4e0c984e90e49) (w 0x17ac70dc02d1c35 0x7e40fb83489e2b 0x173434e8eb49e2f 0x114c03184709d6b))) (q (q (w 0x3c661ae8bc480c7 0x2a02771cee310fd 0x188c2f24f1b8d52 0xa041f04f1d8b9a) (w 0xa2e140828a87c3 0x20ca1f4c28107d1 0xa0456348338502 0x1a4e1408692958f)) (q (w 0x2b921d9c2810765 0xa045424ae58502 0x2b8e1408ae2950b 0x2e8a5c6c2811719) (w 0xa045d44ba38502 0x1b1e14086c69753 0x290a162c2810589 0xa045fd4a438502)))) (q (q (q (w 0x300e1408c0297f7 0x3062543c281150d 0xa045f24c198502 0x2fc61408bf097cb) (w 0x2b3a5bac28116e9 0xa040064acf8502 0x2dde1408b76801b 0x3122515c2811455)) (q (w 0xa040094c498502 0x5e14080168027 0x2fe24abc28112ad 0xa0466b4bf98502) (w 0x31de1408c7699af 0x2c2a66ac28119a9 0xa046764b0b8502 0x341e1408d0699db))) (q (q (w 0xf72473c28111cd 0xa0469a43dd8502 0x1036140840c9a6b 0x35a2555c2811555) (w 0xa045dd4d698502 0x35861408d609777 0x38da71cc2811c71 0xa0450b4e378502)) (q (w 0x38961408e24942f 0x31fa71ac2811c69 0xa047304c7f8502 0x3abe1408eae9cc3) (w 0x2b4a3f4c2810fd1 0xa045524ad38502 0x22c476b89148503 0x3c7e08f813e954b))))) (q (q (q (q (w 0x2b4214bc297041d 0xb6c3604ad195c6 0x94a790c6b90d36 0x3b8c48f4f239abe) (w 0x3c9600688109dc7 0x223a793c125069d 0xbac3604f2997ea 0x3cb615d8eec9e57)) (q (w 0x90c17e86a11779 0x2ef600b87d68d43 0x14542848e35001a 0x5c00987ee9e5f) (w 0x70c4534f31801a 0xc6c5294f339282 0x3cd63178cac94a7 0x3c9279bc3b507c1))) (q (q (w 0xf82792c0170026 0x3ce620c841f05fe 0x3c660fc81f71e31 0xfe450386d70e41) (w 0x5c3d34f3b823e 0x285c20e4f3d801a 0xef41d68f3f87c2 0xfec6bc4f419e72)) (q (w 0x64a7a2ca871e87 0x32608e80c9070e 0xe341a481811c95 0x606140828b0642) (w 0x2ef21c3c39b0e15 0x1e321c6c00d0026 0x21225dec391072e 0x29c3474e4b836e)))) (q (q (q (w 0x3d1e0bb8717014a 0x1c8a741c3fb1d05 0x71c4244f498d2a 0x74c4254849837e) (w 0x27da424c849111e 0x19942ed4f459e8a 0x290c5728a208bb7 0x6944234a2187ee)) (q (w 0x3ba611d8ee89e97 0x3ce41d583bb1e7d 0xecc17a80dc8757 0x27c0b88177030a) (w 0x3cfe06180dc9e73 0xa2a7a6c05d026d 0x10327a7c2f70606 0x54c1454f199e32))) (q (q (w 0xecc0bb8173014a 0x3d4e6ec80169ea3 0xfd41f7c3ef0515 0xbcc17f81809eab) (w 0x1c720c0c3e7082e 0x3d5e23284df09c2 0x311458e84e50b4d 0xa0652182809eb3)) (q (w 0x318e2d185a518c5 0x627adc6a50d99 0x3d7600680170026 0x3ba27afc2a50e31) (w 0xb5c5164ee98636 0x168c2d28e9c9ec3 0x148432386ce9ec7 0x4247778b909ecb)))))) (q (q (q (q (q (w 0x3bbe1918e129723 0x18bc34e83030d91 0x3cf60098f3c9ecf 0x27fa7b4c6990d7d) (w 0x3d927b5ce130db6 0x38a618686471c52 0x3d962cd859f1e49 0xa2a7b6c50f0b8d)) (q (w 0x3bf27b7cf551596 0x18bc7b54efd877e 0x3a9411582689ed7 0x47c0e5814284d3) (w 0x494091895e9d4b 0x399673285fa9ee3 0x1b944914f738c66 0x3dde1fb8e389eeb))) (q (q (w 0x290a7bccae90d7d 0x34645714f7b853e 0x2f9e2c38be69efb 0x6427bec31b1ef9) (w 0x3ac41374f7f9c86 0x46408e895e9d63 0x144428e89309f03 0xa2c55c831c9f07)) (q (w 0x16642bd8930863b 0x6f472f4f858b3a 0x3e1e29385ca9cbf 0x24c27c4c59f1261) (w 0xbbc4324f8b8b46 0x3e3e17784069f1b 0xcfa7c8c1d90829 0x1cb47554f9395ca)))) (q (q (q (w 0x3e5e3d988209f2b 0x19b27ccc6950bf1 0x15ec00b466d8cd6 0x3e5c2044f9b8ada) (w 0x3e7e1f687209f3b 0x133636084cd0d75 0x1c927d0c7611a29 0x24c42d28fa38d5a)) (q (w 0x4da7d2c6dd15da 0x1f1c2394cbf997e 0x44450388c29f4f 0x1a9c5404fa98212) (w 0x3eb635389309f57 0x3ebe2cc859d1261 0x4a7c5c5a51f15 0x3d3c7584fb188ba))) (q (q (w 0x3dac19089db09c2 0x1f6a758c23d1c26 0x135c2324f4f8232 0x1c927b5c481090a) (w 0x3a7a721c1931c86 0x20043a74e9f88a6 0x16e4504840a8e9f 0x3ed657881329f67)) (q (w 0x11f27dbcb93084d 0x201c3394fb989c6 0x6e428285b8900f 0xfce1f98aca9f77) (w 0x3c32565c50f1261 0xbbc62e4fbd8e5a 0xd427dfc1b700da 0x146c2e543f587ea))))) (q (q (q (q (w 0x3f0e0cf88649f83 0x24c27e2c5170da1 0x6840994fc78b32 0x3f2e08d834c9f93) (w 0x5c26ddc5a11b75 0xfe45b44fcd82aa 0x3f3e0ee83aa96d3 0x191632286331345)) (q (w 0x107e0ea8b8d083d 0x10227e8c5050d7d 0x3f560de8fd385de 0x3f5e38b86831261) (w 0x3f527ecc0c501c9 0x3f6e28281bd1416 0x15e62b585791261 0x25ca7eec4630bfd))) (q (q (w 0x34fa5d3c98f174e 0xfec58e4d3f85de 0xecc4fb4fdf8d52 0x161c6274fe18afa) (w 0x3f962c38c7c9fc7 0x3f8e2c78fe31189 0xd6c7a086f30301 0x3f260888fc88303)) (q (w 0x16da7f3c3b30e29 0x2f4a7f4c6b915d2 0x18dc4c94feb8a02 0x367c1f04fed8c56) (w 0x1b163628bf89fdf 0x31125fcc06f15a9 0x3fc6379871f09ca 0x2b327f9c81b1d35)))) (q (q (q (w 0x31845154acd8372 0x312417c83050dee 0x6e472b4a2b8836 0x229c7998efc98c3) (w 0x2eec4514e579186 0x2176472885d117a 0x3b4412b877505c5 0x3bf61c783328eeb)) (q (w 0x2ddc20e83ad1891 0x1baa799c3e5039a 0xb3c3574ff58c7a 0x1a7e34f85fc9fef) (w 0x290a7fcc67f07c1 0x28527fdce5b0cfe 0x24c27fece5b1ff2 0x27dc25f8fff8a9a))) (q (q (w 0x3fc43548c03142a 0x367c1f08c45163a 0x3fe43644d9f91e6 0x3fe669a869d1cb6) (w 0x40064cd86111369 0x17a2801c07d12bd 0x9ba21fc43f0446 0x2c72525ca4b142e)) (q (w 0x1aa42fc50058d52 0x3fe63168ff8a00f 0xd22804c45b0bf9 0xf84802500b87c2) (w 0x266a802cc03077a 0x8d4134500d840a 0x2bc4199426986b6 0x1a7e22d869e95e3)))))))) (q (q (q (q (q (q (q (w 0x401a7b3c67f1ecd 0x2a62569c28b15a6 0x19fc1454a998872 0x18ac3168972a00f) (w 0x19fc14f86c8a01f 0x2df617e8b7ca023 0x5dc0aa80af1261 0x224801501382e6)) (q (w 0x39ce739828aa007 0xecc1e386a51c6d 0x1a8c7ff8720a02b 0x19fc33e8e371486) (w 0x1bcc4798a150e2a 0x405e7c58c4e9fff 0x2282361c6c31c6d 0xa742f35019835a))) (q (q (w 0x19fc3614e2b9c56 0x406e70688828d87 0x354280ec11f0281 0xabc0b74d518c46) (w 0x40863548e36a03f 0x258a811c6af1639 0x35ba5e7c711179e 0x313c4574ba19742)) (q (w 0x409e7aa8832a04b 0x40a603581b71951 0x3032815c7331779 0x3d8c6274c0d86ca) (w 0x1a147aa8e729ec7 0x17c09b4e738e2e 0x6ec0388cf2a05b 0x40c67ef83b2a05f)))) (q (q (q (w 0x1c5257ec1bb15f9 0x12d44b15031a062 0x40ce0ed80e4896b 0x1c42811cff12045) (w 0x198c79544b5896a 0xfd612183f4a06b 0x317603881ad18b9 0x2c1e3428f5f160d)) (q (w 0x2ef27afc9c31e55 0x2b04621503785be 0x40e600d8ef51583 0x38661ec8e191e19) (w 0x37b2766c6971d99 0x47c7214ded8be2 0x29c262503b87f2 0x3f1e7e385c4a07b))) (q (q (w 0x6f4505ca0b0815 0x41060ff832ca07f 0x502541c3291505 0x14fc58c50438112) (w 0xbac0dd8afd205e 0x1a9c4ee504589fe 0x412603a895ea08f 0x32c06382d31fb9)) (q (w 0x32e18d8eac818f 0x355a34fc62d0d3d 0x181454e4d5786c2 0x2dee2d28b7a953b) (w 0x175a73fc1cf1cfd 0xd9c7be45d78c06 0xc76572831c86cf 0xeaa756c1dd1555))))) (q (q (q (q (w 0xd6c7a043ab86b6 0x3d8e6d68f629e83 0x115a3f4c00b0fd1 0x3c06444578846) (w 0x28861aa8a208193 0x3b32336c6570cd9 0xb340634ecd8cb2 0x3ac63178eb0818f)) (q (w 0x356a5d0c6031741 0x114c3bc4d5b8c22 0x3df636b8fa48ef3 0x2a0a79cc00b1e71) (w 0xd7478c4a839dea 0x1fa60ef87e89deb 0x1de2064c4950191 0xfec7be44238846))) (q (q (w 0x39ce1d98e728ef3 0x341a78cc1c11e71 0x3c6c71c4f3991de 0x30543fe4f1b988a) (w 0x187c30689a2982b 0x1c6437b90069efb 0x4e27d2c3b30e2a 0x3dc27eec1b700da)) (q (w 0x1b5c1a85007813e 0x3e262cd8f88a097 0x28d2826cf431f49 0x3a447178eb109c2) (w 0x327664e8910946b 0x2f6e7aa8bdb1edd 0x2fda702c22d1c09 0x4ca5fbc5a50d4e)))) (q (q (q (w 0x3b2c34d4e91835a 0x3ac60aa818e8d37 0x34a2765c25d1f8d 0x2e9c76585790b3a) (w 0x21a22bcc98f12e6 0x22d25d3c1b50376 0x3400b80131832 0x2a0435186a5093a)) (q (w 0x2b0656082569a53 0x3b2e2d283fb1f45 0x2ada7d1c0810281 0x2ade2e686250d4e) (w 0x1e3a7e3c5110b8d 0x4146173904f85be 0x290c33f90110e25 0x1c4e3798e5b0d3a))) (q (q (w 0x15ae2b5859b0b89 0x35426ebc5091bad 0x290a716c5cd1c5a 0x30ca7b3ce5b1ece) (w 0xa027b3cf6703f6 0x5c45a428186c2 0x7dc0fd8c96a023 0x5c006842a992f)) (q (w 0xc8456950538026 0x9d41c88786a0ab 0x1e1e51d883484eb 0x1c409c90578eb2) (w 0x416e23585b6a0b3 0x3e9282ec6eb12e5 0x2c8a350c5830d42 0x2c8e10280710376)))))) (q (q (q (q (q (w 0x22a4813827b1f49 0x4d40d688c50212 0x1e1c3ac8c9d1f92 0x1c4591898f0aea) (w 0xddc49589111336 0xff4389862b201e 0x3e9466e88f29f4b 0x409e31587129f4b)) (q (w 0x3e967d2888b10de 0xe3c1cc8d631151 0x266c4da892b14ce 0x417e0dd86eb1222) (w 0x434830cfb50661 0x1d063a08132a0c7 0x1dec20482bb1545 0x1ccc5de87870f56))) (q (q (w 0x418c654805f00ce 0x417e7d2905e9547 0x2c8e4cc8b2312e1 0x1c438a85831139) (w 0x299c654838f0732 0x419617582050c26 0x161c2c78c4f1179 0x41944b484ff205e)) (q (w 0x41a637981bb20cf 0x3cf435c857f1921 0x1c7c7f885a30d2a 0x3f2445783f9189e) (w 0x1ff43fb87611036 0x161c812506b8de6 0x409683585b71a9e 0x266a835c7870f55)))) (q (q (q (w 0x380c454506d9402 0x3f22701c38f0732 0x36b43c388c50eb2 0x41b683686eb131e) (w 0x95a837c6eb1369 0x81482e80711422 0x4176375899a9423 0x41b417586131421)) (q (w 0x2442508d05d20de 0x1bac495505d8dd6 0x3e9482f905d1422 0x2c8c37990669423) (w 0x2a8a591c1bb0c62 0x26d4533820505d6 0x2c8c4d6895d1336 0x4092551c1bb0c02))) (q (q (w 0x243c318890109fe 0x6ec3008aa31222 0x1ff43798a1c9547 0xe3c3ae87611036) (w 0x1c427f90450272 0x23e431882eb1236 0x6ec551892b1252 0x377c67c4a1d8c02)) (q (w 0x6542b585cb04ba 0x1d647e481391186 0x263403885750f0e 0xa62551c99912e2) (w 0x22847ef8f630766 0x2f3a591c8e11176 0x6840d68b230aea 0x2a8c3799065032a))))) (q (q (q (q (w 0x377c2b58ca2979f 0x6842e5825d117a 0x27da2b5c575032a 0x4e43af87b1187a) (w 0x15d4038856b187b 0xbac5e7898712d2 0xc4a2b5c6311546 0x13146848a7b0d12)) (q (w 0x284c05386dd0a62 0x23144548f89086e 0x6540d081ad0b86 0x2a8e291857507fa) (w 0x21945518e0314cd 0x263c10282eb2052 0xddc4cd8655136a 0x287430083fd0ad6))) (q (q (w 0x15ac51289048ad7 0x377c7b2456b943a 0x6842e585c51162 0x1c461e8575032a) (w 0x18c417585751236 0x24ac49488f9123e 0x3e945088a1d0ad6 0x1dcc01d82328ad7)) (q (w 0x358c434403b8f0a 0x8ce533838f0732 0x1e162c186f32061 0x8cc53b81b510d2) (w 0xaec01d423390de 0x299c2048391072e 0x1bd44b1403b85d6 0x9746ef8e331423)))) (q (q (q (w 0x95c01d81950b96 0x1e1c3d5877b15ea 0xbac119887f0aea 0x22244428613040a) (w 0x15ac43988711102 0x36c401dcfa50bde 0x2a7c29789308467 0x22162978a9e8ad7)) (q (w 0x22446c0856b0515 0x29cc2f282a90de6 0x17343138a990876 0x188c389456b91e6) (w 0x151c2114a1d91e6 0x30ec486902f0936 0x187c57e84ff16da 0x1ff450e89b505d6))) (q (q (w 0x1d743b087c71036 0x15ac4b980710272 0x34aa2b5c9ad0376 0x38b450f4a1d8876) (w 0x102a50fc6230cee 0x32743af87b11c06 0x36b44624a9985d6 0x26d454c81a11547)) (q (w 0x15d450e8973143e 0xec119856b131e 0x15bc2bf8f3c8467 0xa2c4428f3c8ad7) (w 0x15ac3888b070d06 0x18943798891156e 0x173411989111196 0x36c449542338076))))))) (q (q (q (q (q (q (w 0x222a119c03b0466 0xee01d82331b62 0x3bfa119cf790b6d 0x117c092856b80f2) (w 0x416449c4711848a 0x287659e88859266 0x2c2445986a110a5 0x6e40d1894111a6)) (q (w 0x3b4a350ca1d167a 0x310c768810d0862 0x1dec3e18da1026a 0x1e1c50ec0710eb2) (w 0x24e45708a1f840a 0x1ac42f7892f1266 0x2452350c6a1167a 0x395a350c6a1167a))) (q (q (w 0xd7c82c81a3035e 0x2a664b889991282 0x22da55bc3e71fe1 0x4cc42b81111e66) (w 0x236c3c3875918c2 0x3f942db4b07a0b2 0x13fc09c87610ffa 0xd7c583896900e2)) (q (w 0x287c49c4885910a 0x287e300892f1266 0x236c45b8f3310ad 0x1f0c6888a1c960f) (w 0x81458384ff0f0e 0x6bc50f835f10ba 0x2a6444281a30372 0x163c552485d8c02)))) (q (q (q (w 0x3ccc42848858b0e 0x33cc0d181b91162 0xd7c03884ff110a 0x233c48a891b1252) (w 0x2804350862b10ba 0x24fa315c03b0bde 0x172c39584ed0862 0x3b440ca810d0ee6)) (q (w 0x1f0c6d08139026a 0x8143c387590ef6 0x24cc49c857500e2 0x1a8673c892f126e) (w 0x18043508e791229 0x17bc3158a010dd6 0x26f4099462b8076 0x1a862c781110b6e))) (q (q (w 0x18aa3b9ce7911f5 0x18ae01d87731b62 0x21d242ed00513ed 0xec31588859cf2) (w 0x23cc7fc89728c57 0x331a50ec9b520b2 0x38ac36488dd0882 0x173431186770bca)) (q (w 0xf941888f0e943f 0x6bc46288651152 0x28740ca81a30372 0x24ac4da8a1f1336) (w 0x28aa50ec9111116 0x21943ce81cd1dfa 0x33cc2db806b0ffa 0x287e4cd820511e6))))) (q (q (q (q (w 0x1e6c072875f15dd 0x300c20783330186 0x3ccc0e68a2b071e 0x287c276850510ca) (w 0x81435888f307ca 0x4448304a1f9336 0x266c1028a1f118a 0x13fc6794a1f9fc6)) (q (w 0x367c50f4a2b80e2 0x287444589111256 0x106c37b8c5a943b 0xf942c183bf0e2a) (w 0x6e40d788c51152 0x222c50e81950346 0x2876315803b1286 0x263c50fc57510b9))) (q (q (w 0x18ac50e88f31286 0x26f4734403b8076 0x41c09c462b9f92 0x26f60388621020f) (w 0x256e379895b13c9 0x202a50ec5831125 0x117c2b54a998722 0x30e4434456b848a)) (q (w 0x2bbe121828a954b 0x2c1e2b7857f1c65 0x40dc2044b3d956e 0x27c0bb4bcf880a) (w 0x30f606281929873 0x189c5394c9d8b3e 0x11042f54ca38b9a 0x1b8c01d4cc78d06)))) (q (q (q (w 0x33ce6df88a88077 0x34262c18e8d1286 0x3eb2688ce8d1fc5 0x1a247c5872515da) (w 0x266c66387788d13 0xacc5de87330416 0xe6445486890516 0x1c5c198832f03fa)) (q (w 0x412c36d86dd0642 0x23cc4ae89ad06a2 0x44c46283f91286 0x8f40848111021a) (w 0x96c2c38e468417 0x23cc344828b1d06 0xc8436e86db2096 0x18d474a468986a2))) (q (q (w 0x27c422589ff0c5e 0x22a434488c51a9e 0x1b6c38b832f0732 0x273411e83512096) (w 0x4cc3b087fd0eae 0x312a344c9430376 0x353c0bf878f0a92 0x231416f858f0c56)) (q (w 0xe447b383f9136a 0xf545ee8ec5072e 0x1d5c3b3895d135a 0x1d843fe875f0f62) (w 0x3c62315c1bb0266 0x13fc43289730122 0x7047c647798a0a 0x39cc34a84b90d7a)))))) (q (q (q (q (q (w 0x16dc2c38e830e4a 0x26d437988f30ef2 0x1de67b886631ece 0x33ca13cc27907b5) (w 0x1ff43ae881b0ef2 0xf6e0dd81330ec2 0x11fc13584371ced 0x38bc0fe80910c6a)) (q (w 0x112c198886512e6 0x27c4276850509fe 0x26d41ed88c51a9e 0x1a243798f670e2e) (w 0x1d844e687fd0c56 0x6ec10581330eae 0x8f46848e8d1286 0x15bc661420b8076))) (q (q (w 0x18ae1c7832e87b7 0x704737420b8416 0x3a9c156828b0792 0xf5443283510642) (w 0xe3c205840501a6 0x4242ac84ed13ee 0x16cc2db88c500b6 0x6ec7e481390266)) (q (w 0x344474688f31286 0x277c4984689847a 0x1fe43d586888ef3 0x82c3cd8a3b0ebe) (w 0x3a344c7420b8076 0x24aa105c03b0416 0x82e01d820b1d1a 0x399a344c7611661)))) (q (q (q (w 0x18ac5274bbd847a 0x2a8c7e487591476 0x18ae746892b1286 0x82a551cfa70eb9) (w 0x99a105c03b0c56 0x285c29b802b1936 0x48c7b886dd0642 0x208c1f284990692)) (q (w 0x1266479823d06b6 0x60674688f30301 0x24403b85cd1779 0x104c0f48a4b04d2) (w 0xefc1de83ad1806 0x8f41ad8f410302 0x606746849911e6 0x2194185850704cd))) (q (q (w 0x4c402d806d08d2 0x1ff43f987610ffe 0x266c27f85b71672 0x18d431489b512e6) (w 0x68c0c086010c5e 0x1264462858f0222 0x3a3411e835b131e 0x82c74688f3143e)) (q (w 0x109c4ff41318076 0x256c81041818856 0x284a0f4c5751fc2 0x3c6a105c67d1bba) (w 0x4c2134c6f30b42 0x3a3444541318dc6 0xee01d81310dc6 0x102a098c57504d1))))) (q (q (q (q (w 0x9a61cb8333051e 0x2a92147cb9912cd 0x38e21d6c38f0732 0x21ac1fd86a7160e) (w 0x161c2c78c451502 0x3f9a1dfc6f310de 0xba412b44138b06 0x4c00b842488d3)) (q (w 0x12662238441093a 0x335400b84290a71 0x141e24e8013001a 0x3a7a315c1bb0e99) (w 0x208e23a8473085e 0x27fe03084531389 0x34ea395c72b1df5 0x40b2509ce3109fe))) (q (q (w 0x44c4ff4a178226 0x287e6d88a2493ff 0x1ec4525cecf04ad 0x4dc3ae875f0efe) (w 0x25a2583c2eb154b 0x330e57089710c26 0x14c4297849d084d 0x116c22f843d086e)) (q (w 0x18c424184850a6a 0x28e40fb842899e7 0x11dc36c85310bf6 0x33cc29a853b0056) (w 0x6dc6de44778c62 0x287e66e8a1e9473 0x3c32679c6e31151 0x37345124d0985ce)))) (q (q (q (w 0x40842094d118aea 0x34ae379858312b6 0x33ca69dc2bb2055 0x1a9c24c4cf381fe) (w 0x1c430f8b069ac7 0x1b8c4798d2a960f 0x292a679c03b19e6 0x16da525c7b30f06)) (q (w 0x1f2c3fe8ad70a7e 0x6ec1758b071496 0x2c1e30f807109fe 0x2c1c14c90051131) (w 0x229c44a889d1eba 0x236a6cfc0ff1126 0x232c46988ef160e 0x367c6eecd651a56))) (q (q (w 0x313c5918ff10b46 0x3fc0bc8ec707f2 0x2c8e7468a01143e 0x367e45088e11a55) (w 0x13fc701ccf1026d 0x4440d1858f00e2 0x229c4478895113a 0x1c4a6eec0ff1bba)) (q (w 0x33746ee4713992e 0x3fc7468b231b3e 0x2a02591ca01143e 0x37763538d9f8b4a) (w 0x38ae24684910b4d 0xee6798b230075 0x30ea591c695165d 0x3c92679ce311a46)))))))))) (q (q (q (q (q (q (q (w 0x168c2d28e2d8afe 0x396c6c18d051c72 0x24aa682c6f3119e 0x1ae2717c03b0dc6) (w 0x1a0c40d89210c22 0x1a542db8f250fee 0x306458e85870b46 0x27d44ad8e390cc6)) (q (w 0x13fc37988cf0dfa 0x27d42b78e2c93eb 0x1e144948897035e 0x233c6ee8d051fbe) (w 0x23e24faca011236 0x1ff43b08e8d1656 0x280448d84ff0b6e 0x22c42c781a30222))) (q (q (w 0x38bc50f891f13ea 0x409c49449f58076 0xec4678e2f13ea 0xbc01580de93eb) (w 0x41643b81049a0b 0x40e26eec1c11ea1 0x2172716c61f0046 0x222a59ec86f167a)) (q (w 0x391e4fa8e2f8dc6 0x282e27f82eb1415 0x6d450590271111 0x21c443a8869075a) (w 0x21bc7468b3d1a56 0xefc500887b0de6 0x391c50f887f10e6 0x40744f043ad93ea)))) (q (q (q (w 0x3bba017c02f0056 0x1624fac3610236 0x16623085ff09d2 0x37a0a3c35d028d) (w 0x10947074b3d817e 0x3400b849d0852 0x97446e851b0026 0x20ca707c5750b96)) (q (w 0xdd46f4483387c2 0x395e1c788789c8f 0x10ec31c8dfb1b29 0x2adc1d34dfb8cee) (w 0x14ca737d0051ccf 0x47c5024e738a5e 0x3a568028ffc9cef 0x1a8c54084d90d99))) (q (q (w 0x38e433f829f07b6 0x3ffc47986f31486 0x18b468e4e9f87ee 0x7dc0fd8c970bfe) (w 0x1b741a44ea78022 0xf241c08cd09d8f 0x14bc704895b0b9e 0x3a7c72d4ecf8ade)) (q (w 0x219403689729da3 0x3bbe29786de9da7 0x3bee0fc81fb093a 0x3342687cd0f0a71) (w 0x3b3c7ac4efd8642 0x1b943f74ecf9cb6 0x340098cd91dff 0x38e42b785a7002e))))) (q (q (q (q (w 0x16a480a8e991d9e 0x33663798d031df6 0x3d62787c3810dbd 0x1c5433f856f1486) (w 0x16a477d8cd9142a 0x1b3266ccd030de6 0x3bfa78cc67f053e 0x5400580111d4e)) (q (w 0xdfc78c83c9202a 0x1a8c54084d91fe2 0x104c7674ea799b2 0x2c742b786a50e2a) (w 0x3c3a209c6f31eb2 0x34009828b0852 0x168c2e7849d002e 0x1bcc6228e5b1b36))) (q (q (w 0x16946944ecf9b46 0x3b3c71c8efb092a 0x1bcc704895b0e2a 0x34a66d18d0302f2) (w 0x3cc26cfc6a31b3d 0x4c21581f30dca 0x15bc6cf8017001a 0x38e20f9cd031a52)) (q (w 0x2cda694c6f307f6 0x3ed441a4d9f81fe 0x4e241ac0ff035e 0x2bc409c4aa39546) (w 0x368e1cc80ff15e3 0x35da57dcafb08e5 0x35de1cc80ff147a 0x2152767c6370dd5)))) (q (q (q (w 0x1b543318539085a 0x24641c78bc30e2a 0x141a5e1c7ff0aea 0x172c12e88dd0a36) (w 0x141e2ba84111436 0x23847b18a430825 0x360a209c95b1a06 0x1c468a48dd8b32)) (q (w 0x3d0a77dc9731437 0x23cc41d4f0f8b4a 0x81c21885d89e33 0xfb46cd45d98c32) (w 0x3d0637288829e37 0x172a6dec1ab1b79 0x14242e04f4383c6 0x3d6628a85c09ea3))) (q (q (w 0x104e47088e70825 0x3aea7aec9190ef5 0x239c43f891f00e2 0x238448282eb1c1a) (w 0xa641c7898d130e 0x6b41028da291cf 0x3d8e36a8c009d77 0x141e2ba85071b85)) (q (w 0x1c5425a84110b95 0x10462ba85071ec6 0x217a283c6c31c21 0x22fc17481c51f0e) (w 0x1dec4528d1504ae 0x8145e18ebb0eb2 0x1b944b5890900e2 0x17725e1ccdd0aea)))))) (q (q (q (q (q (w 0x127421445dd8aea 0x25c4304896a893b 0xd6c2444dc39efa 0x3d962ce8faa9ec7) (w 0xfba7b3c5870a89 0x38da1f7cd9b1e1e 0x19fe1c78a150cfe 0x11a2787c79f1015)) (q (w 0x3de60fe846980de 0x14d40a085311a81 0x4642124f7d9afa 0x35f47be853b023a) (w 0x37e60d48df89efb 0x24ea7bec5831ef9 0xaac0134f898dca 0xbf4145402781c6))) (q (q (w 0x3e9614f83129f1b 0x32ca7d3c08f0909 0x159a7d5c2eb0c3a 0x12e46ce45678f22) (w 0x19c4c547918b06 0x314e0338c529f5b 0x102a7efc0671661 0x12121cec39d05c2)) (q (w 0x17343294fe38c4e 0x198c0fe85eb0bda 0x2f4c3608257085a 0x2f4e23382ed00de) (w 0x3cf27f2c7270f6d 0x17aa7f3c5190a1a 0x15742d94ff98db2 0x253c0a2455d8b12)))) (q (q (q (w 0x19042424ffd8a76 0x3b627ffc43b0126 0x10d276cc6570cb2 0x7e239846d003e) (w 0x5da691cd230dd1 0x14346fa40998132 0x3df60df8f7ca03b 0x408608080f90e6d)) (q (w 0x11fa7ecc50d1fb1 0x10a2320c6410876 0x3fc6df5025801a 0x2b7e2288ade9b7f) (w 0x2bb2105c5750415 0x12c23d4aed8a5e 0x4941a85027890a 0x393e1cc8e4ea057))) (q (q (w 0x40b628585170019 0x3b524b7c1db12dd 0x9148154ed585da 0x8f41aa865ea057) (w 0x3b061118ec08cbf 0x3d7e3028f5f1add 0x2622817cb55199d 0x383432850318dca)) (q (w 0x39e449d4651a05e 0x1b8c37289a5205f 0xe6450e867ea06f 0x2a042ac8587155a) (w 0x3fc435189f707aa 0x7cc66c8ea714ee 0x2bf20f9c3fd199e 0x2c1c834467f960e))))) (q (q (q (q (w 0x1b944d189091106 0x7ce328903703e6 0x160c20988e712c5 0x18140388ebb1142) (w 0x261c482898f10fe 0x1b8c37981f31312 0x7ce81b83fd0ca2 0x3dd40f986e512d5)) (q (w 0x193c5e1901a83e7 0x186420886eb1276 0x26944c989090dde 0x104e0f986e30dca) (w 0x193c7068bc310f5 0x181420886eb1266 0x25ac4b489010dde 0x7cc371841312e6))) (q (q (w 0x23a468341f39eea 0x1b940f986e3134a 0x10463718ed083e7 0x7ca209c9190fe5) (w 0x1e1446244118822 0x23cc0da81a91152 0x1ecc516871e8ca3 0x353c11987fd0d2a)) (q (w 0x161c11947858b1e 0x1bcc38f8c450d2a 0x10242ac8b4e91cf 0x231447383d51a52) (w 0x23cc37986510f0a 0x266c30c82eb0dc6 0x194637189b509fe 0x10443288e6f1285)))) (q (q (q (w 0x25cc479898f03e6 0x3374208c6e31222 0x174c12b465183e6 0x13fc1758c431e56) (w 0x174e40d87c70efe 0x2abc1c78559188d 0x6ec3d787f70816 0x174c4728d068f0b)) (q (w 0xd6479c82eb0f0a 0x239a3c2cae100e2 0xefc0da85b7182a 0x222443484ff05d6) (w 0xeb45208ae10f0a 0xefc4658d06877f 0x236c68343bf875a 0xeb43288411077e))) (q (q (w 0x238468343bf83e6 0x7cc20883ad077e 0x19467068410877f 0x30c23c2ca0f10f1) (w 0xefa465c1b50732 0x2047a743bf8ca2 0x71c6a181490286 0x342c4698d068ca3)) (q (w 0x7cc20883bf075a 0x7ca1dfc4111c1a 0xefa0f9c3bf143e 0x1b8c78c4411944a) (w 0xefe20883bf03e6 0x1dfc3d88e0516e1 0x1046175875d0ebe 0x31b42fb8ab10515))))))) (q (q (q (w 0x1c7c36986f90df6 0x239e1f3869d1a6a 0x258e4d484ff1db1 0x512507c2eb0d75) (w 0x1b0c3474a1d8112 0x285414c85df0552 0xa6653a8be515fe 0x177e4928d1b1279)) (q (w 0x14bc2f286790b09 0x10ec6ca853b0db2 0x1b0e2c885b48d1f 0x1cb43e8855f0209) (w 0x167c7e3410590ee 0x167c6c685c2924b 0x28b630f8e9a943f 0x16da465c2eb1195))) (q (q (w 0x158c5fe4a41837a 0x199430986ba95c3 0x2fec1d48cec95ff 0x1af25e1cbd51752) (w 0x1b8c49a4bd59f2e 0x30062978c0097f7 0x122c085810f0e6d 0x6dc0d0884a982b)) (q (w 0x22cc0cf8852988f 0x15c1a84c6d988e 0x4be51e812e99b3 0x237a685c59918e9) (w 0x350e4798d298dc6 0x27f473c83ad199d 0x9fd8aea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,812186592599971416576866459718),(19,515044718533180521813973803150),(23,544759511011474145549510393989),(29,76473081297118850762317849),(44,69823804943402543954854023),(49,99135754523020228232028167),(76,990895282853224461),(78,277323052425788736680382013444),(89,108313439240333),(99,8523413685532506710159),(100,67103020661321796974485639),(101,125906229338245),(121,116010960257179),(130,20771337599837721755763337266649415684),(131,4464580457792821952520),(151,18135842793220184280825864),(152,1139537714418565279),(163,869282699281612936),(166,2150128559605231334346751075393563),(181,703187724824897537175839735820),(186,7564052382712339865754),(192,70126220694607953212260484),(195,8228238736214193266828),(196,552174456161016907438387986568),(198,68010268423848631332905102),(244,1139537714418565277),(248,19949194611138482535448580),(249,9335174022961997086807),(260,11363649248705133256724),(261,1139543211977056457),(262,10773348923201055662084),(263,10773348927599370608644),(268,1008912431551160473),(274,810742502202318980),(275,1026915284316102788),(276,1026919682362613892),(277,1026919682631049348),(280,89464348038143194538647559),(281,279807698175895012607363776544),(283,1076487317018214562),(291,1035923583082487942),(293,12953493661),(300,76168082456773482059890720),(301,69823804902881143901438114),(302,123709823770784),(305,1049442079418499241),(306,8892344075503711551645),(308,96725429056282854917668884),(313,1324114368560160774),(314,6247229765882245932743214602797062),(316,3910993502291873857566),(320,774712055513161878),(323,257511175429753319072771342344),(324,2039977),(325,102266259734690),(327,9187519003378930417736),(328,1711436584655921197),(330,257520848090887012944982867976),(331,10773389486384832880644),(332,1139547607271907490),(333,126034501461787381667758092),(354,105015844151461),(357,99517547618454),(369,14610330271413866733609),(370,1248986025796747394734326425294449235749904430),(395,1080969475564830864),(396,15302459539),(398,6678505075586893078685),(405,160950945671151468505186172948),(435,869298644079419554),(438,16711590041),(441,833250051756654632),(446,1878035133500973082),(449,9298023808193998979227),(451,14020088505352482988085),(452,124258908332187),(453,1711436585461260333),(454,1135026966690889852),(462,11806208965891655467037),(467,1139547058992545912),(469,869287647687999645),(470,1139537711398584407),(473,1139514621251829917),(479,1139536063473451095),(485,113260906021007),(486,1135012671898681500),(487,1130509071935774876),(488,1135011022027219100),(489,230905831325756),(493,1139547059999326328),(494,8892199939423304171680),(496,106115691282594),(500,869299742987010207),(501,869295894964854944),(503,1085481321193816223),(505,8191196629828961018006),(506,1040429382202810518),(515,2535581005434108737882547498123296),(518,1139516820946174112),(520,5699797850618992513014803787415577),(521,1589826197825953833),(527,58337459990954185596313753),(529,262470492369517729969126883367),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(537,1787970838340345860),(538,1459221259950268420),(543,8560320698774204096645),(548,1049450876786745509),(555,262474119257666047147497807878),(556,12027736550504854511622),(561,113263121064070),(562,126457663250566),(564,89464347903048400192700433),(571,1121523315573915849),(579,12396716470724299653136),(580,106115490054320),(581,15053020595190753755202),(583,923326993851793540),(585,932334193106534532),(587,9298244508218461790415),(588,125908712800453),(589,13577312602188096593959),(590,65894242622850078675615876),(597,1711436584052170821),(602,9335178533160573698257),(604,72544293960510362747142301),(614,13577312604388730724400),(615,708130115216726802933680914454),(618,13577312602189103489072),(643,1139543212514091170),(662,137454054547615),(677,1860038329325281306),(681,1794203),(686,12986944727088997072925),(690,262472305979671133941301526556),(691,307041169708493860410606764060),(693,8523301073000156242055),(700,9335169481973605072968),(715,262472003637517751443241058334),(743,15436906723),(745,8620303887436636415292257262182408),(747,107599010140683813456879657),(748,1603336997580382213),(749,107599010140684363212816420),(750,139104932896993),(751,14020390286112150356075),(789,36573843402994766265679897),(800,8449545644995675234440),(802,1121524411662205030),(808,8855265905133464199280),(813,279803768724151286813908172808),(814,8486371573100229017768),(815,127006345175209),(816,17614096554156082120614521895129235460),(822,309519165997544756919495245870),(825,13429734148748914294828),(826,257520848090832965900827885576),(831,2292152471877090238220027570757657),(836,15975119076206586167301),(837,1135039063399366860),(838,1135039063399366828),(839,76171219011326188675735708),(840,1135039063399170220),(841,76171219038349435975631020),(845,33551602663459632861003820),(847,1085494517682479270),(848,29319661219429147404869652),(855,1080995317645164718),(865,106389051208812818512216095),(866,1085495616254386338),(867,1085473625216401568),(902,1130533811484336284),(903,76473007717346079250292900),(904,1040442025512673415),(905,139104396050663),(915,1751936540138848260),(916,1873533183140954144),(917,49183545467200383874201322732220628996),(918,1787965337157812228),(919,1085495069048963248),(920,1751958533056086060),(921,1823994134176776196),(922,3318039),(923,1842008532686258180),(924,99516138307731),(925,229252201357332),(926,3514653),(927,11843318661460032880688),(928,28412966809682178847457300),(929,178283314408939000453610389508),(930,3318025),(931,3350797),(932,3481873),(933,3547409),(934,4464580475937247166496),(935,1896106160080879717),(936,16712081577),(937,25994340227052891329839108),(938,262470492037476332793191841836),(941,3449113),(943,3514649),(944,3547417),(945,103366442524819),(946,3547421),(947,3383583),(949,3547423),(951,3252517),(953,136900472471592),(954,49183728018801824099406388264465137670),(956,1117013667693035640),(958,3449129),(959,3481897),(961,3547433),(962,1445711009750097961),(963,1878056573507805204),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(968,76473782543651417588236445),(970,194067829268500),(971,4612194980714644938793),(974,3547445),(975,14942340130748496445506),(976,11806425149670160670752),(977,1802419),(978,130857119236286),(979,756685010740740136),(985,3547457),(986,3187055),(988,3252549),(990,10330316306611169271816),(992,103669558433004410817028104),(994,13614165544744260255752),(995,3481929),(996,3514697),(998,13134550210374026240036),(999,1026900988382969956),(1000,14610298737421724516418),(1001,900800198816596040),(1002,864771401797632064),(1003,1134987379439861884),(1005,1080944183911415920),(1006,1135030266031128732),(1007,1589822351347335190),(1011,80273342496854),(1012,58337533764408135539343493),(1013,8560027896621925318728),(1014,53199193175658590463164552),(1015,1035908187637710950),(1020,3514721),(1021,684627416702812184),(1023,3416421),(1024,3449189),(1025,3481957),(1027,277331515939669825596911108140),(1029,14905446628855839596585),(1030,1008886589873487968),(1032,810728206269186100),(1037,3481969),(1038,657604719426961424),(1041,29961965646353279914391515904291907012083186728964),(1044,3088705),(1045,20856405592772658254225414),(1049,8523265057948509159574),(1050,30528955852333008499712022),(1052,229256563884092),(1053,139104395993250),(1058,1139534414273069190),(1060,725163654659670032),(1062,14020556928097073471548),(1066,107598382910851808959569961),(1070,1139537714083274914),(1072,517249969057446105599272303691146228449284),(1078,163281503690788),(1083,548888),(1084,1387164214594281513),(1090,136899398729752),(1091,89464348029149190027550728),(1096,127558852845743),(1101,1134992872366907445),(1114,711649014467035166),(1120,10671595667),(1124,1085491220153835665),(1125,34155881083301065054822429),(1126,138554573168781),(1128,136901949825159),(1131,1026930674324283433),(1132,1013422626637562001),(1134,1126032413497762011),(1137,111225787599526599590420497),(1139,1085495069048840354),(1141,1085493419378811016),(1142,5111763974927156791759565879345288),(1144,4612194975767178092576),(1146,127006546526383),(1151,8412544059460740776073),(1158,871608923411475771952847912968),(1164,1878056573977665577),(1170,8302025738897511932049),(1171,881519697280694527320983674912),(1176,1117012568181407864),(1183,99135754491495030840434713),(1188,1878060425221546020),(1190,8892362091551219843205),(1191,887298197302730884),(1193,1116976830361927800),(1195,123710025072775),(1197,16980345005),(1199,1116972980930379896),(1201,13577884560991651110985),(1207,8302034753246343700625),(1215,8276094665860639745236720700375072),(1221,15089828501747556081668),(1227,89464347812963213304201221),(1232,1711436585125765173),(1237,517249969098023311461261407400700556984364),(1239,4464580475937247068192),(1241,104465752727702),(1245,626473226892776309469433274421),(1246,4464440851152645595156),(1247,104465954152598),(1248,779213455983091866),(1249,3023205),(1250,28412966809682178847457288),(1251,3579060201952221798408),(1252,12618009843414641926166),(1253,869298094323679385),(1254,3383639),(1255,3416445),(1256,37783101264009320020279328),(1257,1589839395522650204),(1258,4612172460519766851616),(1259,4612140935322375135264),(1260,131401304367238),(1261,1071984270166614182),(1262,15973728467),(1263,1802459),(1264,66498963579883554308505740),(1265,2056412),(1266,16980476124),(1267,14094508165),(1268,16845971589),(1269,37783101313563760603562032),(1270,1387141674135953433),(1271,119858781192347),(1272,12618009843414641926169),(1273,7121159369465303056526),(1274,127004935659667),(1275,16980345020),(1276,3121473),(1277,7674552683927042113669),(1278,1139534413736116311),(1279,3468379739159299039239),(1280,16711999689),(1281,137455128600766),(1282,101166211129494),(1283,101167016435862),(1284,2892097),(1285,279803768797938281253037219872),(1286,240188780329896536974230421536),(1287,111225344864161882050142249),(1288,9335133490566693347532),(1289,4464621025928227135520),(1290,16980476092),(1291,10330568516987066195975),(1292,14765629641),(1293,84628017435291377369079833),(1294,905324690440110213),(1295,68010194853064910488985750),(1296,860287045972803741),(1297,869295894964723865),(1298,139104328909025),(1299,104465953898643),(1300,1139548159779184797),(1301,279803768797938268057018507284),(1302,111225344864155832655675433),(1303,716158662683574408),(1304,16980263069),(1305,12617973941),(1306,72846304058977739768930466),(1307,2039989),(1308,10330505479785952755729),(1309,3416373),(1310,154485410668564),(1311,13758963869),(1312,12986944728737795022865),(1313,12819202210),(1314,2398346974700163596320),(1315,14765555891),(1316,725163659089330240),(1317,8782540869556344792471200375939080),(1318,1013396238090027144),(1319,16980385980),(1320,123709018071193),(1321,127006546501801),(1322,12349366422),(1323,8892402627794479456421),(1324,72846340961476933524832328),(1325,209460992057364),(1326,563003283292266521),(1327,309519165960709828213360525348),(1328,563000535318700068),(1329,37782658519624205663019028),(1330,1720525),(1331,279804976653788186213557207060),(1332,176475643224084),(1333,905310946544763025),(1334,208922041360444),(1335,9150490359409638965264),(1336,2629929),(1337,1044961022799585444),(1338,16712007861),(1339,711652310518341665),(1340,3449161),(1341,5030552625516973389041000359534712),(1342,257520848017045989606123896840),(1343,257520848090832965900962103304),(1344,16980492510),(1345,3300654586388159899676609725969095097753706514),(1346,76171182117838041390874820),(1347,1139514621721690274),(1348,279807093712985176152765308945),(1349,13614165527149926465572),(1350,229256563753020),(1351,194072191664188),(1352,4612122918174146920480),(1353,262470492037476336092465086468),(1354,11990861078954968186946),(1355,16711590052),(1356,122105418783588687511167017),(1357,101167217918013),(1358,13134545706772720951337),(1359,137454121795771),(1360,89464348029142593159110694),(1361,257515709381291294091886362632),(1362,17281282433064296493189876022012715016),(1363,37782916796576829731733536),(1364,13134536684180303421481),(1365,8892199939422029086877),(1366,29319919527907518889558048),(1367,12987016787981905764384),(1368,72846562326915467196104877),(1369,4612122919274463854624),(1370,1085498367650955437),(1371,16980238529),(1372,138000387637410),(1373,4612172442925433061408),(1374,4612172442924828983328),(1375,1441249191900184608),(1376,2292169806059954773563903186337800),(1377,96718677692073663508422681),(1378,119989097659022580941733892),(1379,7121271971551219277981),(1380,12987016787982039638033),(1381,74962293160180313788874872),(1382,10330613552982870114321),(1383,828760199515095190),(1384,869294245563105442),(1385,70126220951326327857029282),(1386,99136086609449551411879944),(1387,99136086609449551411879961),(1388,66497856896837421320347788),(1389,257520848017045989605989679112),(1390,544997683828957251),(1391,812120101642940573180854870041),(1392,309519165702428374188352077853),(1393,869298644079460514),(1394,851279847053607069),(1395,37782916774043986845630496),(1396,3023201),(1397,279807093712985204193264795680),(1398,120960977199261),(1399,1040433780048060578),(1400,18135842811238431282331656),(1401,2924873),(1402,89464680070542517336350758),(1403,2924841),(1404,101167217918125),(1405,257515709381291294091886379016),(1406,279803768023161519357078741012),(1407,111225787599531549271654441),(1408,1265547233580154912),(1409,756683907134595081),(1410,136901949825174),(1411,2292152471877090215695431558701077),(1412,864776896871931929),(1413,6789217068525882196125),(1414,2433305),(1415,6937173413731375992848760355668055),(1416,16711647413),(1417,4612100385331260817440),(1418,130856582103199),(1419,2629913),(1420,19647258394216945212899348),(1421,19647332181193240051105812),(1422,16980492478),(1423,136901613502528),(1424,154484940767252),(1425,137453852942447),(1426,1044961022799282309),(1427,1445673074249875464),(1428,180758892994059742028757147670),(1429,10330505466592283009046),(1430,12953493654),(1431,137454927200415),(1432,10330415389651463372805),(1433,89464237222577360865640456),(1434,8117414157133750182035),(1435,2213847997219260776468),(1436,29319919505397767626555414),(1437,5755947154282887159833),(1438,62870046294216368882516103),(1439,15369732229),(1440,89464237222577360865640473),(1441,16779067539),(1442,7674638256168252801037),(1443,87421711728787),(1444,235299515310100),(1445,1605725),(1446,39881383643390443131807643919503704200),(1447,1445708812874547232),(1448,96718234826099057001496593),(1449,828750302635163671),(1450,16712007833),(1451,4868332964281059952614886513688712),(1452,1711436585461653596),(1453,11806208974137992675345),(1454,1387164214124249093),(1455,76169411045734638519992476),(1456,1044961022799618212),(1457,1802309),(1458,13614165527149926465544),(1459,11806479192864883712025),(1460,136901144338585),(1461,113260906135695),(1462,279796513545776008663348224020),(1463,89464347903039054343880729),(1464,89464679944432381115809817),(1465,89620802109591),(1466,58337681387915715420618897),(1467,7121289990347775279249),(1468,99136086640974748803276808),(1469,932341340871843994),(1470,72845455265533977341075592),(1471,1044962122512515238),(1472,86871620378757),(1473,8117414164280642871441),(1474,11806208974138261053457),(1475,594283459296003503592200994960),(1476,196271215050812),(1477,1067459227310989472),(1478,869298643609600157),(1479,137454054523039),(1480,6789203507691837923351),(1481,109413756452999),(1482,8117414164280978440349),(1483,1013430875927609489),(1484,136904701452472),(1485,1130509621691539616),(1486,69520023813379008008290457),(1487,6789217068524942598277),(1488,34156213174254881670037540),(1489,7121271971551219286173),(1490,1013430876196380832),(1491,702645111263600673),(1492,72844901921771755551326367),(1493,1085491220154278048),(1494,69520245219349387025907865),(1495,905324690909896837),(1496,1711436585461653564),(1497,9224421502574499659954),(1498,309517654655852345188548050980),(1499,14093983877),(1500,14765072517),(1501,7121271963854436540561),(1502,8560329705973391630470),(1503,1040435979876712623),(1504,75564874335441879278280861),(1505,596755108134178589692453453983),(1506,106115221569702),(1507,8117414171977224282269),(1508,1441256888481579040),(1509,1071983718196297894),(1510,99139185693982980500168729),(1511,1000352269977598010409617891360),(1512,8449626707038779580580),(1513,33618195383758859511485768336414239308130097111057),(1514,11843318662559812943920),(1515,1040432680938946695),(1516,1130533264211607716),(1517,549697367230418014353709252753),(1518,19647332235236435579551764),(1519,9298023808193663434908),(1520,1031425481885761669),(1521,131403989008559),(1522,1139514621923074210),(1523,137451705065567),(1524,1080943079768596521),(1525,1445724207446794300),(1526,8191183127276483240086),(1527,1391669466240679972),(1528,828761848782536854),(1529,8117414159882596360325),(1530,12148007065),(1531,8523328117690885988497),(1532,99136086609449551411879953),(1533,12885893184),(1534,309519165702428384634585186336),(1535,12349513891),(1536,16980386011),(1537,1139516821281816738),(1538,106114013405334),(1539,15973466291),(1540,132506655170758),(1541,8855301925678172479529),(1542,136899936379033),(1543,12148048025),(1544,1085489568739066018),(1545,16779034687),(1546,2150158270771006118226982751887364),(1547,122407650373614628820762655),(1548,999894786331918495),(1549,125355601207437),(1550,70125113858433385780805764),(1551,936859236700397701),(1552,810733703222796349),(1553,132506252443855),(1554,1139542662422733010),(1555,1085494515803168934),(1556,15436030038),(1557,1878069771674361916),(1558,1661896989560578108),(1559,6198795142532256833576),(1560,30527775292244086824968224),(1561,132506655146153),(1562,139104060145821),(1563,626473226892253885865344344117),(1564,8117414157133615865989),(1565,106389641527147772022104089),(1566,67103020796430335752716433),(1567,1747438441694011396),(1568,37783101282017120587423776),(1569,99136086640987943144554504),(1570,16980361406),(1571,711647910324084761),(1572,869296994543485073),(1573,123314603042287727034376258),(1574,1139540462862303411),(1575,16980361375),(1576,111225344864159682825683021),(1577,10330361346456203501573),(1578,12986944727639021322271),(1579,104466155503782),(1580,3023129),(1581,9150454357554480742416),(1582,180758892994059742028555821076),(1583,1117018059497611305),(1584,10330613552982870097937),(1585,1004414879975858240),(1586,208924121587772),(1587,2271892346101135253292025345753104),(1588,12953551029),(1589,12617949348),(1590,864777999537676313),(1591,1085489568940466338),(1592,7674777890300112208007),(1593,62871559003799854209179781),(1594,16779034817),(1595,539803519761609985081052635269),(1596,12987070831176427241489),(1597,12987016787981905797152),(1598,16980361409),(1599,1013429776952729733),(1600,869298094524989600),(1601,16980123829),(1602,119860593524822),(1603,208915598762076),(1604,114859759342597481028755488),(1605,1711436584052072507),(1606,12987016787982040137801),(1607,132506655113406),(1608,16980344941),(1609,99135754491495030974652441),(1610,99135754568059523376398344),(1611,132506722295971),(1612,1008928926910234782),(1613,108312969494662),(1614,68009715161141307633746065),(1615,11806479192865621934111),(1616,10920940888539839766533),(1617,127008962584740),(1618,89464348029139843910148101),(1619,4464580457792821968916),(1620,257506036793989633953746812936),(1621,15235514564),(1622,1085495069048881318),(1623,1878058225996693540),(1624,1337626270712234020),(1625,4464580475937112850464),(1626,11806208967541325561887),(1627,139104395993295),(1628,139104395690157),(1629,139104395632813),(1630,72845418376549429549342860),(1631,257515709381282286892631638024),(1632,16846127300),(1633,1080989268317118505),(1634,15680200863405396230152),(1635,1139536614974398628),(1636,9150670547930928717944),(1637,136354877866071),(1638,125358420066436),(1639,16644882519),(1640,139103389237426),(1641,4612122919272316141597),(1642,8412697195593711812805),(1643,1026940575902449864),(1644,896320791397974151),(1645,10957658747848140128288),(1646,16712081639),(1647,29319919527907518755242016),(1648,1337586683192983560),(1649,257506036793998641153001570312),(1650,111225787599528250737033264),(1651,1126021966526472382),(1652,11806353092076256960529),(1653,12987070831177568362525),(1654,1085473625552068770),(1655,1585388571379499040),(1656,1265564827913945120),(1657,36574175444402937182822425),(1658,1878060425221546052),(1659,564557484106178380711456907418),(1660,1080983771162443888),(1661,1085491218744877213),(1662,8560226109437932347527),(1663,1126031863674814670),(1664,8117490733720645378193),(1665,16980517069),(1666,7674732831760427630725),(1667,139104932503714),(1668,119687825583426245512011807),(1669,137454054760641),(1670,13134644787616005333065),(1671,8744783632613741494404),(1672,139104328884425),(1673,7674638256168252850309),(1674,10330568530181138620424),(1675,12986944721041146249247),(1676,869295895099072681),(1677,1711436585125814325),(1678,122608969900166),(1679,122608969900183),(1680,981886983952621719),(1681,23690420328),(1682,905331838540906661),(1683,12986944728737324933137),(1684,1335417),(1685,139103724388509),(1686,1139548160853319900),(1687,626473226597632970022517833925),(1688,6789217058628868055173),(1689,1896074823731028036),(1690,1085494516742758562),(1691,14056855885013754445856),(1692,101167016386695),(1693,17613609744135224265723279428187897860),(1694,828750302635237509),(1695,111225344855152483302383633),(1696,63778253305456582278062212),(1697,2031779),(1698,279807698175895011507852148768),(1699,101165808427143),(1700,8412544059460740776068),(1701,62870636653085369849487496),(1702,9335178527112722612397),(1703,12986944724889504325663),(1704,1085497268072390820),(1705,6789122479188201316485),(1706,52896666541324006669254792),(1707,1044928033289609351),(1708,12618036868861838041110),(1709,309519165702428384634584989728),(1710,136904567095465),(1711,104465953898535),(1712,8191223664621066117277),(1713,1076487319904272581),(1714,16980123805),(1715,9334921800491338236077),(1716,477902286077402023408285507729),(1717,125908847050953),(1718,8892393620598513279152),(1719,13134590746619634556964),(1720,1085491220154228896),(1721,4612194980714980483113),(1722,12986944727638283100185),(1723,3578961113414436593686),(1724,132506050871471),(1725,1085491220154384585),(1726,14765596805),(1727,8892344075504718184593),(1728,1044962122311262409),(1729,137455128600798),(1730,544759511306622051278887469189),(1731,13909313446075121041416),(1732,130856984895678),(1733,132506252337342),(1735,66525352976425),(1736,70126147096801536703266948),(1737,1040455772629680294),(1738,15369650377),(1739,130856984756383),(1740,130855776796831),(1741,132505044238495),(1742,1139548160517439645),(1743,2213847997219529236502),(1744,10330568516986596392967),(1745,19647000085756718019190792),(1746,2924853),(1747,1121499673456427161),(1748,16712081609),(1749,1121502422705283250),(1750,16980385951),(1751,123709957603485),(1752,16711999717),(1753,15101173956),(1754,123709018071185),(1755,1080994217999245484),(1756,9335137996365948010660),(1757,123709823377565),(1758,10330505459994743455761),(1759,1387144422915022873),(1760,8892375592454497796232),(1761,1080990367828746281),(1762,1139548157295960173),(1763,15101214877),(1764,1013431975908999325),(1765,1013430876397371551),(1766,15369732297),(1767,1802387),(1768,8892362091551219982469),(1769,1648378493358686247),(1770,15369576595),(1771,8302025738900263403679),(1772,1013430877135978650),(1773,14027448510),(1774,76472675441733133778788497),(1775,16980254925),(1776,1013431975909269657),(1777,123709018079389),(1778,111225344864159680946511889),(1779,1135039063399170237),(1780,136904701313193),(1781,2695489),(1782,7464206540028564911541265600159783),(1783,68916188137913343383117974),(1784,72845344589573134576918664),(1785,9150634525732254580777),(1786,8560329696078257004680),(1787,11806353092076257116189),(1788,12986944727638753157151),(1789,139104396026057),(1790,8892375602350102446216),(1791,1013416031379726472),(1792,27918278760),(1793,29319919473846178935914504),(1795,36573843402994766131363857),(1796,139104396026076),(1797,69521536464407450164109462),(1798,2039961),(1799,139104395993248),(1800,16980476129),(1801,1040432680939102358),(1802,16711688345),(1803,544991084275998761),(1804,262474118335261271873208705030),(1805,98967322140813),(1806,97867676246166),(1807,116009618104470),(1808,6567788573550717419548),(1809,1585320401457225760),(1810,72844459150362295791755409),(1811,126454306889756),(1812,596756620472152826084788281513),(1813,123160269267102),(1814,34155733401252737667211269),(1815,136349643104280),(1816,206716307120201),(1817,981897982155882520),(1818,1013429776953188487),(1819,139104194232482),(1820,9335178522162974015650),(1821,1080985420429500528),(1822,716158662683459719),(1823,12986944728737324982289),(1824,8449626711987856973988),(1825,619042563678369192688057835670),(1826,4612122919272651685917),(1827,136904701190297),(1828,279805884528888644087987830792),(1829,5756032705080064180249),(1830,12148088965),(1831,11806208975238309601309),(1832,127005942497455),(1833,72846082459332233862955144),(1834,8560302670631463428232),(1835,1387212595857367081),(1836,116010826244260),(1837,139104396042430),(1838,61151627840759837748313717404443615249),(1839,12986944727637813633041),(1840,76171219011327288455594156),(1841,10330307299411780313096),(1842,8560329705973391605894),(1843,1139547058120130680),(1844,12986944727638752878617),(1845,16711983273),(1846,15436316700),(1848,17614238560735380151456110419145769004),(1849,14765744324),(1850,16980492481),(1851,101166211129497),(1852,2040001),(1853,138553901154391),(1854,4612122919272316133405),(1855,1085491220019667089),(1856,16779059359),(1857,1126026915335233695),(1858,136354475016279),(1859,16644833376),(1860,15033376864),(1861,86441664369572614550757395),(1862,16711999657),(1863,8781695141205238923414),(1864,10330469431197724491796),(1865,1026913079789002789),(1866,1139543212379611298),(1867,8892402627796626940069),(1868,864795044384989340),(1869,111225344864159682557190192),(1870,1008926177124515936),(1871,1139547061341380728),(1872,7121298999746992775313),(1873,8154384229017440518280),(1874,123707407458457),(1876,1067474069577007261),(1877,119687567288493311217205314),(1878,8892344059559383679133),(1879,1126030763625906338),(1880,67103463518288104782012566),(1881,15973728415),(1882,132506655170726),(1883,89464348029142593159110664),(1884,8486358059002610696360),(1885,30527775260712291088408584),(1886,132506655137951),(1887,8449347462419258081413),(1888,1062975421308903557),(1889,20771337592410081520240230993746149422),(1890,11806353092076257017881),(1891,116011228922022),(1892,89464347903039054343864345),(1893,137452846440607),(1894,279808000370424893023302664236),(1895,16712081637),(1897,9150485859658302169097),(1898,89464680084040120937947153),(1899,139103120662687),(1901,89464680084053315413131272),(1902,57430876234641815261855886),(1903,111225344855152482161532945),(1904,93091014645392451370721300),(1905,1008859096579031064),(1906,12147957910),(1907,8892371098750475092164),(1908,815244451555491975),(1909,1711436585125814331),(1910,32040297616812779986280454),(1911,137454121869490),(1912,106114818711702),(1913,1044962122311188615),(1914,139101174235289),(1915,99516943638678),(1916,1085494517279801510),(1917,5679688767732671858479633814249497),(1918,139103389237435),(1919,1035908187637710935),(1920,8892344074403931463833),(1921,106113610752150),(1922,12819202112),(1923,801735302813237312),(1924,9335137994714801275044),(1925,1387177408666705956),(1926,14610298723676822274079),(1927,2150158270771006118245676664365097),(1928,1035923583082487951),(1929,75566055012632637669105814),(1930,71335072983970160288530573),(1931,12752191651),(1933,132505044263071),(1934,1085497268072390852),(1935,828750303037956232),(1936,7464832940408710983637451789680681),(1937,732917934022454233872657055752),(1938,981897982156111924),(1939,855785095411523719),(1940,815237304728928284),(1941,111225344855152482161532969),(1942,32040297639337375192899590),(1943,9298172442926567202940),(1944,1035947774888738918),(1945,9334921797191058317457),(1946,1085494517078237350),(1947,869299744128016546),(1949,122058140016793),(1950,981897982156013608),(1951,53199193144132843315757192),(1952,126454038454296),(1953,1013430876397641881),(1954,76473450421188899007381663),(1955,5132068672287477190466749028606097),(1956,14899724399),(1957,5608458752490387791896),(1958,10330320810210796642311),(1960,1013431976714690761),(1961,68010194866584508416868499),(1962,105014904504479),(1963,137454390141062),(1964,1013431976714674377),(1965,1085497266528452783),(1966,1337624618693206057),(1967,279807093676109723846278717476),(1968,1441256895997812768),(1969,106115489988777),(1970,139103724904655),(1971,1540353673946251286),(1972,111225344837137533896097839),(1973,8560325188629600206982),(1974,8892344075504718569632),(1975,549697972062271710891632468118),(1976,1116980128896811128),(1977,75264155684696198229573766),(1978,126455917502516),(1979,1139548159443722402),(1980,89466598545441380863647761),(1981,105016045478050),(1982,9334957813893248032921),(1983,594283460661206683532781674650),(1984,9150301217023463555192),(1985,9150598490336890331256),(1986,9150598493086474805368),(1987,1085491220019675281),(1988,126456722808896),(1989,1117015316825890936),(1990,8892168410377017901201),(1991,2535581005434108737882547497992209),(1992,58337681405931764137042065),(1993,6789217066326187851933),(1994,2150175607069896720337864199553028),(1995,3023169),(1996,1044962122310926447),(1997,1013431426018943123),(1998,1661864000788758560),(1999,137453853221023),(2000,15975272216736261414920),(2001,720660063086321797),(2002,8855301950424768430248),(2003,8560226109437798195345),(2004,72542338380399187759144983),(2005,4464621008333759127584),(2006,123615875086324775648419849),(2007,1117016417612955768),(2008,981896882443313287),(2009,29319845686888028388589600),(2010,1391629878721429524),(2011,7342632901535245418628),(2012,7674777890300112265352),(2013,12987016787981905371153),(2014,2150098845719631791801134055735300),(2015,34154847921514998585786385),(2016,1085491220020043936),(2017,9150233644879191466009),(2018,8892393620597171101872),(2019,8302034753246746378385),(2020,10330568530181138620436),(2021,828760199112368275),(2022,8117553768722198667404),(2023,8301904129063793213597),(2024,111225344864159682556985361),(2025,11806425149670294814737),(2026,11806425167262682431505),(2027,5132068674705365723200650558799992),(2028,62569327548896197049720968),(2029,4169401061503622692881),(2030,10330505479785952739345),(2031,10330415394599735599109),(2032,1139534412461129885),(2033,8523427200731180466312),(2034,1463706163987136516),(2035,8043721778971679006760),(2036,279807698323500492044639010848),(2037,99135754568056224505733137),(2038,1121528814003601508),(2039,1139536612759691426),(2040,16980238526),(2041,128452537793668148296753200),(2042,16711983305),(2043,1080995317645164711),(2044,1062975420302393508),(2045,1139543212782575778),(2046,8117396143834349502596),(2047,1031438677367398553),(2048,9150666049822886010953),(2049,9150490368207477612664),(2050,1139537712271302818),(2051,74959267587870612826202232),(2052,8781695141206782714022),(2053,7121271972651402051746),(2054,9150611947249232846885),(2055,1085495618804056136),(2056,65894058146376852752597022),(2057,5030582337589516297595698359279736),(2058,1139543209560785053),(2059,1139547058858090616),(2060,8264843959344669401113),(2061,136904633532440),(2062,8560329695528098078856),(2063,8744603462786767626394),(2064,15089733919008555704326),(2065,1139542662556663982),(2066,65894242622850079749456006),(2067,1044949476249731207),(2068,257511174986999933356833144849),(2069,1040435979473903751),(2070,1085487370991116421),(2071,136904633532480),(2072,126458870366295),(2073,68009751991577410062631048),(2074,111229919670200760267186217),(2077,75566719199019674828529817),(2078,71334740861516989099909265),(2079,29319919473864323226796049),(2080,1387141674136084521),(2081,905311496300576901),(2083,127008492904655),(2084,74959046177398833338679416),(2085,138001461330070),(2086,76473450421188897732288669),(2087,123616834497173789994262572),(2088,15089945617330784911409),(2089,124809201172684),(2090,70126220951322479566332066),(2091,1265567024185417748),(2093,106389051217816168939388937),(2097,26296092093637178211598355),(2101,1445711009280237588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3636370885d12f5 0x1c459982b504ad 0x36344c14e05840a 0x27f446f85751cf2) (w 0x17fc0fb8aee93fb 0x1ac3de4aef8b9a 0x27f40f18ef48f7b 0x2bb62b88aec93fb)) (q (w 0x1a445698381074d 0x23cc2f1826b0546 0x1b7c613804b0882 0x8fc24c852f0df2) (w 0x415211fc5cd0c52 0x23cc11f85e7042a 0x173437c86df0c52 0x10ec23184990a5e))) (q (q (w 0xe9e1d289ec847f 0x178e6048d1d0e45 0x27b609b801b0265 0x6ec170839f050d) (w 0xc6c7b88350850f 0x309e379871695a7 0x14ec29b854f0b09 0x302402b8eb48a9f)) (q (w 0x12642b985329a3b 0x39be1ae8eac9b1b 0x2992753c3a32081 0xb7c6334eb58dba) (w 0x34cc1e942dd85ba 0x2f4e2818bd287a7 0x2eca628c4fb18a1 0xa7c1458ab90702)))) (q (q (q (w 0xf9c47a841d0832 0x1bc66d82568703 0x3b3435c4cdb85d2 0x3b360db8b5a9a67) (w 0x602768c39b065d 0x8f41368d57010e 0x24720c0c9f506c2 0x383447949f58dc6)) (q (w 0x3b661cd84029aaf 0x2ce278cc2eb0f4d 0x21ba79cc45109fe 0x44732486f9aae) (w 0x233a7a7c1fb03ee 0x7e41c7839b067a 0x1ad400f503783ea 0x6a43a646b58cca))) (q (q (w 0x41061d0874ca073 0x21ba822c57702ed 0x1a0c2f5486f9a52 0x7d431c8a72a0ab) (w 0x15cc5d2505983f6 0x417631e8a72974b 0x417e467836917fd 0x2d82830c5910b5d)) (q (w 0x3a6a5b0c1fb03ea 0x2d843484f9d9f3a 0x37ac20446918bce 0x2d860dd82eb15ae) (w 0x3e72832cd2912bd 0x2d843d34f199e32 0x17e42ff86330896 0x7dc008800b002a))))) (q (q (q (q (w 0x3c625b0c86f03f6 0x2c00a86010c66 0x1bac43781bb0022 0x1f9a319cb610d2a) (w 0x18cc5b0c7ef0dca 0x23cc008800b002a 0x44c00246339a52 0x59c5838e2d01d6)) (q (w 0x102c09c8137155e 0x174c3d7875d0fee 0x1e9c3e7807105d6 0x3d3c7b986010c4a) (w 0x2c00a88e911be 0x23540fd81f70022 0x350c43781bb08ce 0xbac5528b1891ab))) (q (q (w 0xd8c08487a700e2 0x7e400a8f1706a2 0x21bc0fb80110016 0x181c43781bb0736) (w 0xf546a1902311ee 0x23542f786b10c66 0xd6478b42838506 0xf546a18283119e)) (q (w 0xd7c6a142838c66 0x3c1414188d31e2e 0x1a42141c28304fa 0x9f60fd81f504fa) (w 0x2522319c3a50f2d 0x156c3804691840a 0x23563c38e0091a7 0x9f2474c3d51585)))) (q (q (q (w 0x28ec5ae4b078c7a 0x7ec0fa905c9633 0x2d763758d4283eb 0x38060dd82eb1951) (w 0xa0c46d863116b9 0x440058b611a86 0x15dc29d4283802a 0x224e07f889316bb)) (q (w 0x1e9c6b98a37119d 0x39e43ea8db10f9e 0x3a34008800b002a 0x28047b981f28f9f) (w 0x446d887cf11ee 0x7ce46f81fb03ee 0xc9c1ac8bff119d 0x175421688928f9f))) (q (q (w 0x20f43ce8801065e 0xa0c4708bb11086 0x19940f987ef0c06 0x39e43ea839b10de) (w 0x2044008800b002a 0x2c00a88f70f9e 0x2a9409a47cf8022 0x237c0d081110822)) (q (w 0x15dc6dd88b516e6 0x1c43ea82eb03f2 0x18041ac88110f4e 0x2c00a8b070fa6) (w 0x39e443781290022 0x2394358827d0c7e 0xa0c47086ef0f9e 0x6407f8c5c83f3)))))) (q (q (q (q (q (w 0xbac1ac881103f2 0x1f4c13e863f0f4e 0x40dc43786b1160e 0x1f5447b87cf11ca) (w 0x4400580151cf2 0x177432741f98dde 0x1774512427d8dd6 0x2894735827c8823)) (q (w 0x7e40f986b108ce 0x28920f9c28311c2 0x1ac40f988db03ea 0x7ce14188e103f2) (w 0x257a0fac5690b89 0x6dc20541f98dc6 0x7cc832427d85de 0x7ce00880150016))) (q (q (w 0x14da141c31b19a1 0x1e9e0f98429084a 0x1f3e18d8ae31b55 0xd7c63a86d70695) (w 0x2940b747d387ce 0x1fbe31e8a848fab 0x2a5a400c61d11a9 0xa945ca489383fa)) (q (w 0x2f42467cea90bd6 0x391c1d6429d853a 0x167c0e580c891ab 0x236e0f185c48193) (w 0x20ae09b882b0271 0x31ac2f486231bcd 0x173422382231d82 0xcd438685ea91c3)))) (q (q (q (w 0x1b542978fd68e1b 0xeb419a83db0a72 0x1ce4298838891cb 0x1aac24c88e48713) (w 0x1bdc37a828b15de 0x1a9c47246ab91e6 0x9142ff85fb0bc2 0x17343558b4312be)) (q (w 0x2b4a355c21f0446 0x331237ac8f31eaa 0x26d4038875d05d6 0x189c31189731df6) (w 0x290c1a846f78c02 0x1bdc2fd88e580aa 0x257c12286f5118a 0x173447981fd0446))) (q (q (w 0x1be477746f58636 0x179c25d893111ef 0x17341bb831b0bd2 0x8fc2f44aa58252) (w 0x328c2e68bbd08c2 0x178c30f89b4847f 0x1c43ae87c708e2 0x25cc77d842d0682)) (q (w 0x118422d85e90bf2 0x8fc4888aa509c2 0x250c22589830b9a 0x374c14b86ba847f) (w 0x11c43b88813004a 0x1f1c40d8c1716de 0x13dc4e284f10efe 0x1c457d875d05d6))))) (q (q (q (q (w 0x3bec4da86f7064e 0x188c488837712e6 0x8fc30086290c4e 0x25744d689430342) (w 0x44409485ef0ba2 0x11fa11fc44b1306 0x10ec3138a850a32 0x1c4035897310ca)) (q (w 0x1734445813700b6 0xbac20587ad0eb6 0x9cc1074297936a 0x1c9c399876d0eee) (w 0x4dc01f8021021a 0x1c45b782570272 0x2f12107c2eb0c3e 0xc6c1a98b2d00a6))) (q (q (w 0x178e0908ee884e7 0x1c9e08d81210fcd 0x1db604080750fcd 0x1dc667c800d0f4d) (w 0x1dde28a8e35002e 0x171412e85cb0b32 0x2a9603c8b3c9027 0x2b4e38389f90f41)) (q (w 0x14da583c3a1035a 0x2d6a224ca650892 0x18c453a4b5b837a 0x12ec69786ea94eb) (w 0x14d429d89e50daa 0x2e564a487aa96c3 0x16e25decce104ad 0x305e27a8bd18ac2)))) (q (q (q (w 0x368a662c0711c05 0xc429d4cd1835a 0x350e21d8d909a5f 0x368e07384dd01b9) (w 0x2a3c5574dab83b2 0x18dc33c85e49bcf 0x391e17c8b8c9c07 0x2d6a6a1cd431b29)) (q (w 0x3b625a7c501169e 0x163c79c4e6b85d6 0x16342778b389db3 0x3bbe2b98a849dd3) (w 0x3c16030803f026d 0x33860388ce11665 0x16042b88dab0019 0x16042b8800c9b57))) (q (q (w 0x15cc2b4800c9e33 0x15cc7e04f739a5e 0x3f5e077816e9f3b 0x40de07f83a50665) (w 0x14da82ec55102c1 0x188476450658a62 0x5c41c18176a0cf 0x128625084348707)) (q (w 0x41a61d081b10815 0x20c4836c79d1da1 0x41c62b88534a0df 0x18f46ca86d90bd1) (w 0xd940a150738876 0x2247f18464a0eb 0x30845694fe3800e 0x3f163408fc4a0ef))))))) (q (q (q (q (q (q (w 0x41e624684950b09 0x36126d9c4411b65 0x33a6c2c4910af6 0x1b9448e42d385a6) (w 0x2e1e5c3871ea0f7 0x27ea7c3c1e11f0d 0x27ee044850d1f72 0xefa751c4651d45)) (q (w 0x1b9449188d51402 0x3dd246ac92d0ba2 0x2354490c9211b62 0x3c1441548d5923a) (w 0x1c40dd893f16de 0x13fc30f891710e6 0x1e0c3b088f905d6 0x206640c8a791042))) (q (q (w 0x20ae2ea8af704a9 0x245e281819f197d 0x16ba57bc6030ba9 0x1bbc4954a8f951e) (w 0x2b342828cf09e0b 0xd7c7824cf18372 0x2e3420d4f059256 0x376e6ed85c89f73)) (q (w 0xfae0ea83eb083d 0x70c5d482fb1719 0x391c5bb42fb958e 0x19e478e441f9746) (w 0x2ea62b485349747 0xb4a723c1af1379 0x18439642d389d2 0x16e2274c06900c3)))) (q (q (q (w 0x34742314d239a46 0x3dfc392507d9812 0x10ec36c87ee9eff 0x148c6da47ef9b2a) (w 0x35060448d40a0ff 0x2cf2750c3111d41 0xf422c4b3d80ea 0x1902840c46d08ea)) (q (w 0x205a320c07f08ba 0x162c3aa4cf599ea 0x77c18880e6a107 0x28be5178896a10b) (w 0x1f427e6c5711f99 0x2e3456c406180c2 0x33fa56cc2f91892 0xf647614cff8df2))) (q (q (w 0x6ec64f8ec50816 0x38e41688a809d87 0x345a71cc6f30e42 0x20e440b508789de) (w 0x422633286110d72 0x422e39286d70691 0x3b72552c5191549 0xf7e0e08c4907be)) (q (w 0x3e6276ec6210dd1 0x3e6612a86bb045a 0x227a78acf150989 0x2474846c87d01fe) (w 0x4246717887ca11f 0xe32722c1b51c89 0x42566eb90938b36 0x339e23184df19cd))))) (q (q (q (q (w 0x28e22180a30989 0x3ef6085810f1f79 0x1d84205813705c2 0x3b743a688310f66) (w 0x1cb284bc6210342 0x1cc284cc10b021e 0x2e5a398c3d907ae 0x3bca5cbc1db0aee)) (q (w 0xb441a84ef388be 0x14c455c86de85a3 0xa1400a85cd0636 0xab419e509b84fe) (w 0xa2a84ec21f0bce 0x5484d909d1122 0x3d3a84dc31b0b9a 0x3d3e0f988ef20b2))) (q (q (w 0x427e2f48b250849 0x17dc12284270446 0x3d3c84d85cd0bf2 0x1f6e3d387daa143) (w 0x427e84f90a38446 0x1541a8909d1485 0x173484f82450bf6 0x1a747a7909b0636)) (q (w 0x361c76e4f4fa142 0x23ba6c3c0710c42 0x111482a41f383e6 0x40ca222c223001a) (w 0x1e8449948ef8a3a 0x2c9c3d050339202 0x4dc5819032964f 0xd341f281269607)))) (q (q (q (w 0xc6c1a983491726 0xd5c7e58fb69727 0x23127e5c31b0196 0x222c48889430dee) (w 0x1bde31486251306 0x6360aa859b0319 0x21f44c18d8712c9 0x8fc4624d879206)) (q (w 0x48c213423f9116 0x87c7aa835100aa 0x26d2819c31b0446 0x188c31290558dc6) (w 0x3cdc1a4509b9e9e 0xc6c1a98b930ec6 0x188c84d89809727 0x9ec521509b9e9e))) (q (q (w 0x1894371823ea13b 0x188c0f98fcb1726 0xc6c7a785f50692 0x2384387853aa13f) (w 0x427c0918427088e 0xcd402a8463091a 0x173484e834906a2 0x7cc2fa86270636)) (q (w 0x427a387cf4f0c46 0x123447084270246 0xd4419a805508c6 0x17d4313831b0692) (w 0x188c0f9870f150e 0x20a420143359e9e 0x37ac23848298dd2 0x24444b980710806)))))) (q (q (q (q (q (w 0x4102201c8291116 0x21c444a8829835a 0x100c17589111226 0x87c15685eb085a) (w 0xcd41ea837f0516 0xe3c3878ae5150e 0x189431386010b9a 0x17d47e5844b0c52)) (q (w 0x426c7a7862303e6 0x7f481986f6866b 0x7cc2fa8fcb1726 0x1b8c19e8f4f0c46) (w 0x1aea19ac31b066a 0x1edc33187b51ba6 0x9427884a10bd6 0x2dc47648c9303fa))) (q (q (w 0x20b43c187c91036 0x10b43748831105e 0x260c4b28d8705d6 0x174419a890310fa) (w 0x189c30085cd0bde 0x3f2c22586290c4a 0x3d3c31181f30bea 0x2fec4a14335a136)) (q (w 0x3f2c3128b93066a 0x3d3c31181f30bea 0x2bbc12182d0866b 0x188c0f9831b0516) (w 0x250a168c3351e9e 0x41544c0437f8dc6 0x250476688628807 0x1a9c6cc470f921e)))) (q (q (q (w 0x57424c83f90f6b 0xcf415683c10bd6 0xe242aa82d1043e 0x17345a1831b0e72) (w 0x1d84581870e85a3 0x2c5c77d43898f66 0x26d44a188c50f42 0x20c437489831222)) (q (w 0x21f21c4cc6d0712 0xe2484847398dc6 0x1ede5f18aee8713 0x31a457c83a915c6) (w 0x188c0f9831b06a6 0xa2a1d4c3351e9e 0x2be43dbc3850f6e 0x188c0f9831b0ec6))) (q (q (w 0x17345a183351e9e 0xd140f9825a9607 0x3d3c31182d1066a 0x2c0c2e68b43070a) (w 0x7ac2df8f529727 0x38406e844109b6 0xf0414f82ab0e1a 0x3bc5a185311726)) (q (w 0x17fc1698009012e 0xcd42e68b03068a 0x48c1d48389001e 0x18a416881090236) (w 0x180431386230c4a 0x112419e42d19e9e 0x14c418d82d105a7 0xb4a168cf4f0c4e))))) (q (q (q (q (w 0x14c418d82d1071e 0x96a168cf4f0c4e 0x1be46b142d38df6 0x3b0421282450bfe) (w 0xcf41e082ad0e1a 0x7cc18d85cd043e 0xb4419a8f4f0c46 0x188c0f982d28713)) (q (w 0xc6c36f83351e9e 0x428c19e42d38b9a 0x17cc1228aef070a 0x3d3c311838905a6) (w 0xc6c36f82d1066a 0x8dc57742d38b9a 0x3d3c311833503e6 0x2be43db8338846f))) (q (q (w 0xc6c2e686df05a6 0xcd47a7862303e6 0xe1637188b885a7 0x26044878a1b12e1) (w 0x109637189028713 0x684205838905d6 0x1ba441887610f66 0x21a40cd87a08893)) (q (w 0x1ecc22488711112 0xe3c1d786e91062 0x2592224c1fd067a 0xbac83385bf8dc6) (w 0x1d843c18389084a 0x112439c86e91062 0x18a431386010636 0x2fec11b8f4f0c46)))) (q (q (q (w 0xe3c14b4449870a 0x6840fe833d198e 0x250c37b88c50222 0x11244c1888b1222) (w 0x1894311831b0b9a 0xa5e19a8f4f0c52 0x1eb43be875b041d 0xebc45481ad16ce)) (q (w 0x17bc2e886f5067a 0x25cc4ae831b064e 0x18a448882eb0c4e 0x3d3c3118625136a) (w 0x26e43558cc6841f 0x260c4458943041e 0xcd47a786250b9a 0x9e2107c23705a2))) (q (q (w 0xb9c13c444985b2 0x3b6c4c0462585be 0x2512355c6e31206 0xd4411686ab0e06) (w 0x198c297848d088a 0xcc02d833d071e 0x1e0c31482230986 0x1ba441389cf1062)) (q (w 0xc6c81584291d82 0x188c0f982d305a2 0x3d3c30084410b9a 0x1aae1d48bfa888b) (w 0xa5a10fc21f1c81 0x290c1a8902b0242 0x188c0f9831b048a 0x1734220821f1e9e)))))))) (q (q (q (q (q (q (q (w 0x283c44446df8752 0x6b444f46f590e2 0x206c37a86e3026e 0x20c441686950ec2) (w 0xd1437485ff0d56 0xcc222805b0212 0x130c1078f55075e 0x2f8414b833d0cc6)) (q (w 0x10a406582231d82 0xea416982370dbe 0x7cc31486010636 0xb4419a8f4f0c46) (w 0x32e2e68441043e 0x4a107c1a1111d 0x9142ff86a711ee 0x173418d80cb066a))) (q (q (w 0xa5e0908bd6843f 0xcf434283b1046d 0x1f6c1118ec111c2 0xc6c2e680cb043e) (w 0x32e1688f4f0c46 0x87e18d8af9159d 0x13a42058d090809 0x8de5f48c0a8447)) (q (w 0x1792168c35d1901 0x1b8c4c242d38932 0x12f425b8f14866b 0x364a1d4c4c10986) (w 0x14da1d7c24508c2 0x18c45aa43b18a5e 0x11142128910888b 0xc84162446190e2)))) (q (q (q (w 0x384c1a7826f096f 0x18d40c083610126 0x130617490688303 0x263c17485631625) (w 0x71c0e588a910ca 0x1aae1cd8195037e 0xe841cd8a2f1161 0x24ac35581408dbf)) (q (w 0x111403e86e3118a 0x2d1c04488108deb 0x1b7e1cd8c210dbe 0x41a2355c6ab1255) (w 0x227c42c82e90f0a 0x1b8c37bc91d12f2 0x37545a386df14d6 0x47c5fa8179001e))) (q (q (w 0x1c3622d84808dbf 0x29ac0a081bf0ded 0x1ede48e839b0112 0x1f42b58e3d0ded) (w 0x24741cd87b70fce 0x1b7c08f8bf50dc6 0x410c0df868e8ad7 0x2a141128089129a)) (q (w 0x14ec2f284bf0552 0x17343138ca30876 0x22a40d88c308d1f 0x224174895f168e) (w 0xe6c535814110ca 0x24ac4cd86ab0dea 0x924347856b1306 0x111408f81790dfa))))) (q (q (q (q (w 0x8f40c0408997ea 0x21bc08f808908c2 0x12943aa40898252 0x102c202870b056e) (w 0x398a0c0cc891916 0x285c396446181fe 0x76c6bf44a598a6 0x16dc2ad8e708ad7)) (q (w 0x3462347ce230b66 0x15cc49846ab86b6 0x54c0c846df8ad2 0x51e08f81468323) (w 0x355a37acc9703e5 0x41640f946f79a52 0x1ede13f87e88e17 0x3d623f4c1cf1939))) (q (q (w 0x1be468548e18ae6 0x25362ce904691ef 0x36120a3c1c9028d 0x183456f4a0f8012) (w 0x29ae0e08bda945f 0x2b6256fc44d1dd1 0x2ffc10f4ad983b2 0x2bbe1749028843f)) (q (w 0x418a350c1a30d41 0x9dc16e4b0381f2 0xb76036891684ef 0xb9248bc1bd169d) (w 0x18642e9427784ee 0x174e35986b485cb 0x602359c071212d 0x9245e94181990e)))) (q (q (q (w 0x37c16380ce8d6b 0x148439742c781ce 0x233475483829627 0x2ce0598382968f) (w 0x170a2efc6570bbd 0x10e45d14b4fa12a 0x237637c88dc9727 0x315a5d1ca431821)) (q (w 0xe7c5c24bd39486 0x2f5e6948a42970b 0x1b4c55c82c30bf1 0x2f7e13d8bde97b7) (w 0x13125f0c5470e09 0x2fee0578be98d02 0x2a925ffc3532015 0x15dc6dd4aa5814e))) (q (q (w 0x30461b6891a9817 0x36a41df86450dd5 0x269420885dd0d62 0x36722eec97b0dc6) (w 0x128423846458766 0x6fc758447188e6 0x110c01944a18b46 0x7d62cd81f498a7)) (q (w 0x26144898de91cf5 0x3ada62bc91306c6 0x1aa455c4c818c32 0x14d42978f2e990f) (w 0x36a44db4c8988ee 0x345460588c69917 0x22ac3c0875f130a 0x28dc49680ff1902)))))) (q (q (q (q (q (w 0x3834446807105d6 0x1e064ba8c57133a 0x10b45548af3145d 0x22ac2bb853b130a) (w 0x28dc4d3892d01fe 0x223462b89b719ba 0x2aa64ce89751c1a 0x2aa2579ce791289)) (q (w 0x424a3c0caf30f02 0x171412e88c70a3a 0x68443385770b96 0x32a457788ab032a) (w 0x28dc49682051d76 0x1864706888d00e2 0x2bcc4ba8c57133a 0x315c17587818f02))) (q (q (w 0x149c6f14aa995e6 0x3aec43388ab03b6 0x28dc3c0892d05d2 0x25d40388aa9136e) (w 0x2674706888d18ae 0x3f94238478195e6 0x1e046d88e7a88e3 0x2aa66458781930a)) (q (w 0x1f5e5a78aa50fad 0x65446085771afa 0x3a4409988c71156 0x2bcc706888d1f92) (w 0x219c82b87810a46 0x2234554861315de 0x315c57982051c1a 0x230461c87d6969f)))) (q (q (q (w 0xccc455838f0aee 0x2bcc62b82051dc2 0x1f5e0e787810a46 0x1dfc57a822d1c39) (w 0x44446387d70f32 0x2bbc4338b4f0212 0x8143098e0d111a 0x1f5e62b8aa915e6)) (q (w 0x19a43338731187d 0x19a61028a9d1ade 0xcaa3ebc7d71309 0x269c44d81a10cd2) (w 0x3a045008b97118e 0x200c76a8ca510ce 0x1b5c19887990efe 0x81457982eb0fae))) (q (q (w 0x223462b89b10c26 0x2aa43c084671c1a 0x26747fa87808657 0x28dc46a432b8656) (w 0x15dc6be432b8656 0x1e7454188788cd3 0x10b454e88050f06 0x373429d82eb133a)) (q (w 0x3fc455857715e6 0x25844d8892d01f2 0xcac3c08e0d111a 0x1f5e5548c570c12) (w 0x3fc45585771911 0x38344468a75125a 0x269a195c32b0f02 0xcae51b832b0fae))))) (q (q (q (q (w 0x155e0aa856d0aad 0x1e0629785691ad5 0x1f5e37c81551efd 0xa7c5c38b9b0629) (w 0x20161f3841d0832 0x22ae37c85a30e41 0x26e2496c2030e6d 0x18b42324a7586da)) (q (w 0x29d63718a749507 0x2ea2554c1a3194d 0xcd44dc4af38a5e 0x2e1e2258d92969f) (w 0x120a53aca751309 0x7f452f4b9788ba 0x199419c833b071e 0xef61de8d6694bf))) (q (q (w 0x4e25cdc0cb12f5 0x2b9a5d4c1331f5a 0x19c6170839f0ce2 0x122c573cc4b17a1) (w 0x25fe4bf858d0b12 0x16e25e8c52114a1 0x1afa61fc505034e 0x20bc3fc85af17ce)) (q (w 0x41a262bc82d1036 0x27d44954c8985de 0x2bfa46ac8d51917 0x14cc34a842d19ea) (w 0x3bcc12286d90bfa 0x18c46e7881108be 0x156433286131afa 0x383440c481191aa)))) (q (q (q (w 0x204448d84ff0d82 0x199430982490ac6 0x22c2408c2eb11aa 0x2d9c68a88971816) (w 0x383443987b30ec2 0x325e0888b269033 0x6540ed88b11842 0x13b442885cb1b6a)) (q (w 0x20644108f2b11c6 0x21cc500891b00e2 0x2474408891f1c1a 0x248c33286130ab2) (w 0x27d449582eb11aa 0x20644218b589023 0x280448d8071123a 0x24ac706887305d6))) (q (q (w 0x6d483b481991aa 0x117c67e4851912e 0x16c216882a88bf 0x17f4241847b045a) (w 0x15c479286a708b6 0x246c3188a3f08ee 0x199430984ed09fe 0x21444f5892b11aa)) (q (w 0x184c4088819123e 0x27d417588d50cca 0x27d478245fd9246 0x17f683d85fd122a) (w 0x204a408c44d1929 0x110c29d48138aee 0x20ae5f18eb89033 0x2146088850315f5))))))) (q (q (q (q (q (q (w 0x2482439c42d145d 0x17f614488f90bfa 0x24a244bc3091f19 0x24747ba85fd19ba) (w 0x52e0a580f48bfb 0x1b646c8802914e5 0x6d41d08ae09163 0xe842b18fb291ab)) (q (w 0x1f7c6fc48f9836a 0x113453f47df8b1e 0x16ac57d491589de 0x262c39b84e913fe) (w 0x17f62fe8c8a9237 0x35d248ec6a905a9 0x2ae454f491f8ac6 0x12fc54249218516))) (q (q (w 0x24a627785b69247 0x16e2495c44b0fbd 0x107c40249eb8302 0x125467f49f59f9e) (w 0x5bc0a98d68945f 0x260c3708b9a94e7 0x2b862ce8baa950b 0x19f438c8f7b0d99)) (q (w 0x2d662ce8f6c8cfb 0x3212571cae30bf9 0x38a25cdc54d0afe 0x16ec33e4bab8a42) (w 0x3d946c18c850b7a 0x237c72d88dd0d3a 0xee42fe45bd8de6 0x12ae25484aa8773)))) (q (q (q (w 0x19f62cc859d1909 0x17242b4850f1909 0x12610cf9d0b8a 0x8c5494c8b9942) (w 0x327637c8720992b 0x32a60d1858f1989 0x262663c69d1d65 0x1d2c13e80d7071e)) (q (w 0x6dc03688310f66 0x3cfa04cc2ef1c62 0x64267acb8d15b2 0x33f6624830507d2) (w 0x2c0674881ad1601 0x17f267fc5731031 0x4ec69843cf879e 0x60c64c85348277))) (q (q (w 0x3c5c5d983810dba 0x1bb438d84e507ce 0x2e34452471b8b52 0x1a942fe8417106a) (w 0xc6c1908ced1fda 0x1c6c41589091346 0x1bb41f38f170212 0x2ccc1c7886c8e37)) (q (w 0x3fb40388417040a 0xa2c3578909060e 0x8b416785f30642 0x26fc1a7834b0bfa) (w 0x13941f38f170e36 0x17f2167c6e50dda 0x3ed41d3430786da 0x166c2ab436d81fe))))) (q (q (q (q (w 0x155e1ca832e89cb 0x236a2cdc1dd1b5d 0x15cc50c45f38ad2 0x1c6e22e847a8d5f) (w 0x17f2415c6e31301 0x9cc2fe48359c9a 0x21b673c840284e7 0x11f21a9c3530bf9)) (q (w 0x1f6a02bc0570092 0x1b8c61448db944e 0x286622d8ee6937f 0x17f2513c6391ad9) (w 0x11c1a746c78d8e 0xf9c6c54bb38092 0x21b437188f7190a 0x31be63785fc9933))) (q (q (w 0x32662df86af1931 0x17f21c0c38111cd 0x29d4446424b8496 0x342e371897a99db) (w 0x407a68cc6e312f1 0x34a64e085e7055a 0x19825eacbd50815 0x33bc38a46618202)) (q (w 0x207c3fc8bd5071e 0x168c75846bd8d7a 0x2f561958990903f 0x236a64ec5991939) (w 0x2c2a46dc1f3129e 0x2cd43d34cef83e6 0x6ec5fe4d319872 0x2b1448d4d578736)))) (q (q (q (w 0x3baa48dc10101f2 0x310a562c759139e 0x10c40808b190f86 0x2b5a218c61100d2) (w 0x1f0c59987750086 0x81403886130ef6 0x35f46e787a69633 0x359e28e85ca9ac7)) (q (w 0x21d24eac58913a9 0x1bbc6b4c36506be 0x41d461781489adf 0x238c42781e106ca) (w 0x24045d8883f1036 0x35cc1cd8871088a 0x3a3451b85fd1ade 0x30be1cf878e888b))) (q (q (w 0x36c42228e0d1101 0x346c8368842888b 0x76c4274d6f8cca 0x44425885cb05ba) (w 0x18044578cd51202 0x1bac605894d1402 0xb76216852f0aee 0x240a291c52308bd)) (q (w 0x15dc29a853b05ba 0x68464b42dd9ae6 0x22bc60588bc915f 0x28044b4807112f2) (w 0xb7616e89070736 0x253616e8e791271 0x27d264bc35f1731 0x18c429149f583ba)))))) (q (q (q (q (q (w 0xd43ba80711266 0x3b544298c390f4e 0xe3c1ca86910ef6 0x184c33285ef0f2e) (w 0x373c49e894d040a 0x3a3422282dd0aee 0x2d8c42a45239b62 0x214c76a877b0ffe)) (q (w 0xb742bb852303b6 0x253410286130cca 0x39e46d88e8d088a 0x3a346d882dd0ee6) (w 0x34bc6a442dd888a 0xc6c1ac8a970aee 0x3a346d882dd0bfa 0x241c52d8bb085bb))) (q (q (w 0x148e44a83a501fe 0x24e41758a6916cd 0xe943cb8969192e 0x22623b9c5fd01fe) (w 0x228c44e8d73192e 0x22623b9c5fd0ee6 0x317244ec8a31ae6 0xe9407f894d85d6)) (q (w 0x296c3cb893894b7 0x1dcc73c889d074a 0x11147468db10a46 0xb7651b85fd05ba) (w 0xb74222c4110655 0x38341d6898085bb 0x229c60588c28a47 0x39e44a08ebb0712)))) (q (q (q (w 0x1d644b8890f00e2 0x17f45008e0d1112 0x25041cd89191332 0x17f4291832b1cf2) (w 0xb7451b890f1332 0x229a16ece8d1b62 0x25045df8ae51c8a 0x341c53a8e791486)) (q (w 0x47c4c088c30b1e 0x22245888af917e2 0xc6c1ac898d03e6 0xd6447a87ce8657) (w 0x1d8459589708713 0xe8438288431732 0x3ea467788a70ac6 0x7cc1c489410376))) (q (q (w 0xc6c72889b7131a 0x7cc683800106b2 0xcae195890f131a 0xefa1c4c3e3177d) (w 0x23a41a443bf9732 0x33843af822d0f62 0x2e644b88fa91656 0xf8e4db89990376)) (q (w 0xf8c291c86d1281 0xb7419585fd131a 0x36c474683bf121e 0xb8416c868e87c7) (w 0x1fcc3b9cc9f0816 0x2e644b889190f56 0x2da4461858f0352 0x222473c89410736))))) (q (q (q (q (w 0x25644c6899907c6 0xcac2fe890f1352 0x3a341df89b705ba 0x6a43b943e39b62) (w 0x246c5d447738b1e 0x156c27787d10916 0x3e542d985b71c46 0x1f3e50b890d1662)) (q (w 0x222403881bb1606 0x218c3b988c30ca2 0x1d7c3fc87ab16b6 0x1e643cd8a3b0f8e) (w 0x25644a0839b065a 0x19464db890f1352 0x161c2c78f9f1185 0x3e7c167871e90db))) (q (q (w 0x3a9c34742cf87ca 0xad451d87fd1e16 0x33845de87590ec2 0x230c0d181111656) (w 0x8144d48959059e 0xad6487807110da 0x194415a8e151111 0x8145cc89711986)) (q (w 0xefc4db890f1332 0x17f44c683e30dae 0x36c474682dd0656 0x1fcc3e742b59302) (w 0x1c448c87590f86 0xb3e1028b030c32 0x230c46087110fb5 0x1eac3ac870f1a2a)))) (q (q (q (w 0x1b6477943e39282 0x229c48c83e28ca3 0x25041cd890f1d76 0x1c3e1cd891887c7) (w 0x1c4445388c10fb5 0xb8478688c314ba 0x1c3c3d5840b1586 0x17c035872d10c6)) (q (w 0x81458183e300ce 0x6ec1cd82cf12e2 0x25644d4890f1282 0x16e42ac8e7287c7) (w 0x116c276851919f2 0x120424288630fe6 0x18c402d806b0e1e 0x6ec1cd82cf12e2))) (q (q (w 0x38ea240c9591352 0x279c6be86d91b02 0x10f42408ebb114e 0xb3c4b8863107c6) (w 0x6ec48789a912b2 0x25044db839b131a 0xd7c44489810076 0xcac2fe82b506ca)) (q (w 0xb747468db11332 0xcae29f8b26856b 0x1c433f87f90b6e 0x25a44bc87b109fe) (w 0x6ec6b9839b0f42 0x14fc3fb85b687c7 0x1c433f82e5177a 0x26144ba820509fe))))))))) (q (q (q (q (q (q (q (q (w 0xf8c0dd82eb133a 0xe3c36a8dc487c7 0x160c3d085390d82 0x423c3d7842d1042) (w 0x38041728ac11496 0x3a4c4bc84ff00e2 0x6ec1f183ad12ca 0x2c621f1c5fd05d6)) (q (w 0x1e5c33283950d22 0x24cc58f803b128a 0x17bc1f18939127a 0xd7c1b282b51d1a) (w 0x36c466183590bfa 0x35cc1d6888c87c7 0x12064408d6910fa 0xd9415a8db107c6))) (q (q (w 0x208a1f1c3590bfa 0x30ac3e1470f9022 0x3e409747cf8736 0x6ec3e7870f021a) (w 0x10c41cd84ff0c22 0x25fa097cd570ab6 0x1ff44d086c1209e 0x1d743b089cf1036)) (q (w 0x1f42387c1bb0eb2 0x3e409584e915be 0x262c3ca897e8257 0x10c41cd81bb0266) (w 0x1c3c51d82088863 0x4bc09584310eb2 0x19946ab89d10ab6 0x13fc01d89130736)))) (q (q (q (w 0x240448181bb0c22 0x23f4483887111f6 0x3a346d883e31216 0x17f41af8365056a) (w 0x3f9c6fa412b86b2 0xd46b185711e7a 0x23f4233884f0e86 0x1fe44bf412f80b6)) (q (w 0x9f402e87b10e6e 0x3fc44a8a3f025e 0x23f4485810101f2 0x4142097c39b0376) (w 0x210c4bf840b1342 0x28ec3ce87f90f56 0x8261cd81bb0f36 0x262c3c78ac5026d))) (q (q (w 0x34544d0827887c7 0x1ff43f98761139e 0xb7c17383e312fe 0xe6c0dd840b1586) (w 0x4dc4c5897e87c7 0x1eb43d8875b0ff2 0x3b44080812f07c6 0xec48986650412)) (q (w 0x21c447d89030376 0x36c448588fd120e 0xd7c1b282b51d1a 0x4ac31883590bfa) (w 0x1cdc02f8bbc825f 0x13b423b42099316 0xf8e2d985b70ab2 0x199c3e689c31e41))))) (q (q (q (q (w 0x1634625848b0b72 0x184c2f783e30b12 0x34ec57a43e3902a 0x1e0c3d08409142e) (w 0xf8c3fe87b30ec2 0xbac01d89b10412 0x81407c81010376 0x8262fe8d730c26)) (q (w 0x160c6b186510a69 0x35cc1048985211e 0xd642fe863106ca 0x285c39b897e8413) (w 0x1ec43ad87f907c7 0x26741cd87a10f5a 0x8244ca89790076 0x3e408081bb06ca))) (q (q (w 0x2582104c3590bfa 0x25444a58d730076 0x1a8446344318bfa 0x117e22f871109da) (w 0x15c42c0901d0719 0x219c02d845f1ac6 0x299c5778e011136 0x18c44ce82050c26)) (q (w 0xd942fe803b0376 0x2ea44bf438d86b2 0x1ec43ad87f908bf 0xe6c4ca87a10f5a) (w 0x6ec2fe838d1ae6 0xe361b283590862 0x1e643bf8f2d15e9 0xbac83584090662)))) (q (q (q (w 0x299c1cb839112fa 0x184c700805f0376 0x8241c68e9312f2 0x3a346d885ef0862) (w 0xd642fe8365056a 0x3c62104c12f0256 0x1e9c6b1843d0e1a 0x68c45987111182)) (q (w 0x36843ba805b08be 0x1e1c3ac877b0fe6 0x24f409586310bde 0xe9444c8395125e) (w 0x199454488530f2e 0xec15a8613128a 0x24e41028365163e 0x4bc1ac85fd1b62))) (q (q (w 0x1e9a1c6c20906be 0x230457682d718ee 0x4b445982570e22 0x1fcc1f181950346) (w 0x1a4451f87590ef6 0x214c1c6810101f2 0x19941d28a891132 0x184c01d89450f2e)) (q (w 0x24f44978b1f040a 0xad46d882091272 0xd642fe835f06ca 0x4bc240812f0256) (w 0x17f41b282b51b62 0xf9c1de403b86b2 0x600085fc8257 0x32a2096c0431c31)))))) (q (q (q (q (q (w 0x2c8409a412f8222 0x107a104c071040a 0x35cc4c241d983b2 0xec3774257926a) (w 0x46c04087a68077 0x41d41c6c1491a8e 0xe340a143bd83a6 0xf8e1f28f26871b)) (q (w 0x1c9220fc563160d 0x3cac34a846b1ece 0x1f8440b825115fe 0x7f41168c2b0ef6) (w 0x290c55c8a970692 0x4245888af9071e 0x199430981f31dca 0xbac18d8e51130e))) (q (q (w 0x2c2c4504251920a 0x3b243bd8c2b0742 0x224c175831b0c26 0x261c0f9825110fe) (w 0xa3c482831b1ca2 0x9464bb8e79126e 0x25dc12883bf1321 0xa3e82e816e84a3)) (q (w 0x24146b98e79126d 0xad474682510bfa 0xb746d8803b130e 0x26441d68976877f) (w 0x94470683bf0863 0xb7401d8db1056a 0x35cc21842519d1a 0xd641af85fd126e)))) (q (q (q (w 0x261c482825106ca 0x3a3416e82b50076 0x15b4006403b9b62 0x2b940bb42518af6) (w 0xb7652b8692856b 0xefe4ba83ad12c9 0xe6c218c9190eb1 0x11ae51d8f0a88bf)) (q (w 0x2bfa01dccdd0075 0x1d4214447785d6 0x2c9a240c1411f46 0x18460d683a100e2) (w 0x18c60068f191031 0x2a3a328c2ef207d 0x160471946678ab6 0xe2e1c589aa8d27))) (q (q (w 0x2dd2350c6a71b11 0x41c2386cb771e6e 0x116c5fb470f8a5e 0x1e1e0e38b3c8eeb) (w 0x159a3cccda70bf9 0x227a3d3c5b70a8e 0x2b943ea47cd8b06 0x1be40aa8e83063a)) (q (w 0x142471a90248f9f 0x3424e45158a2a 0x1f563878012893b 0x3062408c2eb16cd) (w 0x34bc72c48158562 0xe8444f48198a6a 0xa8405a4823926a 0x1dc205ac0e501be))))) (q (q (q (q (w 0x3e6c2b682a18026 0x5c150456d8af6 0x1dc60ed8d668543 0x25e224ec0130939) (w 0x227c49a898111aa 0x1ecc5e4484f930a 0x38e4341867c90db 0xa82449c8df13ca)) (q (w 0x13a244dc56f0afe 0x4da474c13701f2 0x166415048fd89d2 0x1dc42e2825d1203) (w 0x171428e8900920b 0x373a480c1e50b96 0x6b4725490b8aee 0xa8471a8b969227))) (q (q (w 0x24be2bd87709237 0x24de0e0811f1aa5 0x35f249ec43d1ed5 0x15b40bb49418b06) (w 0x39c06180c51f4a 0x27c0e0802b1a0a 0x251637289028adb 0xf721dbc3b70bf9)) (q (w 0x6cc548436b86d6 0x124450849518ac6 0xec2cc8a2e92b3 0xdb60cb836c92c3) (w 0x7e332866b003d 0x17f24bfc56f12b1 0x169478943398672 0x26562d28c3c9323)))) (q (q (q (w 0x14e24cec6d50a6d 0x40409a49a98962 0x2f840c049ab80d2 0x270e3168b129363) (w 0x2cc2500ca5f0bf9 0x16344944a1189d2 0x28be1cd8a3c9253 0x2a9a51ecb050bf9)) (q (w 0x17f252bc4fb0cd6 0x17846a4431f863e 0x14ec40c8e590de2 0x34e22f0c5350dba) (w 0x156c5594a5b86ca 0x19bc27e8aa694bf 0x2b061fc88aa89fb 0x11d21b4c3690bf9))) (q (q (w 0x17f2255c4ab09ee 0x8742fe43c18782 0x84610885fc843b 0x17f219bc3370bf9) (w 0xd642fe433b8676 0xed61da85fc86b3 0x17f219ec33d0bf9 0x85c2fe433f867e)) (q (w 0xd561aa85fc842f 0x17f21abc3570bf9 0xc9c1e4431b8636 0xdde19383768793) (w 0x8a2112c3270449 0xc9c1154229864e 0xf3619383cc8457 0x17f21e2c3c50bf9))))))) (q (q (q (q (q (q (w 0x2b942fe43c38786 0x2a5e54b85fc958b 0x17f2572cb2d0bf9 0x2be42fe4aef97ea) (w 0x2be65af85fc95eb 0x17f2543ca870bf9 0x28cc2fe4b0597ca 0x2c465f885fc9467)) (q (w 0xf42589cb9f0bf9 0x23fc2fe43d1864e 0x2c6664185fc91ff 0x17f2590ccbb0bf9) (w 0x31a42fe4b2d98d6 0x2c2e58585fc9663 0x17f2514ca290bf9 0x33dc2fe48d191a2))) (q (q (w 0xf761ee85fc967b 0x36425afcdef0bf9 0x38942fe4b63864e 0x86610c85fc96cf) (w 0x17f232ec65d0bf9 0xc9c74c42cb8596 0x26ce4d985fc96d3 0x17f25bacef70bf9)) (q (w 0xd9c2fe4b979e8a 0x294e52985fc86cf 0x17f218ec31d0bf9 0x28842fe4ad195a2) (w 0x2e6679485fc9443 0x17f25cfcf930bf9 0x272c2fe443f887e 0x98e13185fc9397)))) (q (q (q (w 0x17f232fc65f0bf9 0x2f0c2fe4a9b9536 0xa6614c85fc977f 0xeb251bca370bf9) (w 0xc9c1c143ad864e 0x178e2f185fc8707 0x386a3b1c7630bf9 0xa0c2fe4bc3864e)) (q (w 0x32e06585fc8507 0x17f22efc3270bbd 0xc9c1d4421f843e 0x2ce19380b28753) (w 0x17f25e4c3271e29 0xc9c5a34be59f96 0x2fc65ff85fc968f 0x22c253aca750bf9))) (q (q (w 0x39642fe48b1864e 0x2fde60785fc97eb 0x17f2542ca850bf9 0x3b942fe4bff99da) (w 0x4ee09d85fc981f 0xefa60cc3271a85 0x1c342fe4327864e 0x1c363e785fc877f)) (q (w 0x17f23e7c8190bf9 0x17842fe436b86d6 0xad615a85fc8bc3 0xcca2feca53137d) (w 0x48c3f3433383fe 0x103c7ad4819824a 0x17b4749440f971a 0x106c16b86c51d92))))) (q (q (q (q (w 0x12f42618bc3081e 0x343a261c90311be 0x278420785310cf2 0x168450784c302ee) (w 0x2d6464282650a36 0x15dc23383e711ee 0x7741d58e6f10fa 0x3ab437488310f06)) (q (w 0xeae4c08c9911be 0x103e0f1867d1841 0x103c261c3a710f9 0x1e744fe8985113e) (w 0x26f2207c6e91062 0x130c44f4197832e 0x3e72261c9fd130a 0x1e7420784c303c6))) (q (q (w 0x26041d586e91062 0x25e41ad8a348757 0x188430a897b1206 0x103e23388df0c16) (w 0xeae4c08c990756 0xf840fe81091e45 0x1e0c57a833b1b7a 0xc6c76e88310ec2)) (q (w 0x240a036c06d06a6 0x21f442c806d0bfa 0x1b1c44f81e303ca 0x326420783ab0496) (w 0x2c7a036c98111be 0x160415043ab87fa 0x32ac2f5440f8ae2 0x17f6038865a8987)))) (q (q (q (w 0x182e2ce83e71bb5 0x240439382811009 0xa7c150857319fe 0x182c20c841d11ee) (w 0x1b4358835d07ce 0x237c4bb83fd1492 0x196e73c89828503 0x18d480e42818502)) (q (w 0x3480846c58122 0xe8456948058026 0x15dc0ca88691ad2 0x3d4433285c90ab2) (w 0x38cc446859d0a12 0x222435784110dde 0x2204144887112c2 0x26e2208c88b1fea))) (q (q (w 0x257a222c4451a22 0x79a438c079183e 0x11f443883e71d02 0x172438e872109c2) (w 0x375428a86d50542 0x15dc7d7878103e6 0x1fbc21d8d951b9a 0x21c635784450dfa)) (q (w 0x3222480c7a11221 0x22a41d08c2b0f56 0x1de251ac8651286 0x1eac48086c50dbe) (w 0xe844cd86af1856 0x260a362c943035a 0x2e2457b4779999e 0x1de2480c3a10cca)))))) (q (q (q (q (q (w 0x26d42088a350d8a 0x111445488711336 0x30ac3d5827c8d8b 0x3ebc2bb896f10ca) (w 0x269251ac9430d5e 0x294e34a86a71742 0x246c2ff82630c99 0x294c2758045009e)) (q (w 0x4c19e845d03fa 0x1c3c36e86d90a2a 0xe6c6e785351ac6 0x21941778a35071e) (w 0x250c362857712de 0x1abc7d7841103e6 0x26d4438899b0cca 0x23dc4984263888a))) (q (q (w 0xe9459845158d5e 0x200c41f8709071e 0xf9c35089a515ee 0x15644548665085a) (w 0x166c4cd85151ea2 0x31d228ac6af1f5e 0x3ebc4da8515133a 0x21c422282630d5e)) (q (w 0x11f403c87da84c7 0x14564ee84e1183e 0x1ab405882291029 0xfe44ce8723087a) (w 0x7cc0f383171d02 0x15dc28485c90512 0x2584150859d1ea2 0x2c651b8e790d5e)))) (q (q (q (w 0x241c47d89011129 0x29a43d043179212 0x19941028bb48d8b 0xe9407f86c51272) (w 0x40da18bc317113a 0x229c1028a9d1b4a 0xc5c48789991346 0x145218bc559085a)) (q (w 0x2c418b85370a62 0x65473c8a37079a 0x14247a885c90aee 0x1bac15086010b3a) (w 0x98c01d828912c2 0x104435788710d16 0x1dda058c4450dfa 0x1d2c06a42638a12))) (q (q (w 0x10461c78c2a862f 0x11165628b830639 0x2af2284ca210cbd 0x57228ac1b705de) (w 0x23347fc415d8aa2 0x250a29bc0330a6e 0x3dc470e468b9f92 0x2484127821d045a)) (q (w 0x20844d287830d52 0x23cc34a8aff1742 0xc6c4cd866518be 0x1b54596872303fa) (w 0xe6c1c782eb0da6 0x1c841fc89b51222 0xe4c617424f87f2 0x1dde2b08a568e97))))) (q (q (q (q (w 0x200e2a684b31261 0x240ac1c504c9 0xa3c0bb48718196 0x19e431c85e4851f) (w 0xc347b144398872 0x22765d78726912b 0x1e0c37386b51301 0x206c41787c91062)) (q (w 0x2612466c621105a 0x1f361cd83990f9a 0x41cc00380291ed5 0x10ec31e803b1832) (w 0x160c8468a6691e7 0x12b433948fb8f9a 0x12b61cd87051a36 0x19ce31c902d0909))) (q (q (w 0x260a426c1fd1099 0x14c466649019c1a 0x124429482c6920f 0x24dc04f89e1092a) (w 0x243e0e98009000e 0x1a14505838f1429 0x1a165408e370b0e 0x259248dc3ab0ddd)) (q (w 0xfe445c49379b52 0x237c3428b1d0352 0x258648d89348d0b 0x25be48086e71509) (w 0x75420b838f04b1 0x34d472d8587032a 0xa0446f8c8f0702 0x26044df835d07ce)))) (q (q (q (w 0x261212cc9351202 0x237c6018b8d1676 0x266634e89be8703 0x20bc42c87f91a4d) (w 0x227c37489651d42 0xe0452e86010c5a 0x2614614887111ce 0x26643918b1d0b0e)) (q (w 0x21f448183e711be 0x347c825487192ee 0x239c121862d0bfe 0x1c7c36986e112f6) (w 0x237c43886a51af2 0xf9c03682591302 0x301c3554871926a 0x22541b383810d4a))) (q (q (w 0x1b41f3897710e2 0x21f44c0893511be 0x1b649a865b04b2 0xca12cc1d1177d) (w 0x88611085eb055e 0x3aba157c7cd1269 0x137c21386d90442 0x10ec23e84e108ba)) (q (w 0x1c2c36a8dd51a82 0x119402b8be48443 0x11f424286270442 0x37543858d410876) (w 0xd74667893486cf 0x38740f64381828a 0xa74070838107fa 0x12fc0a085eb044a)))))))) (q (q (q (q (q (q (q (w 0x18f436e85810ae6 0x14402a80571fc6 0x11f4242862708ca 0xea43858d410876) (w 0x14bc110849d06ce 0x1467ff86d91baa 0x2f2434388e508c9 0x119402b836700a2)) (q (w 0x11f43138221093a 0x1b7421d8fff090a 0x1c2c6a0852f0db2 0xb6c7b440519baa) (w 0x136c26c871c80af 0x1446e684b3093a 0x1466ea86d50a5e 0x15cc71a8c710541))) (q (q (w 0x1f46b5843b0f02 0x1444f38dd50fb6 0x1460288d9480fb 0x1614829867705a5) (w 0x261452e887c8443 0x14bc6ca42d3913e 0x142c1c0c22106cf 0x10ec23d84b30a42)) (q (w 0xd9c2c243a98c72 0x117683c84651726 0xb4c33b8f1d137d 0xb4e028843b0dc6) (w 0xea2259c5751d11 0xb4e16984b308ba 0x10ec6428a19137d 0x22c46ca445d8f02)))) (q (q (q (w 0x18e421d8bab097f 0x1b8c22e44db91d6 0x12fa169c2d30ae6 0x119222ec43b0116) (w 0xe1a25fc48d1726 0x1e7436588430cc6 0x250c112903704c2 0x41e427084db1d2e)) (q (w 0x3dac232847908ba 0xea42ac86390876 0x7f445480511116 0xe02130c2d31372) (w 0x18e4130845b0dbe 0x37ec16983a9097e 0x198c16b8abc84c3 0x136c4a181ad0d9e))) (q (q (w 0x26e423c907909c2 0x3c242f68f6b08ca 0x222c45482611946 0xea431c80510876) (w 0x1612130cda905a6 0x1b6403f843911d6 0xec46ca8dfb1832 0x18e421d8261000e)) (q (w 0x4a130c43b0a76 0x10a421c807f1b82 0x373c36c852f16c6 0x10ec3858533167e) (w 0x142c32042d38c72 0x14c424e8b630852 0xe0631c843b0e16 0xea6009850b0e35))))) (q (q (q (q (w 0x16042b883811b29 0x19ca1c0c26105a6 0xb4c2b8838108ba 0x98631c843b04c2) (w 0x12741d4843f0925 0x28fc6ca870f0db2 0x98483286390e16 0x148411042d38876)) (q (w 0x124c214847b0a66 0x18e43858427091e 0x886169843b20ca 0xb4e1d48517204d) (w 0xe0621f86d913cd 0xe0421d82d30441 0x8861b3863904c2 0x1272130c6e3113d))) (q (q (w 0x3362169c5310a5e 0x16943d2436780aa 0xea6521871e8703 0xc6c32e824117e1) (w 0xec637289828483 0x318221cc6630985 0xbb428286c118b2 0x5960b280d6887f)) (q (w 0x248a22ecfaf0b91 0x189c6c085e51136 0x10ec37289a50b9a 0x11e64c182211b9a) (w 0x4082247c38f0f41 0x3dda24ecba9142e 0xd6414c44bf8de6 0x130e01e87368533)))) (q (q (q (w 0x290210ec21d0679 0xa4c68d44db8a02 0x3402149c39b0816 0x2514484450b8b02) (w 0x109621289110076 0x2622c2c391065d 0x13c435c40998a06 0x9de13b8ec28bdb)) (q (w 0x26c2313cc590271 0x102a31cc4cb0736 0x260a068c0d101a6 0x1092069c9731ab2) (w 0xec798436f86de 0xeb466546419262 0x14ec4a78c0e8cb7 0x1c5232ecbf71a5e))) (q (q (w 0x19ce379902316d2 0x290c35686a72045 0x124429546879c6e 0x28841a44491892a) (w 0x421c84144958636 0x6c261468f8d1e 0x315a00dc47508da 0x1a5474d446d9572)) (q (w 0x237c28386ea8987 0x227c46f90148a0f 0x259403889791d76 0x21f431b80010c86) (w 0x141c4bb86e71202 0x3aec44f858313ee 0x4321896500e2 0x18dc4bc850712ee)))))) (q (q (q (q (q (w 0x141e373890110fa 0x1aae080806715e1 0x1092283c5070dd5 0x1b2283c5070ea2) (w 0x141e28386b98d62 0x23cc4bc88fb16c1 0x2604373890112ca 0x39e449a84250a0e)) (q (w 0x23ec6488f5e8d97 0xec4bd89791d26 0x141c4c086e71202 0x1c2e73c8935084a) (w 0x3514331855913c9 0x1c2c34286950d7a 0x25ec30486cb09fe 0x260421282eb0076))) (q (q (w 0x240443e81bb0a0e 0x1bcc73c89350dce 0x1d72342c6ef06b2 0x2db409c85f11fe6) (w 0xbac304807115fa 0x15d444946bd8376 0x1b2a385c68512ee 0xec385864f08ce)) (q (w 0x1b2e51b85070dd6 0x1c2c4ac87710541 0x227c45c857d124a 0x6dc0d681a110b2) (w 0x1a144bb86cb032a 0x24d4373890110fa 0x141e14485071cf2 0xe08b800300e5)))) (q (q (q (w 0x26fa039c5031dbd 0x226a08bc8df200a 0x1b435889f7156e 0x26fa08bc11707fa) (w 0x15f670789010b7a 0x27aa342c1c71879 0x209c4e788310f66 0x30fa365c82f0ff2)) (q (w 0x2c644c2856313a6 0x227c45c896f12f2 0x29240ef885903aa 0x1c2e49a806d15de) (w 0x1c6e2b1824b113d 0xe2441e874f15a1 0x1c6c18d89bf0e02 0xa0477a89850cca))) (q (q (w 0x240446f806d0c1e 0x24d41b4896f12f2 0x1c2e1fe87018e16 0x109223ed02d08f9) (w 0x352c18e427184e2 0xce238dcb7d16ce 0xc6c4e5474f8dae 0x1dc6371870a8ea3)) (q (w 0x1f6a3c0cd5d0849 0x21c66a381490052 0x14ec29a8d2517e9 0x225623c899a9127) (w 0x23122f0c5590bc1 0x2b9457781091392 0x22a2458c70b1cf2 0x22c22f0c5630bc2))))) (q (q (q (q (w 0xe3c3828837139a 0x29d410c87710bc2 0xda43a883b70772 0x3a8a2f0c70b08a2) (w 0x153c47f824120f2 0x25cc02888931a4a 0x2fdc10c83b70772 0x2b8c1c483b507c2)) (q (w 0xc6c1b4875120be 0x269210cc3070ee2 0x2b8c1c483070bc2 0xc6c1b4875120be) (w 0xc1c4c782190ee2 0x4ec6ff42198ee2 0x46c09087db06d2 0x8640f1905f0d8e))) (q (q (w 0x8640f183690286 0x1ee03d84248433 0x33a120c31b052d 0xc143db80e709ba) (w 0x33e04081df04f6 0xa2614487970849 0x1c1a183cd8d0c81 0x1b321b4c3a50ac6)) (q (w 0x53c3e844dd8cf6 0x9b61368424829f 0x41f469a84d70d9d 0x135e3118c090d3a) (w 0x26922f0c1bb1651 0x2b12320c6070c36 0xc6c78b8349046a 0x2bbc45f470b86aa)))) (q (q (q (w 0x20406e47519106 0x46c16688b5013e 0x1c2c5d683490242 0x2b145eb8b110e17) (w 0xd5c577831b0782 0x212c1ab831b0672 0x290c385477195de 0x1e6457a821f158a)) (q (w 0x2e644258771118a 0x21bc18d8aef06ae 0x27c0148d548e17 0x2a5c57a87fb063a) (w 0x234451e83490246 0xa61fc831b06b2 0x61e2d28f19030d 0x211c5d380292121))) (q (q (w 0x6a40de870b14ee 0xa64378195036a 0x1c2e44186e510f9 0x23bc07285110fa9) (w 0xb242aa8eae8ee3 0x5c44f0895704f6 0x3c06d851d056a 0x1be400940db8aee)) (q (w 0xc4c16484eb1d5e 0x29405389570ad6 0x15dc3b880db01be 0x13402a804701b7) (w 0x2947eb828e809b 0xcea147c27f0782 0xc4e1ab831b0422 0x124c1878b6b1ca5))))))) (q (q (q (q (w 0x20d404687db101a 0x290c58883490236 0xa4437831b0626 0x1c2c2f1835715de) (w 0x20740d288b48627 0x124c08d8c0e8927 0xc4c2f18aef106a 0x2e745ba43138e16)) (q (w 0x124e1ab82cb8596 0x48408d8d3d1169 0x6c40cd884b0926 0x1c2c1ab8aef032a) (w 0x1b9445c44938626 0x2d72275caef0ea2 0x46c0908019129e 0xd5c0a4813b0033))) (q (q (w 0x654249886f0aab 0x1fb475c45e38e16 0x2045218bad0692 0x216c406809f051e) (w 0x48408d85e31142 0xd5c577886f0636 0xc4c24984eb034a 0xb2c0ca80290e16)) (q (w 0x65438583570626 0x26cc0618f108053 0x38842d083f90326 0x65418d8913111e) (w 0xa3e01481ad0342 0xfdc51e86e11189 0xc6c70588bf048e 0xf0405290448597)))) (q (q (w 0x124e1a883139486 0x22b462381950596 0x68418d828f1c16 0x22b418942cb8052) (w 0x36a189c31b1c16 0xd441b38049009e 0x311c45682cb0626 0x6541fe831b1c16)) (w 0x36e14780290342 0xd544d98a551441 0x6dc28f01b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(1,46196027622608639522112334557918339078),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,8301764500431706292252),(13,8296317647994327530687072294838290),(15,6653432572926306143540192479879238),(19,515044718533180521813973803150),(20,1035863651913048088),(23,544759511011474145549510393989),(29,2040039),(38,306286035108589409447058595350867214393396),(40,15369576601),(43,111225344837137533896089641),(44,69823804943402543954854023),(48,17614096554156082378927485722017472516),(49,99135754523020228232028167),(54,7516897344),(57,111225344855152481691770897),(61,84121834545192),(62,1080989819751440537),(68,8523301073000357404737),(76,4462526301070741855843290250944529),(78,277323052425788736680382013444),(81,8707854109071897665669),(88,1080987619117170808),(89,5111711973284187454607561636053045),(90,515044717463179285298995593348),(99,8523413685532506710159),(100,8301967165713808564359),(101,15504023604),(103,477897147035715376582063341701),(104,11806281034482084618249),(105,103372308062897257459728406),(109,8486515666290286690337),(121,116010960257179),(130,20771337599837721755763337266649415684),(131,4464580457792821952520),(139,139101173915734),(149,139101174431917),(150,262474118556631218402674139167),(151,29319661219451688064376857),(152,1139537714418565279),(157,6789090952890425581620),(163,106113543643272),(165,945853788350210075),(166,2150128559605231334346751075393563),(167,980480550526275350749570637851),(174,995397782834741403),(178,5517045693220848859899575601864712),(181,703187724824897537175839735820),(186,7564052382712339865754),(192,517282369375186869726752533728843304239136),(195,8227964015537009295493),(196,552174456161016907438387986568),(198,68010157743385838343037070),(200,67102393593621030745907342),(203,36572699452641923228180500),(236,869295894025183377),(244,1139537714418565277),(248,19949194611138482535448580),(249,1966243),(250,123709756276895),(252,1116972980930379863),(260,30528070408617470172774420),(261,1139543211977056457),(262,10773348923201055662084),(263,5829873724570430832665),(264,95119098552372),(267,92919806599220),(268,12953264180),(270,846774598091448372),(271,12349259828),(272,16175112393),(273,3568273057008499690310134700855043786350411785),(274,774711505958502453),(275,1026915284316102788),(276,1026913085091250229),(277,1026915284114505781),(280,89464348038143194538647559),(281,279807698175895012607363776544),(283,1080969473349263401),(287,41210753672987524732498924795067564152),(288,1040432679261102132),(291,1035923583082487942),(293,12953296948),(295,41210936212205027956863933316887748669),(296,1013431426018943109),(299,76169410694408231476174889),(300,72846082535910471099473972),(301,69823804902881143901438114),(302,123709823770784),(304,10469974044),(305,1080987620258488521),(306,8892344075503711551645),(308,96725429056282854917668884),(310,8560118003803140194344),(312,8560118009300698333224),(313,12953116724),(314,6247229765882245932743214602797062),(315,1961687838644820449341805604379008460748215830276865253401),(316,3910993502291873857566),(318,11806425149670160539665),(320,106113140523094),(321,139103389237300),(323,2535558721303479567159450793091080),(324,9187041560789963472949),(325,102266259734690),(328,1711436584655921197),(329,114859759342582636816474144),(330,257520848090887012944982867976),(331,1040432680938971271),(332,139104932347956),(333,126034501461787381667758092),(334,1031448572636569773),(336,131956026753228),(343,995401076537008181),(346,66497340275413366634283060),(354,105015844151461),(355,515045321926098099812703469702),(359,1393940871415209480194240137420358345258434585),(360,869298093987987609),(361,14161658060),(366,76171219038349435975631013),(369,14610330271413866733609),(370,1052283189273656539128162230280),(381,8892199939422029078685),(387,69219305189670870863249510),(395,130869171668525777130995720),(396,15302459539),(397,1466420),(398,6420241645857945133108),(399,12013690932),(403,8523296565550492745781),(405,18777272484797311280757845317650685960),(409,11363464594522804396052),(410,16912449657),(411,846777896962129972),(412,103366442500148),(413,101167016476724),(414,103366039732276),(415,103366442385460),(425,12953526324),(426,12416524340),(427,12416393268),(428,16711622708),(435,109414159106183),(436,14020088505352818434077),(437,9187564022331298021428),(438,4611924726252015132694),(439,106115288473640),(441,833250051756654632),(443,9150449853404493840437),(446,1878035133500973082),(447,136352327458880),(448,1071981519777022111),(449,623988277804234894565610455093),(450,10604191774),(451,14020088505352482988085),(452,1040437629144154287),(453,517249969199440316075822910370519823327278),(454,828750302635237489),(462,11806208965891655467037),(467,1387177408263856153),(468,137454926790818),(469,136902151184470),(470,1139537709519003701),(471,127008761307271),(472,16643981415),(473,1139514621251829917),(474,106115557072948),(475,106115556941876),(476,139101174472756),(478,9187307297360724500593),(479,7121271963854503551028),(480,103915459944500),(481,139100905906228),(482,139100905775156),(484,7084401006900166230069),(485,113260906021007),(486,1135012671898484789),(487,1130509071935569972),(488,1135011021691519029),(489,4612172464368527114300),(493,1139547059999326328),(494,8892199939422029086772),(495,477898356109135971996419629198),(496,106115691282594),(497,869295894293635207),(500,869299742987010207),(501,7121271971551219261593),(503,1085481321193816223),(505,8191196629828961018006),(506,1040429382202810518),(513,16644964464),(515,2535581005434108737882547498123296),(518,1139516820946174112),(519,131956228079773),(520,1878104956851855461),(521,1589826197825953833),(527,309519165960682786820964196377),(529,262470492369517729969126883367),(530,1376296),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(536,1265567024655278121),(537,1787970838340345860),(538,1459221259950268420),(540,1031445274101579885),(543,279807093712985176152027070481),(546,544746211536186300568700067892),(548,262462935697620345009482309662),(555,262474119257666047147497807878),(556,12027736550504854511622),(558,9150598484838996770936),(559,10367633174907889033257),(560,10330415388002196004872),(561,113263121064070),(562,126457663250566),(564,89464347903048400192700433),(565,1878069768050090020),(566,513177382011240266029320324987008812974128),(568,54500457445390403898905619738776354820),(571,111225787599531549271793705),(572,136354811420792),(574,72845824317529935047622789),(576,63776814450411633946804369),(579,12396716470724299653136),(580,106115490054320),(581,15053020595190753755202),(583,11806767449630455439392),(584,1080984321119551632),(585,4563982917652010420515250382184500),(586,6789163018732478636084),(587,9298244508218461790415),(588,125908712800453),(589,13577312602188096593959),(590,1012719580152844824450391343129),(592,8080529675635695755414),(594,8052809885368284702762095335383058),(597,940933566386292390880713711624),(598,940944446718664416743829970988),(601,139103052963936),(602,9335178533160573698257),(603,105015374389413),(604,72544293960510362747142301),(607,139102986428578),(608,11806479192864413949969),(609,111229993457177056246308912),(614,13577312604388730724400),(615,708130115216726802933680914454),(618,13577312602189103489072),(619,8892371100949431197858),(621,12986944728737325260817),(622,8892402626147359522989),(626,9224385467181551575197),(628,14647043593583743614985),(638,309515538777373061912037949457),(643,16980582486),(644,1040424433528053812),(645,923341288442667153),(650,37783101313542317509124113),(657,16107044928),(662,137454054547615),(667,76171182104309096405598341),(677,1860038329325281306),(679,1135030265091489948),(681,1794203),(682,68008054819062836124614684),(683,1387177408666705940),(686,12986944727088997072925),(690,262472305979671133941301526556),(691,307041169708493860410606764060),(693,8892344075504718160017),(694,39881403930750900836600231248417398917),(700,9335169481973605072968),(702,1139543211976630358),(706,1387144423317872660),(715,262472003637517751443241058334),(717,123709957873821),(734,9335137995815923228758),(735,13422764104),(743,15436906723),(745,6653432572926306143524798847303729),(747,107599010140683813456879657),(748,1603336997580382213),(749,107599010140684363212816420),(750,139103657795686),(751,1711473419906539573),(752,240182432915918712263783161878),(758,111225344864161882050256969),(761,1013431976647467161),(766,279803768724151291762180300820),(773,123708951240864),(776,309519164669266573278274854934),(786,34156065406625514898464798),(787,1661845856363642888),(789,36573843402994766265679897),(792,119860593139845),(793,4612194980714175078429),(796,63144820480370397701593152072028954656),(800,1117019159009239113),(802,9335178530957926088861),(808,34155733495845923638968337),(813,9335169477575558488117),(814,120957151944756),(815,127006345076788),(816,2150158270771006118239077379776518),(819,4612122919274396909628),(820,123708548292741),(822,309519165997544756919495245870),(824,37782658519626953905217568),(825,626470203914072468239722709045),(826,257520848090832965900827885576),(830,123710025072726),(831,2292152471877090238220027570757657),(834,67103020796429785594249361),(835,1139542661013012642),(836,15975119076206586167301),(837,693321382484719265042930016276),(838,1135039063399366828),(839,3925101313739088668212658934113614508121653279),(840,15385071003414905135145),(841,8154442778558623580184),(845,33551602663459632861003820),(847,1085494517682479270),(848,127008694198462),(853,18135842833758628912242693),(855,15101173961),(857,20106723552424035064771149813984206852),(858,500950148459655933253254766961217501470737),(860,16173940800),(862,279805582297348167637781389332),(865,106389051208812818512216095),(866,34154552751087973879250964),(867,1085473623941316660),(869,62642404842752793205375061250470805536),(879,1117016417478754424),(890,15571148963),(891,1335449),(896,84118411411508),(902,4685786330015644666418061559078964),(903,1794205),(904,1040442025512673415),(905,139104396050663),(909,4888575746503794659020376374313012),(915,84122774044758),(916,1873533183140954144),(917,49183545467200383874201322732220628996),(918,1787965337157812228),(919,1085495069048963248),(920,14352044306644888551455),(921,1823994134176776196),(922,3318039),(923,1842008532686258180),(924,10201538584),(925,229252201357332),(926,3514653),(927,11843318661460032880688),(928,28412966809682178847457300),(929,178283314408939000453610389508),(930,3318025),(931,3350797),(932,3481873),(933,15089999660526313381934),(934,4464580475937247166496),(935,138001327259700),(937,25994340227052891329839108),(938,262470492037476332793191841836),(941,3449113),(943,3514649),(944,3547417),(945,103366442246196),(946,3547421),(947,3383583),(949,3547423),(950,689131017068421206),(951,3252517),(953,3925366737142386083887481578132847604015636511),(954,1040445326866243729),(955,4612194978516762591264),(956,16644882552),(958,3449129),(959,3481897),(960,136904567095336),(961,3547433),(962,1445711009750097961),(963,7674561691126296838279),(964,1783483730447679532),(965,14499618272979467206722),(966,1819512527466643500),(967,1842030525603495980),(968,76473782543651417588236445),(970,194067829268500),(971,4612194980714644938793),(974,3547445),(975,14942340130748496445506),(976,11806425149670160670752),(977,1802419),(978,130857119236286),(979,479138177808791629217637021399581699866652),(985,3547457),(986,127007486099615),(988,3252549),(990,10330361345906179227665),(992,103669558433004410817028104),(994,13614165544744260255752),(995,3481929),(996,3514697),(998,995342801011449909),(999,120958628175924),(1000,14610298737421724516418),(1001,136904097407126),(1003,594280740282951134638903648413),(1005,131951194325124),(1006,1135030266031128732),(1007,29319845718415974894657558),(1011,80273342496854),(1012,8301967182756440096913),(1013,8560027896621925318728),(1015,9298280541413594202313),(1020,3514721),(1023,3416421),(1024,4464621028124498665492),(1025,9150589484786903531640),(1026,981897982155931678),(1027,277331515939669825596911108140),(1029,14905446628855839596585),(1032,96718677764131256136867865),(1033,1080987619117236381),(1034,8892344075503711543453),(1036,87421308928086),(1037,3481969),(1038,657604719426961424),(1039,8080529676185585819798),(1041,864776898751414333),(1044,37783396443433098956480537),(1045,16107118704),(1049,8523265057948509159574),(1050,11342487604),(1052,229256563884092),(1053,139104395993250),(1058,1139534414273069190),(1060,725163654659670032),(1062,14020556928094455693349),(1063,623994323761588610808068882505),(1064,18777455026484348793042802607000789000),(1066,107598382910851808959569961),(1070,1139537714083274914),(1072,517249969057446105599272303691146228449284),(1078,1950163646374445088),(1080,8855265908432468910226),(1081,99139185689483229163495449),(1083,548888),(1084,1387164214594281513),(1090,136899398729752),(1091,89464348029149190027550728),(1096,127558852845743),(1098,136352931709028),(1099,1085469776657268881),(1101,139104328851662),(1102,7416419867933875036246),(1109,14698397855),(1111,279800745413419528413704822792),(1114,711649014467035166),(1120,10671595667),(1124,1085491220153835665),(1125,34155881083301065054822429),(1126,933479333619507373622207782929),(1127,69219342092158518741434525),(1128,136901949448244),(1129,1711436585126076507),(1130,37783101282034713646080029),(1131,1026930674324283433),(1132,1013422626637562001),(1133,72542818049827886584610948),(1134,132506655138011),(1136,123709957972169),(1137,111225787599526599590420497),(1139,1085495069048840354),(1140,8052809881137044388154088483897365),(1142,5111763974927156791759565879345288),(1144,4612194975767178092576),(1146,127006546526383),(1147,15101288641),(1148,4612122911576070422557),(1150,983009018693486852242999001106),(1152,10268639318),(1154,8855450586253760897169),(1155,125357748543620),(1157,15100780691),(1158,871608923411475771952847912968),(1159,39881383678052764526946196796031959173),(1162,257520848090864494397089906696),(1163,29319845655362830996938769),(1164,1878056573977665577),(1165,16711688278),(1166,8523251542751781896334),(1167,12987070831176628543513),(1168,1017928976185000098),(1171,881519697280694527320983674912),(1172,12986944724889437282336),(1173,60147638608557099930869782),(1174,123615100264526885496700934),(1175,123708816728209),(1176,1117012568181407864),(1179,136905371598920),(1182,8560325188625573658757),(1183,99135754491495030840434713),(1184,139101711081605),(1188,1878060425221546020),(1190,279796514173050877211459133460),(1192,4612122911575734722577),(1193,1116976830361927800),(1195,123710025072775),(1197,16980345005),(1199,1116972980930379896),(1200,16710811712),(1201,13577884560991651110985),(1215,139104328909019),(1221,15089828501747556081668),(1224,9224304386441984860310),(1226,7637807818416556523665),(1227,89464347812963213304201221),(1230,2056388),(1232,1711436585125765173),(1236,120960373629133),(1237,10330505473188882989061),(1239,4464580475937247068192),(1245,626473226892776309469433274421),(1246,4464440851152645595156),(1247,1884281),(1248,779213455983091866),(1249,1085494518890438832),(1250,28412966809682178847457288),(1251,3579060201952221798408),(1254,3383639),(1255,3416445),(1256,37783101264009320020279328),(1258,37782916796576830470152224),(1259,4612140935322375135264),(1260,131401304367238),(1261,1071984270166614182),(1262,15973728467),(1263,1802459),(1264,66498963579883554308505740),(1265,2056412),(1266,16980476124),(1267,14094508165),(1268,16845971589),(1270,1261025489527685125),(1271,119858781192347),(1272,12618009843414641926169),(1273,7121159369465303056526),(1274,8855450571411964575901),(1275,16980345020),(1276,3121473),(1277,62569327638966539927036037),(1278,16980385985),(1279,3468379739159299039239),(1280,455615736268187773978060488756),(1281,137455128600766),(1282,101166211129494),(1283,101167016435862),(1284,2892097),(1285,279803768797938281253037219872),(1286,240188780329896536974230421536),(1287,8301958159064443887749),(1288,8052809881137044388154088483864581),(1289,4464621025928227135520),(1291,10330568516987066195975),(1293,84628017435291377369079833),(1294,905324690440110213),(1295,68010194853064910488985750),(1297,869295894964723865),(1298,139104328909025),(1299,8892393618949245837488),(1300,1139548159778988084),(1301,279803768797938268057018507284),(1302,111225344864155832655675433),(1303,1265580219130355732),(1304,16980263069),(1305,12617973812),(1307,2039860),(1308,10330505479785952755729),(1309,3416373),(1310,136901949571124),(1311,13758963869),(1313,12819202210),(1314,2398346974700163596320),(1315,14765555891),(1317,8782540869556344792471200375939080),(1318,1013396238090027144),(1319,16980385980),(1320,123709018071193),(1322,12349366422),(1324,72846340961476933524832328),(1325,136901144289415),(1326,563003283292266521),(1327,4612122919274396745760),(1328,563000535318700068),(1329,37782658519624205663019028),(1330,1720525),(1333,67101729398243836627697809),(1334,208922041360444),(1335,9150490359409638965264),(1336,2629929),(1337,32071479521656860587655894855100539020),(1339,711652310518341665),(1340,3449161),(1341,5030552625516973389041000359534712),(1342,257520848017045989606123896840),(1343,257520848090832965900962103304),(1345,8892380095504369377414),(1346,136354810478644),(1347,1139514621251829812),(1348,279807093712985176152765308945),(1349,13614165527149926465572),(1350,229256563753020),(1351,4612122919274464018492),(1352,4612122918174146920480),(1353,262470492037476336092465086468),(1354,11990861078954968186946),(1355,16711450676),(1356,122105418783588687511167017),(1357,101167015632948),(1359,137454121795771),(1360,89464348029142593159110694),(1361,257515709381291294091886362632),(1362,61964864567030738534408327),(1363,37782916796576829731733536),(1364,36573843402976072084668436),(1365,8892199939422029086877),(1366,29319919527907518889558048),(1367,12987016787981905764384),(1368,72846562326915467196104877),(1369,4612122919274463854624),(1370,1085498367650955437),(1371,16980238529),(1372,138000387637410),(1373,4612172442925433061408),(1374,4612172442924828983328),(1375,1441249191900184608),(1376,1794207),(1377,96718677692073663508422681),(1378,851275997957562420),(1379,7121271971551219277981),(1380,12987016787982039638033),(1381,74962293160180313788874872),(1382,10330613552982870114321),(1383,828760199515095190),(1386,99136086609449551411879944),(1387,99136086609449551411879961),(1388,544751954487240799467821211788),(1389,257520848017045989605989679112),(1390,544997683828957251),(1391,3579060206902842753046),(1392,132506252337312),(1393,869298643609600052),(1394,12953239604),(1395,67797767502730360792979213779187810336),(1396,3023201),(1397,279807093712985204193264795680),(1398,14698143901),(1399,10671562804),(1401,1843419),(1402,101167016550452),(1404,76169411045734638318485556),(1405,257515709381291294091886379016),(1407,111225787599531549271654441),(1408,19647332181191590783664148),(1409,3209972179399069605907),(1410,1139514621922918452),(1411,309519165960660268822827343897),(1412,864776896871931929),(1413,6789203555527171481652),(1414,2433305),(1415,6937173413731375992848760355668055),(1417,6789203547829985910836),(1418,130856582103199),(1419,2629913),(1421,19647332181193240051105812),(1422,16980492478),(1424,139104395567156),(1425,137453852942447),(1426,1044961022799282309),(1427,279794096136858633875023380488),(1429,10330505466592283009046),(1431,137454927200415),(1433,89464237222577360865640456),(1434,8117414157133750182035),(1435,2213847997219260776468),(1436,29319919505397767626555414),(1438,564557483995452875874678030388),(1439,15369732229),(1440,89464237222577360865640473),(1441,16779067539),(1442,7674638256168252801037),(1443,623994324093756124719844925493),(1444,235299515310100),(1445,1605725),(1446,39881383643390443131807643919503704200),(1447,16913465468),(1448,96718234826099057001496593),(1449,828750302635163671),(1450,16712007833),(1451,4868332964281059952614886513688712),(1452,1085491220020060320),(1453,11806353092076122742801),(1454,15101100189),(1455,68916188137911692437930036),(1456,139104932987100),(1458,13614165527149926465544),(1462,279796513545776008663348224020),(1463,89464347903039054343880729),(1464,89464679944432381115809817),(1465,89620802109591),(1467,7121289990347775279249),(1468,99136086640974748803276808),(1469,932341340871843994),(1471,1044962122512515238),(1472,86871620378757),(1474,11806479192864682352657),(1475,1040455772629418055),(1477,1067459227310989472),(1478,869298643609600157),(1479,137454054523039),(1480,6789203507691837923351),(1482,1445714860993978404),(1483,76473450421188897732288564),(1484,702645657999228956),(1485,1139533316103979094),(1487,6789185535631103860788),(1489,132506050724002),(1490,123708817088672),(1491,702645111263600673),(1495,905324690909896837),(1496,1711436585461653564),(1497,104465953792135),(1499,14093983877),(1500,14765072517),(1501,7121271963854436540561),(1502,257506036793989633953746829320),(1504,75564874335441879278280861),(1506,106115221569702),(1507,8117414171977224282269),(1509,1071983718196297894),(1510,99139185693982980500168729),(1511,1000352269977598010409617891360),(1512,1085491218744598681),(1513,842274296932122786),(1514,138555176222816),(1516,1130533264211607716),(1517,75868876875959185482023074),(1518,19647332235236435579551764),(1519,1135012671898640540),(1520,1711436584253612092),(1521,131403989008559),(1523,137451705065567),(1524,72845898136035275568423052),(1525,1445724207446794300),(1526,8191183127276483240086),(1527,1391669466240679972),(1528,7121244947754700259380),(1529,8117414159882596360325),(1531,11007107124),(1532,99136086609449551411879953),(1533,72845898136035275568423069),(1534,309519165702428384634585186336),(1535,138546787024920),(1536,16980386011),(1537,1139516821281816738),(1538,106114013405334),(1540,132506655170758),(1541,15100797085),(1542,136899936379033),(1543,10268885044),(1544,1121506268646277172),(1545,16779034687),(1546,2150158270771006118226982751887364),(1547,12987070831176427577376),(1549,125355601207437),(1550,70125113858433385780805764),(1551,936859236700397701),(1553,132506252443855),(1554,1139542662422733010),(1555,139104060407996),(1556,15436030038),(1557,1878069771674361916),(1558,1661896989560578108),(1560,30527775292244086824968224),(1561,132506655146153),(1562,139104060145821),(1563,626473226892253885865344344117),(1564,8117414157133615865989),(1565,106389641527147772022104089),(1568,37783101282017120587423776),(1569,99136086640987943144554504),(1570,16980361406),(1571,711647910324084761),(1572,869296994543485073),(1573,123314603042287727034376258),(1574,1139540462862303411),(1575,16980361375),(1576,111225344864159682825822285),(1577,923328092960784517),(1578,12986944727639021322271),(1579,7647087448024468304248801189298224),(1580,3023129),(1581,9150454357554480742416),(1583,1117018059497611305),(1584,10330613552982870097937),(1585,1004414879975858240),(1586,208924121587772),(1587,2271892346101135253292025345753104),(1590,864777999537676313),(1591,1085489568940310580),(1593,62871559003799854209179781),(1594,16779034817),(1596,12987070831176427241489),(1597,12987016787981905797152),(1598,16980361409),(1599,1013429776952729733),(1600,89464237222577361335427080),(1602,119860593524822),(1603,1130534913613070498),(1604,11806479219254303629329),(1605,49183545378064469805294304435057606662),(1606,12987016787982040137801),(1607,132506655113406),(1609,99135754491495030974652441),(1610,262470492037476336092465086485),(1613,108312969494662),(1614,15101288638),(1615,11806479192865621934111),(1616,10920940888539839766533),(1617,127008962584740),(1618,89464348029139843910148101),(1619,4464580457792821968916),(1621,15235514564),(1622,1085495069048881318),(1623,1878058225996693540),(1624,1337626270712234020),(1625,4464580475937112850464),(1626,11806208967541325561887),(1627,139104395993295),(1628,139104395690157),(1630,72845418376549429549342860),(1631,257515709381282286892631638024),(1632,16846127300),(1634,240188780329932554224498057238),(1635,132506655113375),(1636,9150670547930928717944),(1637,136354877866071),(1639,16644882519),(1640,2398315440155648008200),(1641,4612122919272316141597),(1643,1026940575902449864),(1645,2109551357672841624852033526038545),(1647,29319919527907518755242016),(1648,250085952787394322802864758806),(1649,257506036793998641153001570312),(1650,111225787599528250737033264),(1651,1126009871361622150),(1652,11806353092076256960529),(1653,12987070831177568362525),(1656,34155733495824480477560849),(1657,36574175444402937182822425),(1658,36557684857128993526488914619855372424),(1661,1085491218744877213),(1662,4503172830366779974592985813885070),(1663,15101173893),(1664,8117490733720645378193),(1665,16980517069),(1668,119687825583426245512011807),(1669,15436030054),(1670,13134644787616005333065),(1673,7674638256168252850309),(1674,10330568530181138620424),(1675,12986944721041146249247),(1676,15301812324),(1678,132506655170695),(1679,122608969900183),(1680,981886983952621719),(1681,4464580493531446640672),(1684,70126147164342885387837594),(1685,139103724388509),(1686,1139548160853319900),(1688,544750442702763470776028938353),(1689,500914421643819640010504582637496452988972),(1690,1085494516742758562),(1691,14056855885013754445856),(1692,101167016386695),(1694,828750302635237509),(1695,111225344855152483302383633),(1696,7785431311701242953865),(1702,9335178527112722612397),(1703,12986944724889504325663),(1704,1085497268072390820),(1707,2535581005434293326926522182180889),(1709,309519165702428384634584989728),(1711,104465953898535),(1712,8191223664621066117277),(1713,120959769034865),(1714,16980123805),(1718,8892393620598513279152),(1719,4612194980714980483092),(1720,1085491220154228896),(1721,4612194980714980483113),(1723,3578961113414436593686),(1724,132506050871471),(1725,1085491220154384585),(1726,14765596805),(1728,1044962122311262409),(1729,137455128600798),(1733,132506252337342),(1735,66525352976425),(1739,130856984756383),(1741,132505044238495),(1742,1139548160517439645),(1743,2213847997219529236502),(1745,7637744768020833730696),(1748,16712081609),(1749,547227834528895546174341185669),(1750,16980385951),(1753,15369773261),(1755,1080994217999245484),(1756,9335137996365948010660),(1758,10330505459994743455761),(1759,1387144422915022873),(1761,1080990367828746281),(1763,15101214877),(1764,1013431975908999325),(1765,1013430876397371551),(1766,15369732297),(1768,8892362091551219982469),(1771,8302025738900263403679),(1772,1013430877135978650),(1774,76472675441733133778788497),(1775,16980254925),(1776,1013431975909269657),(1778,111225344864159680946511889),(1779,37783101264017566357487648),(1781,2695489),(1782,7464206540028564911541265600159783),(1784,72845344589573134576918664),(1785,9150634525732254580777),(1787,11806353092076257116189),(1788,12986944727638753157151),(1790,8892375602350102446216),(1791,1013416031379726472),(1793,9187564042126802657476),(1794,732891939054826197901163962393),(1795,36573843402994766131363857),(1796,139104396026076),(1798,2039961),(1799,139104395993248),(1800,16980476129),(1802,16711688345),(1803,544991084275998761),(1806,97867676246166),(1807,116009618104470),(1809,1585320401457225760),(1811,126454306889756),(1813,123160269267102),(1814,34155733401252737667211269),(1815,136349643104280),(1816,206716307120201),(1819,139104194232482),(1820,139103120883874),(1823,12986944728737324982289),(1825,619042563678369192688057835670),(1826,563003286044024861),(1827,36573585040478146920652820),(1828,279805884528888644087987830792),(1831,11806208975238309601309),(1832,127005942497455),(1834,8560302670631463428232),(1835,1387212595857367081),(1837,139104396042430),(1838,61151627840759837748313717404443615249),(1839,12986944727637813633041),(1840,76171219011327288455594156),(1842,8560329705973391605894),(1843,1139547058120130680),(1844,12986944727638752878617),(1845,96718677764131257546350633),(1846,15436316700),(1847,8892344059557907243161),(1850,16980492481),(1851,101166211129497),(1852,2040001),(1853,138553901154391),(1854,4612122919272316133405),(1855,1085491220019667089),(1856,16779059359),(1857,1126026915335233695),(1858,136354475016279),(1859,16644833376),(1860,15033376864),(1861,86441664369572614550757395),(1863,8781695141205238923414),(1866,1139543212379611298),(1869,111225344864159682557190192),(1870,1008926177124515936),(1871,1139547061341380728),(1874,123707407458457),(1875,1387177408263987241),(1877,119687567288493311217205314),(1879,1126030763625906338),(1882,1679539),(1885,30527775260712291088408584),(1886,132506655137951),(1887,8449347462419258081413),(1889,3568289390562598732611920067987327424508715033),(1890,11806353092076257017881),(1891,116011228922022),(1892,89464347903039054343864345),(1893,137452846440607),(1894,11806208974137992618001),(1895,16712081637),(1896,1387177409069359124),(1897,9150485859658302169097),(1898,89464680084040120937947153),(1899,139103120662687),(1900,279805582297411222430007156758),(1902,206716306792489),(1904,93091014645392451370721300),(1905,1008859096579031064),(1910,32040297616812779986280454),(1911,623994323909329235075456016580),(1912,106114818711702),(1913,1044962122311213191),(1914,139101174235289),(1916,1085494517279801510),(1918,139103389237435),(1919,1035908187637710935),(1920,8892344074403931463833),(1921,106113610752150),(1923,801735302813237312),(1925,1387177408666705956),(1926,14610298723676822274079),(1927,2150158270771006118245676664365097),(1932,121509860581509),(1933,132505044263071),(1935,828750303037956232),(1936,7464832940408710983637451789680681),(1941,111225344855152482161532969),(1945,9334921797191058317457),(1946,1085494517078237350),(1948,279805582297442755326731616278),(1949,122058140016793),(1951,53199193144132843315757192),(1952,126454038454296),(1953,1013430876397641881),(1955,5132068672287477190466749028606097),(1956,14899724399),(1957,5608458752490387791896),(1958,10330320810210796642311),(1962,105014904504479),(1963,137454390141062),(1966,1337624618693206057),(1967,279807093676109723846278717476),(1968,1441256895997812768),(1975,549697972062271710891632468118),(1976,1116980128896811128),(1977,123708883902597),(1980,89466598545441380863647761),(1981,105016045478050),(1982,9334957813893248032921),(1984,9150301217023463555192),(1985,9150598490336890331256),(1986,9150598493086474805368),(1987,1085491220019617937),(1988,126456722808896),(1989,1117015316825890936),(1991,2535581005434108737882547497992209),(1992,58337681405931764137042065),(1995,3023169),(1996,500944830249556484759200505876703185543176),(1998,132506252320928),(2000,15975272216736261414920),(2003,8560226109437798195345),(2005,4464621008333759127584),(2007,1117016417612955768),(2008,981896882443313287),(2011,7342632901535245418628),(2012,58337681351883070110957725),(2013,12987016787981905371153),(2014,2150098845719631791801134525636612),(2015,34154847921514998585786385),(2016,1085491220020043936),(2017,9150233644879191466009),(2018,8892375591354986004653),(2019,8302034753246746378385),(2020,10330568530181138620436),(2022,986376289995956364),(2024,111225344864159682556985361),(2025,11806425149670294814737),(2026,11806425167262682431505),(2028,62569327548896197049720968),(2029,4169401061503622692881),(2030,10330505479785952739345),(2031,10330415394599735599109),(2032,1139534412461129885),(2036,279807698323500492044639010848),(2037,99135754568056224505733137),(2039,1139536612759691426),(2040,16980238526),(2043,1080995317645164711),(2045,1139543212782575778),(2046,8117396143834349502596),(2048,9150666049822886010953),(2049,9150490368207477612664),(2051,74959267587870612826202232),(2052,8781695141206782714022),(2054,9150611947249232846885),(2055,1085495618804056136),(2057,5030582337589516297595698359279736),(2058,1139543209560785053),(2059,1139547058858090616),(2060,8264843959344669401113),(2061,136904633532440),(2064,15089733919008555704326),(2067,1044949476249731207),(2069,1040435979473903751),(2070,1085487370991116421),(2071,136904633532480),(2072,126458870366295),(2074,111229919670200760267186217),(2076,36573843402994766265679903),(2077,75566719199019674828529817),(2078,71334740861516989099909265),(2084,74959046177398833338679416),(2085,138001461330070),(2086,76473450421188897732288669),(2088,15089945617330784911409),(2090,136355548889175),(2093,106389051217816168939388937),(2096,12986944727638283509791),(2099,89464975092337560468619289),(2103,1697925783357923348),(2108,1135030266232430748),(2110,1085494519158915272),(2111,123708548309137),(2112,6653437518339196800118881595760708),(2114,72845455346594921403482248),(2115,12986944720490987782175),(2116,37783101322569309785497660),(2117,1071978769857052838),(2118,702645110525304853),(2120,16644243480),(2124,14647012049144898576388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec1fc8a3d1d0d 0xa40d081bb01b6 0xa3e818897681b7 0xb2e18e8ac50439) (w 0x20743ed85771cfd 0x2054455800c8627 0x171a275c5a11b16 0x94600682511352)) (q (w 0x1b5412886ad0595 0x2c2d08b8f1b2e 0x6542d084eb0fae 0x49409183130636) (w 0x6dc0dd80db051e 0x3f1a128c3f90052 0x23646ec88050b3a 0x2e0445a80ef01e2))) (q (q (w 0x1252026c8ad009a 0x1341aa8b0b046a 0x22b41fe831b0aee 0x36c1478251188e) (w 0xa409481bb0342 0xa40d68e6d032a 0x6b413088a88053 0xec84880290076)) (q (w 0x1a543d2404d8052 0x1e0c40d84771f32 0x1c45d88843107e 0x2c433289730caa) (w 0xbac371824f1336 0x197c212803b0196 0x36e1fc85a1198e 0x15dc15a8cc11d05)))) (q (q (q (w 0x1c3404f8c7f0ada 0x7cc2d0886301e3 0xfe432f80db049f 0x36e1fe85a1198e) (w 0x7cc2d080f110cd 0x93c62f80da84a3 0x94421280cb0076 0x168466383f90cbe)) (q (w 0x216206dc3fd1b5a 0x42440db80db01e2 0x197c0f987db009a 0xfe48158123198e) (w 0xff418d811f0b42 0x36e014803b032a 0xec0d083851189 0xec84880db0052))) (q (q (w 0x21c45cf40f18052 0x7cc07883571ca2 0x3c601481950636 0x1d3c690827f0751) (w 0x2e7c5628c1b02de 0xc6c1ab86f71ca2 0x146c5f4416f8196 0x255c0ba857b015e)) (q (w 0xfc438e83c11a42 0x17fc5e586d31486 0x2dcc093805300aa 0x3c434e88dd02de) (w 0x14e06d8029032a 0x3cd40fd88351f6d 0x8f41aa831b1866 0x2bc0f98b0a815f))))) (q (q (q (q (w 0xc6c02983551ca2 0x270419f40538052 0xd0c1fb8a43158a 0x31b47a5886a815f) (w 0x16642ce801711b2 0x2cf456286a90e46 0x46c0778509015e 0xff418d8053002a)) (q (w 0x36c01480cb032a 0x6b40cd886a80a7 0x2bc1078868815f 0x6540cd8554815f) (w 0x3be06d8053015e 0x22d40d88d3d1095 0x3c605781951732 0x46c07886f701dd))) (q (q (w 0x14c0578357052e 0x14e06d80290636 0x29dc45d81a110fd 0xec0dd8e8681b7) (w 0xec848802900a6 0x394458540ef8052 0xc6c07783570dee 0x6a444740ef8052)) (q (w 0x66c45040f1836a 0x4a457780f11dc6 0x21fa078c0ef00a6 0x3bc0788ba72032) (w 0x8743ed405380a6 0x63c7b78ac502a2 0x38742d081f7198e 0xc6c1fc902b07ea)))) (q (q (q (w 0x30e40ab88b481df 0x5cc0bb80a50516 0x9141218ac50aee 0x311c18d8493115a) (w 0x65402980ef115a 0xec84880290342 0x1112077c04d0052 0x6f442389950d26)) (q (w 0x36c0ca881f10fe 0x26542858e9c81e3 0x3c40db81bb10b6 0x387440f81f7158a) (w 0x3bc06d83f907ea 0x14c0ca831b009a 0xa60298c0f0052 0x13646281a11115))) (q (q (w 0x14e45481ad1115 0x22e437182991189 0x1aca06dc8ad118e 0x251a077c9bd01fa) (w 0x7446e540f19b1e 0x5be5f08a5e82af 0x5d63f3803b1dfd 0x98a0f9c6470849)) (q (w 0x136440141f78a42 0x83e1ab824083f7 0x4ea10ec1c11549 0x1864702413b827a) (w 0x90611087ee827b 0xef2127c31b17e1 0x196434d425186ca 0xa5e32b880684c7)))))) (q (q (q (q (q (w 0x33a02bc60900ad 0xe6c54d40cf800e 0xb2e2108a92856b 0x34c2189c4211929) (w 0x27c6d543438382 0xef60e18cfc86cb 0x2412210c58d1229 0xe6c39d444583b6)) (q (w 0xbe004802e88ef 0x33d2249c55b13a9 0x74c2404495839a 0x136628286508903) (w 0x29ca275c66b0ba5 0xec11f45098382 0x155652a8ace847f 0x10921bac3750849))) (q (q (w 0xc0421242ff85fe 0xc0e18184248603 0x1092109c2130849 0xbcc21242118422) (w 0xc2e185842485e7 0x1092186c30d0849 0x1924212456d8c7e 0x174e31d84248af7)) (q (w 0x10922f1c6290849 0x18d421246298c5e 0xd8e1b184248c5f 0x10921b8c3710849) (w 0xc3c212435b86b6 0xbde17b8424861f 0x109217ac2f50849 0x234212425f84be)))) (q (q (q (w 0x2460488424811b 0x1092049c0930849 0x20c2124087810e 0x1de03b84248107) (w 0x109203fc07f0849 0xd842124217842e 0xd561aa842486c3 0x109211ac2350849)) (q (w 0x8f421242398472 0x85610a8424847b 0x109210dc21b0849 0x8ec212408b8116) (w 0x99e13384248477 0x1092137c26f0849 0x924123426b84d6 0x89e1248226848f))) (q (q (w 0x8a2112c2490449 0x92418a42298492 0x10961248652862b 0x193231ac2490c9d) (w 0x92404a463b8492 0x25e1248096812b 0x1ad2124c24906ed 0x156c62a43778d62)) (q (w 0x17a415482248c7f 0xc3413745e98bca 0x19261ba86f08c8f 0x24ca2fdc23d0bf5) (w 0xfaa326c93900a2 0xd5c19c464f86de 0x109c2fb46518636 0x10ac3ed869d0dea))))) (q (q (q (q (w 0x3c2c01f8860884f 0x8145a0813d1902 0xd6c1a7442b80e2 0x18a421345f7847a) (w 0x5d40fc44278fb6 0x60c09341758fce 0x273c5f086ca83f3 0x1fe42dc84cb104e)) (q (w 0x6ec65944cb905e 0x7600e83308ca7 0x191a32ac67b1aa1 0xc3c0f6464786b6) (w 0x37f40a48f19023e 0xd846be8a1d04de 0xf82323c647087a 0xd6c13683490426))) (q (q (w 0xc0404180e68caf 0x8ec0ba46598142 0xfec35487228cbf 0x220c70a893a8d27) (w 0xbdc145469b8076 0x13fc81a42f78606 0x1ab64c789b5184e 0x24f235ac4f30d85)) (q (w 0xd6c5e24007800e 0x3b4c5bc46c3847a 0x91a365c97310ca 0x198c03946f5817e) (w 0x17b634b85ec8def 0x116073804501c5 0x38e3918c870e41 0x1314153802d0449)))) (q (q (q (w 0x146c33c84c58bd6 0x1c360438dfe8e17 0x1d3e0a48bb302e9 0x1cb427b84f10fa1) (w 0x14ec216806308ea 0x26ac038813501f2 0x86010820c80c7 0x35f2106c21304cd)) (q (w 0x46c0ba47519e32 0xd7455547718242 0x15b62b686488f33 0x11bc234842d1099) (w 0x19260378a790efa 0x14ea3dbc03b2061 0x179a3eac5810882 0x179e29a8b470db2))) (q (q (w 0x5d2082c0fb0209 0x1f5e36e853114b6 0x2be45ef82470691 0xd5c18d86511a72) (w 0x8ec60247ed8432 0x86c59247ef8242 0x31023fdc5e30b9a 0x20161d08803835a)) (q (w 0x2565db86850129 0x8ac14583210cad 0x9bc13682ff05e6 0xcfa32bc62f047a) (w 0x15ec3784685842e 0x17a2403c3630af7 0x12dc13745e98db2 0xa2a25bc34f069a))))))) (q (q (q (q (q (q (w 0x290c190834f046a 0xc8c32f480d959e 0x3a1232fca07140a 0x18a4137481d8f6e) (w 0xaf4550481f847a 0x33a41ac2db15fe 0xc8c77840cf8142 0xbfc043820c907f)) (q (w 0x1b74191892102ea 0x1b0c3f7823d0db6 0x103c1a1420d86de 0x3c2c496848a86df) (w 0x10d2335c66d0cd6 0x18bc67348478f72 0x1b5c36d825b0bf2 0x8f413d82850d52))) (q (q (w 0xf9c10686c30fde 0x1fbe08d883e841b 0x20fe11e85e316fd 0xd5c18d82b50f41) (w 0x12dc136484d8052 0x10ec2f4853284db 0x8d412744b78c7a 0x3382127c3b515c6)) (q (w 0xfb464743b5845a 0x4c00b81748bd3 0xc4112400d801a 0x19ec18186d08027) (w 0x2ad45ed40178ba6 0x174e34e872f044b 0x1bec35482ff0515 0x18f639087230836)))) (q (q (q (w 0x1d3a1dfc1e5077d 0xf9c0f1870d0fde 0x33fc15046d186b6 0x78c3f7860b0e9e) (w 0x1c3647b83e706ba 0x1cbe3508c9d0541 0xf9c3978eb50d85 0x1b3c26e8df290b7)) (q (w 0x3ee226ec50f0d46 0x16642e346cf83ba 0x143c00648618ad2 0x146c34086cc90c7) (w 0x2c008817490cf 0x15cc220870a8017 0x5400540118da6 0x143c2b4800c8017))) (q (q (w 0x78c6f08f9d0b8a 0x1bd606186f4802b 0x167e0fa859f0019 0x7de2e2856903ed) (w 0x171647b860b0541 0x320fbc1f70b91 0x2e940fb859d0b32 0x1ec04381748b33)) (q (w 0xa8c154827080f7 0x182e191807a8547 0x2f3a385c11b043d 0x25b2435cfbd0e66) (w 0x20744bb486f92c6 0x21c6828848a903b 0x13bc83048939d86 0x29c06082a0915b))))) (q (q (q (q (w 0xa82022c04501ca 0x116022851d0a22 0x30617380691f79 0x3208ec11d13b1) (w 0x32150cd8b1156 0xbcc23648b1818a 0x11b620a82d705fe 0x345a45ac35b13e9)) (q (w 0xbbc7e848d989e6 0x15262a4817c91bf 0x75c04983610291 0x12844ca800c91cb) (w 0x1bcc51444a1838e 0x15760da855c91d7 0x23be1a38f7b04cd 0x223646381a31119))) (q (q (w 0x207a463c30b1f21 0x46c1f8807b05ee 0x276c1b08e8f0692 0xbde34e8629047a) (w 0xea433e830310cd 0x8f42fc86d30e3a 0x17ea1d4c6290d3a 0x24822fdc6c30db6)) (q (w 0x23d476386db0256 0xf9c1ad823d0d86 0x17ec02a8e64903f 0xd6c11e83e7069e) (w 0x109a2fdc6c30db6 0x39a03fc07f0116 0x22e0e080a50602 0x151c2c8856110e1)))) (q (q (q (w 0x284c6918cb307ae 0x6a427f861b2072 0x109e2c78ac8814b 0x3994025805504d9) (w 0x8f42e685e316fe 0x23ce278848a8097 0xcb41978bb10041 0xa4c3a68f0d0ede)) (q (w 0x1ecc30d839b0342 0x209c4e788310f3a 0xbd416a40219c62 0x1aa411c83fb0186) (w 0x26bc54c874c85ab 0x1dbe2c38e4287f7 0x23d673a8ff71809 0x91a47dc1171269))) (q (q (w 0x74c68048ff859a 0x24161908f069207 0x1ccc1348f0d07f5 0x19c3d9879d0e5a) (w 0x41c418810b021e 0xfee0d186e9194e 0xcf2341c68313c9 0x25c163490997e6)) (q (w 0x38e1f380e2812f 0x3e4525805f0e59 0x1ecc76283fb1e1a 0x20c43b081bb1fbe) (w 0xb1e32983970dd2 0x1f42488cc170d1d 0x3e4396873715ce 0x3f7c09b8ca700be)))))) (q (q (q (q (q (w 0x18fc46c88310ec2 0x1874374882f0ff2 0x244e2b08c7a8e6f 0x236431f8c150e6d) (w 0x244c41887611fbe 0x1874374882f0ff2 0x162433347378346 0x126c7768423072a)) (q (w 0x108e229845109fe 0x40ec825804f11fd 0x1712027c11f0326 0x8922e2c1dd125e) (w 0x1a7450189c30c5a 0xe5438242258a42 0x245633d8a2691ff 0x76c2e4892f0cf9))) (q (q (w 0x128608f84a08b93 0x1c62347c3d70d1d 0x15d400688671ef6 0x32dc72d8ffb1c6e) (w 0x305238cc8dd0d3a 0x1d845959087182e 0x1fe40d1863f1062 0x20c40388689105e)) (q (w 0x130c39146898346 0x1f6a1ffc3d507fe 0x224a03bc0770106 0x42c43544c3993e) (w 0x1e743d98269194e 0x1a4134c6e91062 0x1d846538139021e 0x32034c6e91062)))) (q (q (q (w 0x158c265456f8ade 0x20bc3fc83a119d6 0x21ae216899c8997 0x4dc48980f900c1) (w 0x68c554863f11b2 0x1d844d5882f0ff2 0x3afa030c6e91062 0x6d426548938436)) (q (w 0x9d65d882748997 0x20bc3fc87a71a45 0x1eac55f47a78dd2 0x249626a85969247) (w 0x3e4087842b08e1 0x1d844de8fdf026e 0x273c418879d0f06 0x1ba441787c9104e))) (q (q (w 0x3f7c359447180e2 0x10241ec874a925b 0x122c3cf880b1966 0x188431f8c9f210e) (w 0x1fe460b88310f66 0x522497cedd105e 0x40484c493d811a 0x1e4c1788fdd1472)) (q (w 0x102c1498f0d0e62 0xf643d98761139e 0x1ba43a68831104e 0x21e2178c1a10736) (w 0x32b23c9c20517de 0x22c40724945847a 0xc3c072c1c11be2 0x3f547cb88de9163))))) (q (q (q (q (w 0x29bc458886491bf 0x1a9c39148b19992 0x253e3ce8dbe928f 0x25ca4abc3d710e1) (w 0x26943208603112a 0x22565048ac28c07 0x4262474c8e917b9 0x1f44474810b1422)) (q (w 0x1ec43ad87f9210e 0x6ec1cd8ac30f5a 0x17b43dc84ea8217 0xb9c4388f0d089e) (w 0x1ecc53c881b0816 0xf5c3fe87f50fee 0x17b6844899a89d7 0xe6c08584eb0b6d))) (q (q (w 0x3b0a275c60709fe 0xf5c438866d0e7e 0x13ac085859107b2 0xd2a275c60709fe) (w 0x2c7aa828b0642 0x126c07c866a8cdb 0x4e436084d50082 0x1d6c40d8ad516de)) (q (w 0x1ebc51d8a790efa 0x1e8450587ab0f5a 0x187c17584ff164e 0x126e0dd80710736) (w 0x1d846628fdf1f79 0x1d543fe84ef0b22 0xf5c1ec81bb0d1e 0x7fc14344d58216)))) (q (q (q (w 0xa1e517813883ff 0xe3c3fb881b0d59 0x187c2d48a0b0b6e 0xa2a277c9b509fe) (w 0x1a4c1f983b31a9a 0x34fa335c00b0de6 0x74c3ff8865102e 0x174433184b910aa)) (q (w 0x179225cc9b50c26 0x34b43698db90026 0x2622009c6370cee 0x147400645d18bba) (w 0x27c0ba45118a22 0x1dc0ed8da3008a 0x39c053800c808b 0x1dc0ed8f83008a))) (q (q (w 0x4cc0608138808b 0x1eac3ac84050816 0x39e17a8f3e8183 0x1c7a17ac3a30665) (w 0xd2c1a786d71fee 0x113c22a86608667 0x9601284348697 0x101633c851f2079)) (q (w 0x30e404f80830929 0xcc2041c00b0386 0x9621a80250202 0x1d8424590210271) (w 0x29fc3e5810f0b22 0x187c0388ad715f6 0x22d2198c1a309fe 0x1e5c4cd444f8016)))))))) (q (q (q (q (q (q (q (w 0x67c31386be892b 0x177603882ed0a06 0x34ca007c00f13c1 0x15c400645e591a6) (w 0xe8c3c445718b02 0x32f44984627872a 0x16cc31c85b88cc3 0x1d844e787b10ffa)) (q (w 0x23f231cc7590ebe 0x18fc08587d102f6 0x18e42d98c17115a 0x17f44b9410b8376) (w 0x12ac42382e282f7 0x273c53c8d5b1d92 0x1fd41ca83290f06 0x2a4408087fd0fe6))) (q (q (w 0x26b40bd8aaf15b6 0x25cc30f84ff00e2 0x3142078ad882f7 0xb8e00583df01b2) (w 0xa2a1f0c00b07c1 0x2c1f4428b8016 0x17f60058ac687d3 0xeca33cc00b1571)) (q (w 0x2c56243b38016 0x1ee60058ae28d5b 0x1b1a40bc00b1719 0x2c52146c78016) (w 0x21560058c02908f 0x2c12438c00b150d 0x2c60e48ad8016 0x20ee005883a916b)))) (q (q (q (w 0x3122469c00b16ed 0x2c42248e98016 0x10a60058428908b 0x2c2a47ec00b18dd) (w 0x2c1ee49598016 0x258e0058d3487bb 0x2eea206c00b0819 0x2c6b0496f8016)) (q (w 0x26a60058e369333 0x3aba12dc00b04b5 0x2c5cb49ab8016 0xc76005831c935f) (w 0x3cca4d8c00b1fc1 0x2c74a49b38016 0x27260058a6a9383 0x3fba4e5c00b2029))) (q (q (w 0x2c42e49d38016 0x4c6005813090bb 0x7a24eac00b1a55 0x2c6ee41e98016) (w 0x27ae0058f7c93b3 0x3ff2419c00b1065 0x2c73749f58016 0xa660058298940b)) (q (w 0xfaa473c00b11cd 0x2c0ec43eb8016 0xf7e00583de83b3 0x38e2508c00b1a81) (w 0x2c7bd4a158016 0x28860058ba29433 0x225a490c00b1241 0x2c32248978016))))) (q (q (q (q (w 0xbee00582fa8c8b 0x1202284c00b0a11 0x2c1de44818016 0xdae005836a877b) (w 0x12fa12cc00b04b1 0x2c26b44bf8016 0x66005801889af 0x1c6a513c00b2099)) (q (w 0x2c343471b8016 0xfbe00583ee8d0f 0x83232ec00b0cb9 0x2c17b420d8016) (w 0x11b6005846c85ef 0x1b3a31ec00b0c79 0x2c32746cf8016 0x1e6600587988c9f))) (q (q (w 0x195a477c00b11dd 0x2c2e946578016 0x207e005881e8ba7 0x93a1dfc00b077d) (w 0x2c1d4424f8016 0x2036005880c8753 0x38a514c00b17a5 0x2c11240e38016)) (q (w 0x2e0058718844b 0x10621c3c9f9070d 0xca412943e987d2 0x70c17f83e88e33) (w 0x8bc5b243e98bfa 0x1e0202bc05705b6 0x34342f249f986e2 0xe8c3ff89cf1036)))) (q (q (q (w 0x2ff43f987f7072a 0x179633284ff155e 0x32377c3630ddd 0x24472a4a358ae6) (w 0xec8174a39885a 0xd1437a8192947b 0xbfc5e3828a868b 0xf941ad8817082a)) (q (w 0x233c01683828deb 0x1f6c5a384470bd6 0x290629f8134919f 0x39d42c386951fd1) (w 0x15644f2866318fa 0x13fc6b288a9035e 0x27964b989fd131e 0x27c4462835b1365))) (q (q (w 0x1fc47698071139a 0x13fc4f28aaf14fa 0x22a44c78451035e 0x35944fe89a50c06) (w 0x26d44c189b9075a 0x26ce44589731286 0x18f439186a9102d 0x1aa4845463d83ba)) (q (w 0xf9c11e835b0dea 0x14f464946f58386 0x187c24e875d0f8e 0x22a424588c50dea) (w 0x158c2d6858d0b1e 0x26b44ae84ff0ac2 0x15644da888b1306 0x1e8c361453d8b0e)))))) (q (q (q (q (q (w 0x40ac75a89308f47 0x2bb446087db075e 0x266c46285cd167e 0x22a43d18797025e) (w 0x222c4c184ff0ac6 0xf9c2ac8973136a 0x1e5c6d9899a93cb 0x290e4c7872f10b6)) (q (w 0xf9c4d989b513ca 0x6e433a49e59286 0x14cc4328ed3085a 0xd6c36e8601118e) (w 0xf9c4b986c30bf6 0x3dc41ef841a8a67 0x26d461c8343017e 0x10fa1efc1c307ce))) (q (q (w 0xf7c4328a890652 0x14cc30f812f118a 0x26d44c184ff0a7a 0xe3c2ac888b12e6) (w 0x10fe1d288a90dfe 0x133422684f10f89 0x1c430f82d70aca 0x113c0ee841b093e)) (q (w 0x22a421f898f0e5e 0x27941c783a50dfe 0x260c4d6895d07ce 0x222c4b98943136a) (w 0x330221fc9a51366 0x1cbc29681570962 0xca4764415787ce 0x1c43b08783026a)))) (q (q (q (w 0x1c7c37d8c5a889b 0x1aec36086950a06 0x2314088844d1042 0x187c20d82d702ae) (w 0x2794227838f0dfe 0x263c45481dd07ce 0x260c21f855b0abe 0x222c4b98943136a)) (q (w 0x10fe2ac89a51366 0x1caa296c5c510c9 0x1c44ff8137161a 0x5dc25e89308a7b) (w 0x3a0c39288170d4e 0x2bb41f6853b13c6 0x205c46344bd8386 0x17161f3835b05aa))) (q (q (w 0x17140388a4115ad 0x247c7dd88a910ca 0x1cec3ac87c30fe6 0x260c2c788c509fe) (w 0x1e5c223899a8b8b 0x26741d786c312be 0x1a9c39287a50dae 0x22a446084bd081e)) (q (w 0x163c46285c501fe 0x25cc4da8983131e 0x17162c383e71116 0x1e5c36a83071335) (w 0x23dc350885b18ea 0xf9c4d289b50b8a 0x1a9c20743078b0e 0x8f41ad86f52116))))) (q (q (q (q (w 0x251c20745c587ce 0x5ea1efc3e707be 0x17141ef88650372 0x260c4c7858f118a) (w 0xe3c2c3888b136a 0x22a42cd83a51152 0x26942c38307074a 0xc1e27f8a8e82f7)) (q (w 0x25cc4da8a43136a 0x2e1c36543df87ce 0x1b6c30088c7081e 0x1b0c2fd835b0a66) (w 0x25cc27f83e7047a 0x108c38c4533936a 0x2b5c2a184ab026a 0x206c29980710c3e))) (q (q (w 0x1d843c189cf14f2 0x1ff43f987f50fee 0x26b44c784ff0b5e 0x222c4b989b51306) (w 0xe9445483a3071e 0xddc296442387be 0x8243ae899b0efe 0x26d430f8071026a)) (q (w 0x3f0c29e420992e6 0x40407c83290a16 0x11343e588210412 0x55c16b88c50222) (w 0x15dc0ee841b0c3e 0x22a4211872f089e 0x5ec1ef838f074a 0x25cc4da898312ba)))) (q (q (q (w 0x5ee1f389a51116 0x250a104c35b0095 0x1b9421f89b302f6 0x3ad470e417b9306) (w 0x127462c8f2086ef 0x22a440785c518be 0x16b42d5878b0916 0x26b44ae85610ac6)) (q (w 0x26d44cd8665134a 0x23142c685890b0e 0x2d121efc9830b1e 0x5ac0e6830b0122) (w 0x1d843b28865093a 0x210c27685051896 0xe940d78369154e 0x260c4d6895d01fe))) (q (q (w 0x1dd4388836e8123 0x2a241c78865039b 0x171462f82050f2e 0x23141ef80911152) (w 0x222c2c385890b1e 0x11e44cd86651286 0xeb44dc89b502f6 0x195a048c983134a)) (q (w 0xd0a03fc35b00fe 0xe3c432836f8e22 0x317c10287971512 0x250c44588c100fe) (w 0x5ec23c899b0cca 0x158c4548559136a 0x260c4d283ad1372 0x1b0c191807e87bf))))))) (q (q (q (q (q (q (w 0x17c16d8bbc80ff 0x3fa2211c4570eaa 0x108e21184d309e6 0x1d0402f90211895) (w 0x68c21189c71672 0x15841ef88c50222 0x119c4d6895d0ab6 0x317c04886651116)) (q (w 0x1e5c1d18395040a 0x5ec23c807f1336 0xeb44dc89b51286 0x2312048c983134a) (w 0x1fcc4328e69039a 0x18cc4a48a891152 0x8143cb838f0122 0x266c332807f18be))) (q (q (w 0x5ec4a1888b08f2 0x260c4d283ad1372 0x2c40bd4091936a 0x260c3728091131e) (w 0x5ee4f187208123 0x161c2c788c507f2 0x122c8108b36839b 0x9e21efc9ff15be)) (q (w 0x102c15b82e704ea 0x1ecc3ce89cf1586 0x1ff43f98111021a 0x7344ff85b707be) (w 0x25742ac855b0936 0x274427f8983135a 0x379c0dd839b136a 0xe6c0dd89b512e6)))) (q (q (q (w 0x2444c183ad1372 0x299449841cd9116 0x1c8c39086a70daa 0x163c46283f915da) (w 0x28a13ac9830b0e 0x24c43ed8b470a32 0x23043ba87110382 0x1eac261442395da)) (q (w 0x10fe33281bb1072 0x13cc59c84d31fd1 0x10fe33281bb087e 0x2ce43fe803d1f41) (w 0x2af201ec1bb0b6e 0x122c810803d0d6e 0xe6c0dd8b370926 0x1ff43a18fa0889b))) (q (q (w 0x113427988d9007a 0x3e421188c5087e 0x26b44ae8b370202 0x124c6b98467134a) (w 0x6ec23c899b0cca 0x26e41cd84d910ca 0xf64da898307fa 0xf408884231189)) (q (w 0x22a413a84d910ca 0xff42ac85610ac6 0xeb44dc888b0736 0x7344da80911306) (w 0x230453d403d934a 0x22a46fc82d7118a 0x1ecc4a787f90816 0x1414421884110ca))))) (q (q (q (q (w 0xf4553870709da 0x73423c899b0cca 0x26941d689b90736 0x2440dd8983136a) (w 0x260a01ec3b11116 0xebc49841cd8cb6 0x15dc2e68db3119e 0xbbc022886484eb)) (q (w 0x2af4211c9b505ae 0x9d44cd8d730cca 0x22a446081c515da 0x9d221fcb3701fe) (w 0x263c0ca81cd07fa 0x14c57688c1007a 0x28c498444d8122 0x26ac4e486a71ee2))) (q (q (w 0x114180868d0cf2 0x11344cd8d7305aa 0x230457688650a22 0x222c02981b70aee) (w 0x7344dc8091136a 0x11601e898f0b42 0xff444589b5087e 0x26e41cd803d131e)) (q (w 0x367a21fc091039a 0x11dc060444d8736 0x178c2fc40c18736 0x22ba227c5cd047a) (w 0x854490445780e2 0x2244353823f05a6 0x12c2f1844f16fe 0x85611e85cd1b66)))) (q (q (q (w 0x1c1c2748fa11085 0x88a11fc5650fa2 0x10bc41c8cbf0f56 0x4004332823f09ee) (w 0x30407c82151336 0xf44c785930b2a 0x26b41fe804d089a 0x10fc462845712ba)) (q (w 0x7344dc839b12e6 0x260c44589b50122 0x2af46848aba8183 0x1cb410a899b0cca) (w 0x2cdc4ff810101f2 0x231402684570182 0x260c4d6895d087e 0x263c1fe888b136a))) (q (q (w 0x7344dc839b007a 0x3064b989a50122 0xbac1248d5f16d9 0x64c05f8463107e) (w 0x3efc43281cf0fd2 0xe6c1fe888b136a 0x25cc04881cd1372 0xf44c785a107f2)) (q (w 0x2bb413a4215808a 0x3fc45488c1038a 0x2441fe888b042a 0x8560e6803d131e) (w 0x2bb441c84230e51 0xc8c6b780ff1152 0x35cc332823d06a2 0xfe402282151336)))))) (q (q (q (q (q (w 0x3040848111118a 0x263c44589b51306 0x7344dc839b007a 0x263c05889a50122) (w 0x102a01ec3b1007a 0x1b5466b40458e7e 0x3c6c34e88ab0e3e 0x250c01e83e509ae)) (q (w 0x205c20a40918ef2 0x1b6c06340c18386 0x88e0dc8f4c842b 0x119c11fd00f11cd) (w 0xf44a187790122 0xf431485fa8123 0x266a211c7791286 0x1a741f38bcb076a))) (q (q (w 0x1c44e3844b09ae 0xf44b987790846 0x222c0d181111286 0xed64c18091118a) (w 0xed4233823f0ef1 0xdb211fc943007a 0x24446283b58222 0x263c4fe89b91306)) (q (w 0x108e4458943047e 0x4f42298ea71dd9 0x1dfc78585451666 0x1d5c3ae8a3b139a) (w 0x4f610280710eb2 0x3c1c217cd1f04b5 0x1b5c37d83bb0486 0x323c20d86cf0da6)))) (q (q (q (w 0xf434e83e70e3e 0x108c45481dd0ef2 0x258c11f898f1286 0x106e4a1803d0ef2) (w 0xf41b68cfb1151 0x260c04888c50222 0x263c4fe89b91116 0x24620d8943047e)) (q (w 0x289a11fcd03202d 0x17e21b6cd031f16 0x161c11e83f90f4a 0x106e01e869d0c52) (w 0x276c1b386d319cd 0x8f41fc8cad0bf2 0xf431483678d3a 0x15844958cac8847))) (q (q (w 0x163c52f83df047a 0xe6c21188c50222 0x1de41d686291372 0xf44c189ad12ba) (w 0x2444c781bb12e6 0x272c4fb44239116 0x260c32d89b8887f 0x158c31c8138889b)) (q (w 0x2672229c1bb01fe 0xfe44af8ce7088e 0xf44608c091a3a 0x26b40dd82cf1336) (w 0x22a43bc89830736 0x108c038844d08a6 0x222c048898f12e6 0xb8426a42cf92ba))))) (q (q (q (q (w 0x4bc2f08a5f09ea 0xb3c46281110b1e 0x6ec211844d0736 0x260c4d6895d131e) (w 0xb3e44589730122 0x108e3ac8a3b074d 0xa861fc88150541 0x1a7446e8ab11959)) (q (w 0x1b944d28629047a 0xf44c18a210606 0x2f62255c587059e 0x1f1c33d89a510e6) (w 0x1d745108ebd1d02 0x334409c899b03fa 0x22a402980ff1d76 0x1c42c380911306))) (q (q (w 0xf444589730956 0xb3c01e82a1059e 0x19544d244c38b0e 0x3344372899b03fa) (w 0x12ac51080711d76 0x222c2c3803d12e6 0x24c2269c9830122 0x1c8400884e98df2)) (q (w 0x32041ea899b1b16 0x15ac43282e90802 0x1ec426988a90aee 0x286c3ae875f0efe) (w 0x1c426188c5009a 0xf44c185870956 0xe6c167888b12e6 0x4e2008c091089a)))) (q (q (q (w 0x14c07f84238846 0x244226888b1152 0xa862d082a08957 0x12ae25582cf007a) (w 0x11444d286291289 0x13408889c50896 0xf44c184ab118a 0x44048888b12e6)) (q (w 0x4f4604899a8987 0x27142258451134a 0x231402681111436 0x260c4d684c30956) (w 0x222c4b98091007a 0x1b7a008c011089a 0x73c73f83f9132a 0xed459b88c50212))) (q (q (w 0x260c454805301fe 0x3b4c048844d0736 0xb3c01e888b0022 0x37c47d78dc8809b) (w 0x149c187804d03b6 0x4402d8ed300e2 0xf44458973059e 0x1362ba8d7a8023)) (q (w 0x263c2c78c4f1189 0x4401e8983009a 0x129c633413d8b0e 0x1eac0b5891f01a2) (w 0x2d2439d873d0ff2 0xe642c4858d08a6 0x7cc24b40d181fe 0x35ec4cd86df1d76))))))))) (q (q (q (q (q (q (q (q (w 0x44048803d0442 0xd04390416b9116 0xa8c498826b0df2 0x35b47e284970552) (w 0x14840f98303002e 0x1a2c46240179442 0x3b843cd875f20fe 0x219418489151336)) (q (w 0x5ac02d801700d6 0x441fe89831442 0xf444580ff0122 0x26e4068898f002f) (w 0x25744548053027a 0xf43588983135a 0x44233888b0122 0x289c46240538b0e))) (q (q (w 0x1342c1898f0b1e 0x3462c389831372 0x1cb4755879518f1 0xfcc44b406580ca) (w 0x19443281c114f6 0x4cc0848113021a 0x25744608a2f0272 0x6ec1cd8587135a)) (q (w 0x3440488aed1992 0x163c46280531116 0x19601e80111306 0x44e245856109f9) (w 0x163c462841b199d 0x3c3c205413d9306 0x28ec3d885611e16 0xe6c3ac875f0c72)))) (q (q (q (w 0x24c43518b2e82d7 0x122c503849f0dae 0x5ac09b849d0212 0x257409e8249040a) (w 0x6ec2c383fd135a 0x2314576858d0b12 0x8844cd89830b1e 0x222c02980d10122)) (q (w 0x44a09ec03d0022 0x2a3202ec05d2042 0x102c24587ab0ac2 0x39402f82d72042) (w 0x16c02e88651162 0x266c6648065027a 0x163c462822115da 0x25740dd85890b1a))) (q (q (w 0xe6c4458983135a 0xf4008805301a2 0x15dc6bd405d8122 0x14c02e898f00cb) (w 0x14e008803d0b0e 0x444462823f0079 0x260c04888a91aee 0x1e54675405d9116)) (q (w 0xe64029805d1372 0x222c45480ff0122 0x1341058fae80bb 0x1744c78011007a) (w 0x23142d08016809b 0x22a44458983076a 0x1344dc805d131e 0x1360dd8286802f))))) (q (q (q (q (w 0x17611e904b0e41 0x19a4068c8c102e9 0x24c436c8a6481cb 0x1a7411e869f0bf2) (w 0x440f98983199e 0x44e00b8aed007a 0x4f67668b171599 0xc2433690070705)) (q (w 0x7044608a7b05fa 0x92400b8aed1992 0x44c559855907fa 0xe6c029803d0022) (w 0x2440dd81cd1372 0xba4522416b9116 0x44c102816b10ca 0xf400882211336))) (q (q (w 0x26e444581bb0736 0x14d2089c091039a 0x1a7411e85f90db2 0x2514667416b83e6) (w 0x5ac66741cf8896 0x7cc0e787df0ab2 0x2314088803d0022 0x260c048888b0226)) (q (w 0x76e48c87e0839f 0x16dc0ed84c913e1 0x10c424e848b0826 0x23140e78ab30ac2) (w 0x25740dd8a5f0226 0x266c0298983135a 0xf4008888b0442 0x2440e689b90736)))) (q (q (q (w 0x1abc7d7806480a7 0x4400b8053131e 0x215420c4011807a 0x288c0e483ed05e6) (w 0xf610689a4802f 0xdcc00b88c51db2 0x260c4dc89430022 0x3b5c462401792e6)) (q (w 0x14e4c185870b1e 0x3fc443c89d31335 0x1ff442e879d07b6 0x14c79c85b7134a) (w 0x260c4dc8943002e 0x5e4da897309fe 0x42029c953027d 0x2464a1806586ba))) (q (q (w 0x6544dc8943081a 0x7240a44017802e 0x25fc0e485a68227 0x11e477a8c7d156e) (w 0x250c2d48011002e 0x270466740179372 0xd3a0e6c9831286 0x73400b41cf848e)) (q (w 0xbcc40b40179372 0x24720e6c5fd07d2 0xa2a0edc2f30472 0x54c0ed80c105fe) (w 0x31a060c3ed030a 0x44a063ce830da6 0x163c462801106e6 0x22a20c2c9431306)))))) (q (q (q (q (q (w 0x21940c7815112a2 0x4403d808d0232 0x26d44b984ff030a 0x23141f681c90b0e) (w 0x5c00889830b1e 0x1a5c54a41199286 0x7e36086bf003e 0x22a400f82d70c9d)) (q (w 0x1fc42d785610ac6 0x1f8c4e687c71036 0x2694301845101a6 0x199c00889ad12ba) (w 0x260c4da897309fe 0x2ac5bd8930803f 0x3e040b98171102e 0x3d2055c1c90182))) (q (q (w 0x54440b89f3042a 0x4fc03d8531166a 0x440e48aed0156 0x44106801e8157) (w 0x7e00b89430232 0x158c1b485051a6d 0x7540ef88a910ca 0x163c0a48011032a)) (q (w 0x44c4cd88c50cca 0x24c4c1801108f2 0x5c4a189b5003e 0x288a00fc01106e6) (w 0x9c2060c011061a 0x18a434e84d705ba 0xaac1f04113861a 0x77c4699085083a)))) (q (q (q (w 0x16c4276850110ca 0x269406989cd0fe2 0x44e4b9830d0226 0x67408987ef00f5) (w 0x163c37e80110ac6 0x3064c180c1118a 0x304454830d0c9d 0xa8c36440c18022)) (q (w 0x44e186869d1cc2 0x1c11582a50911 0x24c13884790226 0x30400881f3061a) (w 0x250c0088373003e 0x4200fc0170dfa 0x44e4a180c1828e 0x1b744f785510a71))) (q (q (w 0x1f6c778818f0056 0x44c3f7811f1766 0x7241f6858700ca 0x11d2089c9430022) (w 0x1c1441e8a7910d6 0x156420786a70e4a 0x25cc30f84ff097a 0x46602d83ed136a)) (q (w 0x161c3bc81130182 0x44e4a18017003e 0x34a08cc1190ef1 0x260c4b984510f82) (w 0x20cc1dd9012828f 0x16940a389a5023e 0x22a4060805b0232 0x44c18385590ac6))))) (q (q (q (q (w 0x26d44b980110392 0x250c00b801f00ca 0x75403281488183 0x163c18385631152) (w 0x260c4da8973118a 0x2ee43ed41138022 0x44c3f783e71766 0x23142c783070ab2)) (q (w 0x444b980650182 0x260c4da80171286 0x44e23c84948183 0x7c00b89b50182) (w 0x332c2c385e8803f 0x6cc55940c19306 0xc4445488650ac6 0x3040088a2305f6))) (q (q (w 0x39f445440c180ca 0xec44d2896307d6 0x23142c780650022 0x5c00f89830182) (w 0x1ec09f40179286 0x441d8803c803f 0x75409f403d9286 0x1d4040842880cb)) (q (w 0x2adc41988f480eb 0x250c00889b90256 0x30604880170212 0x14e45d9802b11b5) (w 0x158c45481d5027e 0x3bc436e83e70ab2 0x153478c89ee8233 0xf2c29c89f30326)))) (q (q (q (w 0x1f6c09f80810056 0x7244c88ccb048a 0x1b5c1f38c050fde 0xc1a015cef10dba) (w 0x51e4b989b50b1e 0x4640a3802b1189 0x250c00889830182 0xae04880170212)) (q (w 0x306228860d14fd 0xf9c36b8a031995 0x444c1802b1de2 0xae00b81091286) (w 0x4ac55b88330665 0x4244a189b907ce 0xf400b89b50226 0x1de2015c02b0122))) (q (q (w 0x3bc41f386d71406 0x4400b81090056 0xe3c73340179286 0xae4a189b9002e) (w 0x7541c7855902e5 0x250c00b83a51152 0x4740c8403d8022 0x2aa089c3f30e4a)) (q (w 0x2d4c06989a50ae2 0x169464687f1139a 0x1ec01e81130b0e 0xa2c0a98bc1064a) (w 0x231c17982ff0cf2 0x25cc1c783ed082a 0xac1d288a903aa 0x441b98943002e))))))) (q (q (q (q (q (q (w 0x4240d38f38807b 0x231c03289a510ca 0x1fbc1f3820d00f6 0xdcc01e88c50b1e) (w 0x25cc1c789430022 0x5c01583a51152 0x240a01ec983136a 0x3642844065881e)) (q (w 0x7541f68415077a 0xf2c36b89908157 0x47c1a78ef10326 0x163c46283ed0156) (w 0x7541c789830b0e 0x5c01583a51152 0x2ae04880111286 0x10b44c8840f0a71))) (q (q (w 0x3bc414a86d70dba 0x13fc0ea811f0232 0x34e1f38973136a 0x1ff413182c1062d) (w 0x109c21080c10466 0x1bc06988c5034e 0x25cc30f84ff1306 0xe3443240d3936a)) (q (w 0x2ac16882d701a6 0xe3c4da803d0122 0x22a40ea83a3072a 0x250c00b802b074a) (w 0x22a40ea87990022 0x250c008802b074a 0x2ebc3a7403d802e 0x7541ae87ef07ce)))) (q (q (q (w 0x4401583a51152 0x5e01e80171286 0x8f41a6860b04d9 0x7a015c3610c52) (w 0x7e08f81bf1182 0x1404060403d86c2 0x28245ad409180de 0x20482440ab89b6)) (q (w 0x34e47685708183 0xe0c1848df10cc1 0x160c4ec40d99f9a 0x16a406980d88227) (w 0x27d2069c01707fa 0x50206cc5831282 0x6fc08f88c12006 0x366c43687fc8233))) (q (q (w 0x28542ac83db1cbe 0xcc2218528823b 0x196405082131b46 0x9c65c412b8602) (w 0x2ab41ea8d9a804f 0x3e2c50a855907b6 0x334c4dc41479a06 0x9a0a3c9b5028e)) (q (w 0xfbc28980c50612 0x285443283db038e 0x26e2013cd03023a 0x282c0a3411d9c8a) (w 0x5461b08f3a828f 0x5447c580ad18a5 0x197c40680870426 0x2c8a056c11f06c2))))) (q (q (q (q (w 0x206c4dc8a2d0de6 0x1e8417587af11f2 0x57a0a8c1b509fe 0x24510827f1582) (w 0xfe408f81c7031e 0x41f411482b08013 0x24c41a280a90d02 0x281c70e828b112e)) (q (w 0x5d4191815902b6 0x63c06180bf0012 0x21940e389950326 0x26e41e68563122e) (w 0xff40a889b5004e 0x47c1fc81b502c6 0x5c0088399015a 0x161c0a3400992e6))) (q (q (w 0x25cc00880ad0012 0x2600b8399036a 0x25cc320804b2001 0xf543914027936a) (w 0x2a66f28b510d2a 0x1b6c4a982131241 0xd241a78ec704ce 0x269416b823d0d52)) (q (w 0x1c9434a86e50466 0x25cc27f83610de6 0x2194046858f023a 0x206c1b080270152) (w 0x353c3fe87b30fee 0x2446289b509fe 0x260c4b981b50732 0x192a08ec011002e)))) (q (q (q (w 0x9c4019823d088e 0xd8410980a104ce 0x3132019c301011a 0xa944af805907b6) (w 0x99c36d83230552 0xc040198953069a 0x2194046811d108e 0x1ff43d983990152)) (q (w 0x26e411e87f71036 0x2694025899b11aa 0x13fc6a780270762 0x244628361036a) (w 0x260c00b89730022 0xb5c1194033936a 0x84c2ff82670d2a 0x254c68f825b00f6))) (q (q (w 0xd3c36d83210646 0x269411e858f0692 0x441b080270762 0x6d44da897309fe) (w 0x260c00b8009118a 0xa9c13340598066 0x2194273808d01c2 0x2d441ed81fb05ae)) (q (w 0xf5442384bf141a 0x23544dc803300b2 0x269411e804b1336 0x353c3fe87b30762) (w 0x6d44b989b509fe 0x23141b0858f0732 0x444c180170012 0x16617b8cce8067)))))) (q (q (q (q (q (w 0xce4c180110066 0xa2a08ec58f1c89 0x38244ad85cf153e 0x2c741ed82d30d4a) (w 0x340c3798e5b1fe2 0x12fc2ac8aac828f 0x4744dc814707aa 0x163c0198a0b136a)) (q (w 0x6d41cc8009118a 0x264c18973002e 0x24c429c84410bd9 0xce36a8aed0ae2) (w 0x4ac04f80e70515 0xe0c14f818881cf 0x6fc2c0806502e2 0x30dc69f4065814e))) (q (q (w 0x1bcc4da80170152 0x23448780528153 0x10ba029c36103a6 0xd3c13d82850db6) (w 0x198c25f86450692 0x14c4328d3f0152 0x206c1d889a5047a 0x353c3fe87f70f66)) (q (w 0x1bcc01e88c50352 0x16a44c180170b06 0x26d427f80091152 0x441b0802712e6) (w 0x21942ac8052811b 0x12c4cd88e317fa 0x1fdc40d83b1134a 0x2b446281a91a9e)))) (q (q (q (w 0xd8404689b90736 0x16a44c180170022 0x26d427f80091152 0xecc3c8405392e6) (w 0x47c81d86930cd6 0x161c2c788c5037e 0x291a046c6f30b06 0xb0c06f8e1d0962)) (q (w 0x3042508b4d014e 0x23041fc89910186 0x2194462811f0226 0x13bc0ca81bd0352) (w 0x442c186f3011a 0x22a42d4898312e6 0x23600b80530012 0x206c1fc8f491459))) (q (q (w 0x161c2c787af118a 0xbac4b98a0b0f42 0x1c8434a80328153 0xce4ca89730e46) (w 0x4446080c100c9 0x47c25089950066 0x6a443288c507f2 0xe6c0548195037a)) (q (w 0x13fc029808d1372 0x5c1fe8011136a 0x24454898312e6 0x14e2c1836c8067) (w 0x44040809f01a5 0x14c0de8865032a 0xcc00b81a9118a 0x10fa029c0091152))))) (q (q (q (q (w 0x16401940818b06 0x35202cc9830022 0x1ebc0c98749016e 0xba40558b5b0b0e) (w 0x34a046c06f0a02 0x219425080c1014e 0xfe408f88c1011a 0xe6c4b98011037e)) (q (w 0x22a401980811372 0x23600b80590012 0x3a9c38182d9052d 0x273c64f840b10f2) (w 0x1ff43f987b30f3a 0x3a9c25640a98736 0x28ec4e7880910f2 0x1dcc49487ab0f3e))) (q (q (w 0x297c55985610152 0x2314054c39b0b1e 0x2044dc8059011a 0x25cc00b89ad12ba) (w 0x1ac400488a91306 0x14c06840598066 0x128428f80a70f0e 0x22a40d488c507f2)) (q (w 0x6f443280330012 0x26008801700b2 0x47c1b08a1d0cbd 0xcc1758c308067) (w 0x266c45481b50732 0x5c00884790232 0x260c2c788c50012 0x35f44fa4053936a)))) (q (q (q (w 0x38202cc3610126 0x137c4d583010142 0x254c60f84e109c6 0x1641ed850d028a) (w 0x16637983610126 0xcc02c80d903d9 0x16604983610292 0x13ec625814d0a95)) (q (w 0x1ad42da83d90f1e 0x1ecc3fc8e4f193e 0x23c442188371082 0xe1a046c56306d2) (w 0xbbc6be840b0ab2 0x74c0a2886512a6 0x26b44ae808d1152 0x65401988c500a6))) (q (q (w 0xe6c04983610292 0xff402c89b90cca 0x26d400885a9002e 0xce00484791336) (w 0x30c41c784b91375 0x231429d81a9085a 0x232c45489eb0b06 0xbac6b989b90de6)) (q (w 0x4423c899b0066 0xce4da8009002e 0x7cc00389530289 0xcc04982f706c2) (w 0x51a029c0110012 0x71c0a040599d3e 0xe64531408d823e 0x41e45418fa68143)))))))) (q (q (q (q (q (q (w 0x14946be843d183e 0x210c3b28168815b 0x5f405e8181013a 0x2744a9814a813b) (w 0x2b40ba85310646 0x40c3968035022a 0x1f6424380a101f6 0x163c78687310b6a)) (q (w 0x2194047808d118a 0x1da43f984c11bee 0x158c3388a8d0f56 0x257445481b50732) (w 0x119c4c185a9135a 0x14c00b80110d62 0x26e400484791336 0x266a046c03300b2))) (q (q (w 0xe6c02984791232 0x5c01980591372 0x254c0a0409d8012 0x74c047852518e6) (w 0x2d6c205886505ae 0x23140d4809d0f56 0x26e4046839b0232 0x5c008805300b2)) (q (w 0x14aa004c0330012 0x172c12e8ddf1f06 0x1a9c80440178aea 0x3e740fa8aca8067) (w 0x3a92029c1cb14a2 0x1bdc708408d86c2 0xd843d7881b004e 0x1b444a18973136a)))) (q (q (q (w 0x9e0088009131e 0x256c1e4823d1451 0x2d441ea8a4f0ce6 0x26d41b08575004e) (w 0x2314454819b0732 0x443688943011a 0x512013c009131e 0x86c29b409d86c2)) (q (w 0x4404e8953088e 0x266c61688e2813b 0x219401389b9013a 0x26d41b0814903c2) (w 0x250c454839912e6 0x244c780110da2 0x9fc0ae8534804f 0xc8c07a809d901a))) (q (q (w 0x9c03d85310236 0x244c7808d06c2 0x46c03d40278022 0x9c0eb81430292) (w 0x441b08009131e 0x256c4a98554804f 0x15d46128d7d0dba 0x24c0a240a180fa)) (q (w 0x304c7c740b786c2 0x10f47d78559133a 0x2dc4a98cff1afa 0xe6443280a11372) (w 0x266c4a1819503c2 0xd8403e86d10292 0x23944548093136a 0x44004898f004e))))) (q (q (q (q (w 0x260c0158cce804f 0x1c82050c011004e 0x99c1a38d8b09d2 0x3ebc51083030426) (w 0xd84050895319fe 0x44004898f004e 0x50c0eb809c804f 0x14c408d832301ea)) (q (w 0x263c046802700f6 0x9e00883610012 0x154c07980951261 0x3d0a03dc141031e) (w 0x1442046c5730a3a 0x23422e8faf0be6 0x3ebc00a408d83c6 0x27ba00ac1e31f3a))) (q (q (w 0x25605f902b0922 0x25406685531f05 0x63c0c985c3143e 0x1ea04ac11f0396) (w 0x15cc06489910df6 0x64c06380950dbe 0x47c2d083f9009e 0x263c00880270396)) (q (w 0x414382404f8012 0x12bc70889b9065e 0x2e405d82030cc6 0x354234807301ae) (w 0x4a44d6806f0a06 0x28ec175861f0022 0x1eb43be87ab139e 0x1e843d7881b0e92)))) (q (q (q (w 0x9c004898f0336 0x300400b40738732 0x1ee4ef8510802f 0x170c04acdb31f5d) (w 0x26e46b9899b00f6 0x1cc43281e1002e 0x25cc454804f118a 0x443868943136a)) (q (w 0x29b40138009131e 0x21940f080171372 0x1e843d589cf00e6 0xe6402788c50336) (w 0x26d44b980271152 0x263c008870d1286 0xa9c2f3404f8012 0x40ec21280b313c2))) (q (q (w 0x647d782750902 0x1f5448585350e1e 0x26e46b9899b167e 0x15dc5ae801713c6) (w 0x250c027816303ae 0x244c780110e1a 0x4200bc9b5004e 0x244c78017002a)) (q (w 0x667ae8c80802b 0x170428d82d30a69 0xe6400c899b012a 0xba44b9806f1152) (w 0x308c00a8943004e 0x13e00b8009131e 0x8bc14b814d06f9 0x1c24237825509f2)))))) (q (q (q (w 0x10b44e78a790efa 0xa743d587ad040a 0x100466d86d31be6 0x1c7455a828d09ba) (w 0x362c3518a2107aa 0x2314263859d0a1e 0x26b44ae80530dbe 0xe6400b86b10022)) (q (w 0x1bc306898308a2 0x6c401382e912e6 0x156445480151286 0x269402785751372) (w 0x2322029c009131e 0x21940f08f9d1f5e 0x263c008805300e7 0x336a029c0170012))) (q (w 0x174c3008623201a 0x143c6c58d8307aa 0xe644b980270b3a 0x14c75e88c50336) (w 0x250c004898f002e 0xac8a9002a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,46196027622608639522112334557918339078),(2,19949194611137382822494212),(3,1044961570877145221),(4,136347495702581),(5,139104396042465),(6,14631420108),(7,66498963579883554308456583),(8,136349643374645),(9,626472924403035518565576253481),(10,74961038668959220020715537),(11,1117024662405972021),(12,30528070440149266177794056),(13,8296317647994327530687072294838290),(14,1387137823630499845),(15,828749753147924520),(16,20771641885507840472476410611734143001),(18,97934355033536117044846617),(19,136347495342120),(20,4362502177),(21,1085494514058182696),(23,66498963746517840032899205),(25,1044962121036144806),(29,2040039),(30,87421711753256),(34,279807093712908628154850344992),(37,1040457421427245096),(38,37782510824070575877685256),(39,74961518284305136469057553),(40,15369576601),(43,34155991790795351010910216),(44,139104865886328),(46,1040453572465180712),(48,1393961290351249313963069763188386117678473238),(49,245464317698691600355119927910447686622164797297467414),(50,2810220603143511683254757956396962598848888885),(52,1349348909755331459756506900521918566605463572),(54,7516897344),(57,9150670551775460655120),(58,950343643813781641),(59,1080944184649654312),(62,1080989819751440537),(63,8523422693282724356136),(64,16980517021),(65,66498041238175718642327592),(67,84121834528808),(68,8523301073000357404737),(69,62870525909568882736169000),(70,9150598476589236887672),(72,255044968012293730546609291281),(73,110511187370024),(75,283149160955990372486338690967632228679721),(76,4462526301070741855843290250944529),(81,8707854109071897665669),(82,20771641885507841357956162095315124255),(84,1393949039022783080082935678998334118507577375),(85,29319919442339125835145233),(86,5111763974926418692309737966452869),(87,711654513232584737),(88,1080987619117170808),(89,5111711973284187454607561636053045),(90,515044717463179285298995593348),(101,15504023604),(103,7121222422059109458053),(109,86869740519454),(113,127008492757164),(114,1013420427748548742),(115,326708294684925385357128732329369907798056),(119,164714279341457695250605259276708781203481),(120,109959283499049),(131,4464580457792821952520),(133,3925101313739088707826740191277312349703446546),(137,1139506373907947665),(139,139101173915734),(149,4868332962466675026947121456652328),(150,262474118556631218402674139167),(151,29319661219451688064376857),(152,139103724904607),(157,689133765310586932),(158,29318849472622859036835857),(163,1139547061341372536),(167,980480550526275350749570637851),(171,8855477610604331016351),(178,5517045693220848859899575601864712),(181,1085494518554894376),(183,14020088499305101885472),(186,9798992004),(189,14899970238),(195,8227964015537009295493),(198,68010157743385838343037070),(203,36572699452641923228180500),(230,869295893823856680),(231,69520245219347186190434345),(236,106115221397649),(244,139103724904605),(248,19949194611138482535448580),(249,132506789158952),(251,123709957939360),(252,8227973019987485016198),(255,2535558721303479603190447170854920),(260,1040457421427318824),(262,127006546272296),(263,127003861770292),(264,95118829191208),(267,90718635196456),(268,12953264180),(270,7564070381167729320071),(271,12349259828),(272,16175112393),(273,10330613544186575724551),(274,1085494518890438846),(275,1026915284114505769),(280,89464348038143194538647559),(282,11745419304),(283,1080969473349263401),(285,11208286248),(286,15503515688),(288,1135044010664624329),(291,1035923583015108649),(293,12953296948),(295,106115556081704),(296,1121482629146878065),(299,76169410694408231476174889),(300,8892344059559383654452),(301,8523413684433733386406),(303,128104984272936),(304,10469974044),(305,4095636594410358423596),(306,8892344075503711551645),(308,11053866268715675176345957795883066567569577132036),(310,8560118003802200670248),(311,8560118009300832550952),(313,12953116724),(315,1961687838644820449341805604379008460748215830276865253401),(316,3910993502291873857566),(318,11806425149670160539665),(320,106113140523094),(321,139103389237300),(324,9187041560789963472949),(327,15436873824),(328,1711436584655921197),(329,114859759342582636816474144),(332,16980582452),(333,126034501461787381667758092),(334,1031448572636569773),(336,132506251944093),(343,995401076537008181),(346,828760196360183869),(354,105015844151461),(355,164714279970289145548658712392503998537753),(357,32039854985043498058162180),(361,14161658060),(362,1040427731861512232),(369,72542670417314758125600913),(370,1052283189273656539128162230280),(376,1393961290185095814482701465898801829138128921),(378,11363757328498583478292),(379,132506654548008),(389,106114751537192),(393,32039854985043498058162197),(394,8855234388183684874281),(396,15302459539),(397,1466420),(398,783720903834050612),(399,12013690932),(403,8523296565550492745781),(405,18777272484797311280757845317650685960),(408,1260136399559269739350661612962205154983272473),(410,16912449657),(411,846777896962129972),(412,103366442500148),(413,101167016476724),(414,103366039732276),(415,103366442385460),(417,66497856770734981546819697),(421,17614360255191490793514664174337335317),(425,12953526324),(426,12415565864),(427,12416393268),(428,16711622708),(429,12953526312),(432,12416393256),(433,16711622696),(434,66800272769640569601327237),(435,8892375605648569917480),(437,1121528811319722036),(439,571994796486362373390901321841),(440,136902151184424),(442,136901614051368),(443,112711083221142),(447,136352327458880),(448,1071981519777022111),(449,623988277804234894565610455093),(450,10604191774),(452,1040437629144154287),(453,517249969199440316075822910370519823327278),(462,11806208965891655467037),(467,1387177408263856153),(468,1085494518889496616),(469,136902151184470),(470,1139537709519003701),(471,127008761307271),(475,106115556941876),(476,139101174472756),(478,67102504229048926839382158),(479,1013416031379660852),(480,103915459944500),(481,139100905906228),(482,139100905775156),(484,7084401006900166230069),(487,1130509071935569972),(488,1135011021691519029),(489,4612172464368527114300),(494,1085473625417711668),(495,9683530061420486110305043533878771789551070552086),(497,869295894293635207),(503,132505044091039),(506,1040429382202810518),(509,164714279970289145548658712388655036702740),(511,7464476413677249188624549848539169),(513,16644964464),(514,72846230231471797868667025),(515,2535581005434108737882547498123296),(519,131956228079773),(520,1878104956851855461),(527,309519165960682786820964196377),(528,31435650370187261385113608),(529,37780887361960107594383368),(530,9150666052579047833641),(531,12987016787981569875985),(533,284377895766299539827196684444626906325016880376594436),(537,1787970838340345860),(538,1459221259950268420),(540,1031445274101579885),(546,1080987620392280209),(548,262462935697620345009482309662),(551,130857387728936),(553,309514328707733704326712074248),(555,279800745708589962037226102809),(556,12027736550504854511622),(559,10367633174907889033257),(560,10330415388002196004872),(561,113263121064070),(562,126457663250566),(564,89464347903048400192700433),(565,1878069768050090020),(566,4203953199483263875180810774333387915796283432),(568,1393961289188134176071618127767760830663483417),(571,1878069768452743188),(574,72845824317529935047622789),(576,7785233148369635000465),(581,15053020595190753755202),(583,11806767449630455439392),(585,4612172460519565484064),(587,9298244508218461790415),(588,125908712800453),(589,170159960956085299226614961939580748898329),(590,1012719580152844824450391343129),(592,7527127353424409206929),(594,8052809885368284702762095335383058),(601,139103052963936),(602,9335178533160573698257),(603,75264081870698852899004457),(608,11806479192864413949969),(610,4787215711312213236697871264686121),(613,13909408034861166895133),(614,13577312604388730724400),(615,708130115216726802933680914454),(618,11419163613187714893413382348960883793238262276121),(620,4169401061503622676497),(626,9224385467181551575197),(629,93546427826571144242905149911698062940996521360089113),(643,16980582486),(648,123709689569425),(650,37783101313542317509124113),(657,16107044928),(676,708130115659502703898238566414),(679,1135030265091489948),(681,1794203),(683,1387177408666705940),(686,12986944727088997343261),(691,307041169708493860410606764060),(693,8892344075504718160017),(694,136904566841384),(695,139103053660364),(696,14832746653),(700,9335169481973605072968),(701,136902688047144),(702,1139543211976630358),(706,1387144423317872660),(715,262472003637517751443241058334),(716,15101141152),(719,1013432525396377759),(734,9335137995815923228758),(735,13422764104),(740,1013424275904929878),(743,15436906723),(744,139103656788064),(747,107599010140683813456879657),(748,1603336997580382213),(749,107599010140684363212816420),(750,2292184663456046260846266169851921),(751,1711473419906539573),(754,170159960915535338625214610408742555394080),(763,1040437629546577960),(776,309519164669266573278274854934),(786,34156065406625514898464798),(787,14610384314609596538926),(788,132506789404712),(789,36573843402994766265679897),(791,128108608430120),(792,119860593139845),(794,8855486620552901754921),(796,695760084589329389408634708000),(797,9150666052579048063017),(798,69823768117483237037809704),(799,12987070831177366765599),(802,1139548160517324957),(803,4888635180925377037571534401609768),(804,4694824131540102935817115727761559127803109393),(806,864775247806136384),(808,12617719860),(809,36573843402994766131363865),(814,14765203508),(815,828749752677990440),(826,257520848090832965900827885576),(828,16845750444),(830,123710025072726),(831,2292152471877090238220027570757657),(833,139103590645965),(834,846777893941313576),(835,139104328736940),(836,62642404865037224442543075635033792537),(839,32154429962150614369998101988517061029858499624991),(840,15385071003414905135145),(845,136896043286552),(847,1085494517682479270),(848,127008694198462),(853,18135842833758628912242693),(854,103915527053364),(855,15101173961),(857,20106723552424035064771149813984206852),(860,16173940800),(862,279805582297348167637781389332),(865,127006546477096),(866,34154552751087973879250964),(867,132504104468532),(871,8301904132362797957277),(872,123708011388968),(879,1117016417478754424),(887,2039848),(896,84118411411508),(901,101165338615860),(903,1794205),(904,1040442025512673415),(905,139104396050663),(909,596749968981847515467665702964),(915,84122774044758),(917,49183545467200383874201322732220628996),(918,1787965337157812228),(919,1080990919263092926),(921,1823994134176776196),(922,3318039),(923,20771641885507841357924629749487099929),(924,10201538584),(930,3318025),(931,3350797),(932,3481873),(933,15089999660526313381934),(934,4464580475937247166496),(936,113263187828869),(937,25994340227052891329839108),(938,262470492037476332793191841836),(941,3449113),(943,3514649),(944,3547417),(945,103366442246196),(947,3383583),(949,3547423),(950,689131017068421206),(951,619042563678225061007240380511),(952,10268893316),(954,1040445326866243729),(955,4612194978516762591264),(958,3449129),(959,3481897),(960,136904567095336),(961,3547433),(962,1445711009750097961),(964,1783483730447679532),(966,1819512527466643500),(969,3837377668281373466665),(971,4612194980714644938793),(974,3547445),(975,14942340130748496445506),(976,11806425149670160670752),(977,127008358539304),(979,168800160716414663565062855432639248334876),(985,3547457),(986,127007486099615),(987,136904230830167),(988,106115557081140),(990,10330361345906179227665),(996,3514697),(998,995342801011449909),(999,120958628175924),(1000,14610298737421724516418),(1001,136904097407126),(1003,136903358881924),(1006,1135030266031128732),(1007,29319845718415974894657558),(1011,80273342496854),(1012,8301967182756440096913),(1013,8560027896621925318728),(1014,9298194926836084277289),(1015,12953264275),(1020,3514721),(1021,127008962027560),(1023,3416421),(1024,4464621028124498665492),(1025,309519165702284251852175548441),(1026,37783101282017119312257049),(1027,16711753768),(1029,14905446628855839596585),(1030,101166613708840),(1032,96718677764131256136867865),(1033,1080987619117236381),(1035,106115557081245),(1036,87421308928086),(1037,3481969),(1038,1835104),(1039,139103724642344),(1041,864776898751414333),(1044,37783396443433098956480537),(1045,16107118704),(1050,7464659632430172956683038963916841),(1053,16980517089),(1055,127008962560040),(1058,139103322054790),(1059,1564844),(1060,725163654659670032),(1062,96719710835868969290072105),(1063,623994323761588610808068882505),(1064,18777455026484348793042802607000789000),(1069,1080990919263002664),(1072,123709756670112),(1073,1085491219885859020),(1075,8892402623948134940845),(1079,13577884612119143186529),(1080,139100905914420),(1083,548888),(1090,136899398729752),(1091,89464348029149190027550728),(1094,9297870665461944557601),(1097,8449315930624192716840),(1098,106692315703894354199748633),(1099,132503634845841),(1101,139104328851662),(1102,7416419867933875036246),(1110,139100905996340),(1114,8560194557849107497092),(1120,10671595667),(1123,58337681405931762861875240),(1126,933479333619507373622207782929),(1127,343044507341410933279262586662376633843765),(1128,136901949448244),(1131,1026930674324283433),(1132,12987016787981033013279),(1134,132506655138011),(1135,34156213156237182209867793),(1136,123709957972169),(1140,106115355779217),(1141,139103321694260),(1143,57733181584610906826932264),(1145,1010193228122389529720080900162),(1147,15101288641),(1149,139096341790784),(1150,132506050895924),(1151,1711436584052023349),(1152,10268639318),(1154,842267699459571776),(1155,125357748543620),(1156,66497856856305024539598900),(1157,15100780691),(1158,871608923411475771952847912968),(1159,39881383678052764526946196796031959173),(1160,479138343962291096286975437379767795712031),(1161,12987070839973862809632),(1163,29319845655362830996938769),(1164,1878056573977665577),(1165,16711688278),(1168,124258908225708),(1169,1873594756127752224),(1170,500914421603254818385349629581941365145630),(1171,881519697280694527320983674912),(1174,3122269042073628697510251163484095463016357913),(1175,20771641868173959839391464044267569183),(1176,1117012568181407864),(1179,136905371598920),(1182,828750302635237416),(1183,99135754491495030840434713),(1184,139101711081605),(1188,1878060425221546020),(1190,279796514173050877211459133460),(1191,1950094376336334873),(1195,18777495598732707710884520403459776543),(1196,828760199649271860),(1197,16980345005),(1200,16710811712),(1207,869295893823856785),(1221,15089828501747556081668),(1226,7637807818416556523665),(1227,89464347812963213304201221),(1228,999905232497664157),(1230,2056388),(1232,1711436585125765173),(1236,16980492460),(1239,9335137990867785343028),(1240,139103321833629),(1246,4464440851152645595156),(1247,1884281),(1249,1085494518890438832),(1251,3579060201952221798408),(1252,8191129075284660371601),(1254,3383639),(1255,3416445),(1256,37783101264009320020279328),(1258,16980435101),(1259,4612140935322375135264),(1260,9335043388883237838993),(1262,15973728467),(1265,2056412),(1267,14094508165),(1268,16845971589),(1270,1261025489527685125),(1272,12618009843414641926169),(1275,16980345020),(1276,136904567169064),(1277,62569327638966539927036037),(1278,16980385985),(1280,455615736268187773978060488756),(1281,137455128600766),(1282,1085491218207711385),(1283,101167016435862),(1285,279803768797938281253037219872),(1287,8301958159064443887749),(1288,950370032562618505),(1289,4464621025928227135520),(1291,10330568516987066195975),(1292,12819341489),(1293,84628017435291377369079833),(1296,16175055020),(1298,139104328909025),(1301,279803768797938268057018507284),(1304,16980263069),(1305,12617973812),(1306,123709890969806),(1307,2039860),(1308,8560302670628040253480),(1309,3416373),(1310,16710942784),(1311,13758963869),(1314,2398346974700163596320),(1317,8782540869556344792471200375939080),(1318,1013396238090027144),(1319,16980385980),(1324,72846340961476933524832328),(1326,563003283292266521),(1327,4612122919274396745760),(1328,563000535318700068),(1336,2629929),(1340,3449161),(1343,257520848090832965900962103304),(1346,136354810478644),(1349,13614165527149926465572),(1352,4612122918174146920480),(1355,16711450676),(1361,257515709381291294091886362632),(1367,12987016787981905764384),(1369,4612122919274463854624),(1370,1085498367650955437),(1374,4612172442924828983328),(1376,1794207),(1377,96718677692073663508422681),(1382,10330613552982870114321),(1386,99136086609449551411879944),(1387,99136086609449551411879961),(1390,544997683828957251),(1391,3579060206902842753046),(1392,132506252337312),(1394,12953239604),(1396,3023201),(1397,279807093712985204193264795680),(1398,14698143901),(1399,10671562804),(1401,1843419),(1402,101167016550452),(1404,76169411045734638318485556),(1405,257515709381291294091886379016),(1407,111225787599531549271654441),(1408,19647332181191590783664148),(1409,3209972179399069605907),(1411,309519165960660268822827343897),(1412,864776896871931929),(1415,6937173413731375992848760355668055),(1417,6789203547829985910836),(1418,130856582103199),(1421,19647332181193240051105812),(1424,139104395567156),(1429,10330505466592283009046),(1431,137454927200415),(1436,29319919505397767626555414),(1439,15369732229),(1441,16779067539),(1443,623994324093756124719844925493),(1445,1605725),(1447,16913465468),(1450,16712007833),(1451,4868332964281059952614886513688712),(1452,1085491220020060320),(1453,11806353092076122742801),(1454,15101100189),(1455,68916188137911692437930036),(1456,139104932987100),(1464,89464679944432381115809817),(1472,86871620378757),(1474,11806479192864682352657),(1477,1067459227310989472),(1480,6789203507691837923351),(1482,1445714860993978404),(1485,1139533316103979094),(1490,123708817088672),(1495,905324690909896837),(1496,1711436585461653564),(1502,257506036793989633953746829320),(1506,106115221569702),(1510,99139185693982980500168729),(1512,1085491218744598681),(1514,138555176222816),(1519,1135012671898640540),(1521,131403989008559),(1523,137451705065567),(1525,1445724207446794300),(1526,8191183127276483240086),(1531,11007107124),(1532,99136086609449551411879953),(1533,72845898136035275568423069),(1535,138546787024920),(1536,16980386011),(1541,15100797085),(1542,136899936379033),(1544,1121506268646277172),(1547,12987070831176427577376),(1551,936859236700397701),(1553,132506252443855),(1555,139104060407996),(1556,15436030038),(1557,1878069771674361916),(1558,1661896989560578108),(1562,139104060145821),(1565,106389641527147772022104089),(1569,99136086640987943144554504),(1570,16980361406),(1573,123314603042287727034376258),(1576,111225344864159682825822285),(1579,7647087448024468304248801189298224),(1583,1117018059497611305),(1584,10330613552982870097937),(1585,1004414879975858240),(1586,208924121587772),(1587,2271892346101135253292025345753104),(1590,864777999537676313),(1594,16779034817),(1602,119860593524822),(1604,11806479219254303629329),(1605,49183545378064469805294304435057606662),(1606,12987016787982040137801),(1613,108312969494662),(1615,11806479192865621934111),(1616,10920940888539839766533),(1617,127008962584740),(1618,89464348029139843910148101),(1621,15235514564),(1623,1878058225996693540),(1624,1337626270712234020),(1625,4464580475937112850464),(1626,11806208967541325561887),(1631,257515709381282286892631638024),(1634,240188780329932554224498057238),(1637,136354877866071),(1639,16644882519),(1640,2398315440155648008200),(1647,29319919527907518755242016),(1649,257506036793998641153001570312),(1650,111225787599528250737033264),(1652,11806353092076256960529),(1656,34155733495824480477560849),(1657,36574175444402937182822425),(1665,16980517069),(1669,15436030054),(1673,7674638256168252850309),(1674,10330568530181138620424),(1676,15301812324),(1681,4464580493531446640672),(1684,70126147164342885387837594),(1703,12986944724889504325663),(1707,2535581005434293326926522182180889),(1713,120959769034865),(1720,1085491220154228896),(1721,4612194980714980483113),(1723,3578961113414436593686),(1724,132506050871471),(1725,1085491220154384585),(1726,14765596805),(1728,1044962122311262409),(1733,132506252337342),(1741,132505044238495),(1742,1139548160517439645),(1748,16712081609),(1750,16980385951),(1753,15369773261),(1755,1080994217999245484),(1758,10330505459994743455761),(1759,1387144422915022873),(1761,1080990367828746281),(1763,15101214877),(1766,15369732297),(1768,8892362091551219982469),(1771,8302025738900263403679),(1781,2695489),(1782,7464206540028564911541265600159783),(1787,11806353092076257116189),(1793,9187564042126802657476),(1795,36573843402994766131363857),(1796,139104396026076),(1798,2039961),(1799,139104395993248),(1800,16980476129),(1802,16711688345),(1803,544991084275998761),(1806,97867676246166),(1807,116009618104470),(1809,1585320401457225760),(1811,126454306889756),(1813,123160269267102),(1814,34155733401252737667211269),(1815,136349643104280),(1816,206716307120201),(1823,12986944728737324982289),(1826,563003286044024861),(1827,36573585040478146920652820),(1828,279805884528888644087987830792),(1831,11806208975238309601309),(1832,127005942497455),(1835,1387212595857367081),(1837,139104396042430),(1838,61151627840759837748313717404443615249),(1845,96718677764131257546350633),(1851,101166211129497),(1852,2040001),(1853,138553901154391),(1857,1126026915335233695),(1859,16644833376),(1860,15033376864),(1861,86441664369572614550757395),(1869,111225344864159682557190192),(1875,1387177408263987241),(1882,1679539),(1885,30527775260712291088408584),(1886,132506655137951),(1889,3568289390562598732611920067987327424508715033),(1890,11806353092076257017881),(1893,137452846440607),(1894,11806208974137992618001),(1895,16712081637),(1896,1387177409069359124),(1898,89464680084040120937947153),(1900,279805582297411222430007156758),(1902,206716306792489),(1910,32040297616812779986280454),(1911,623994323909329235075456016580),(1913,1044962122311213191),(1916,1085494517279801510),(1918,139103389237435),(1920,8892344074403931463833),(1921,106113610752150),(1925,1387177408666705956),(1935,828750303037956232),(1941,111225344855152482161532969),(1952,126454038454296),(1955,5132068672287477190466749028606097),(1963,137454390141062),(1966,1337624618693206057),(1967,279807093676109723846278717476),(1968,1441256895997812768),(1977,123708883902597),(1980,89466598545441380863647761),(1986,9150598493086474805368),(1987,1085491220019617937),(1988,126456722808896),(1998,132506252320928),(2005,4464621008333759127584),(2007,1117016417612955768),(2008,981896882443313287),(2014,2150098845719631791801134525636612),(2015,34154847921514998585786385),(2016,1085491220020043936),(2020,10330568530181138620436),(2025,11806425149670294814737),(2026,11806425167262682431505),(2028,62569327548896197049720968),(2029,4169401061503622692881),(2031,10330415394599735599109),(2036,279807698323500492044639010848),(2037,99135754568056224505733137),(2040,16980238526),(2061,136904633532440),(2064,15089733919008555704326),(2067,1044949476249731207),(2069,1040435979473903751),(2070,1085487370991116421),(2085,138001461330070),(2090,136355548889175),(2093,106389051217816168939388937),(2099,89464975092337560468619289),(2103,1697925783357923348),(2110,1085494519158915272),(2112,6653437518339196800118881595760708),(2115,12986944720490987782175),(2118,702645110525304853),(2120,16644243480),(2124,14647012049144898576388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263c00a86df009d 0x263c00880730012 0x100200ac0170012 0x18341ea84731bd6) (w 0x1be44d2872108a2 0x994276893111ba 0x3eba027cb590b8e 0xba40d2804f1f82)) (q (w 0x25cc013898300de 0x250c70789b90736 0x5c15088c5140a 0x244c7801503ae) (w 0x3e1c432404f8022 0x263c00b8011009e 0x263c00a85770012 0x1f44cd40158012))) (q (q (w 0x1f451240179ae6 0x5c4c7404f931e 0x9c4da804f1372 0x14e0088009002a) (w 0x10641e8829f0629 0x78c1f3835d083a 0x4402780531286 0x540138009131e)) (q (w 0x23400b8942809f 0x13c0f085791372 0x244c780270022 0x5e4da801508ce) (w 0x5c027c1d70b31 0x540088009131e 0x14e00a8221002f 0x26743d5842d195d)))) (q (q (q (w 0xf5438e86010802 0x1b7c6c586a3092e 0x8144cd85210b82 0xe640cc80531336) (w 0x78c4a182e900b2 0x22a45e888c5004e 0x263c0088015002e 0x1abc7d740278012)) (q (w 0x244c78015004e 0x244c780150b32 0x263c00b801100e6 0x3e146b840278012) (w 0x5c01381d71e02 0x44004898f002a 0x4637289a28013 0x2a8a00ac03b1c4d))) (q (q (w 0x1c4211401780e2 0x42013c1af01fe 0x227a029c0090076 0x25da00ac009002a) (w 0x80c35540738f6e 0x236372869a80f7 0x1b9444180511325 0x258400440959ae6)) (q (w 0x28673c8008813b 0x284004803b1f11 0x240443e40a1813a 0x260205cc6e5016f) (w 0x2205dc9a30dca 0xe6436280bd8dde 0x2602060c1ad01fe 0x30405d405380a6))))) (q (q (q (q (w 0x28605080090076 0x273c3d685030c91 0x78449e40c18f56 0x32601d901a818f) (w 0x28400480b70dca 0x141c4c24015802a 0x336286800c8143 0x12da068c03b1cf5)) (q (w 0x6fc60640d39afa 0x160c5b0800881ab 0x35f43eb40d7802a 0x35c06840d98a6a) (w 0x18d2068c0090142 0x2d5406c87d7167e 0x97c20b40d78076 0x1b5c5f18bc5102e))) (q (q (w 0x37e1f38c750e46 0x1a5c34c89cf0715 0x161c71f8fe90fe6 0x17942b0855b01be) (w 0x22e442c86650346 0x7340ec86ed12f2 0x259430384ff13f2 0x25ec4be894b002a)) (q (w 0x24d41d580d10076 0x24d41d5857b0012 0xf8a06fc00912ee 0x38646081750476) (w 0xc2c041807706c9 0x98a041c8c101c2 0x268436082b90522 0x1fcc3fb89cf1036)))) (q (q (q (w 0x13fc2db8fe915be 0x1994088858f0346 0x264c45f860112d6 0x27e40e686ed0af6) (w 0xec4c4893b06e2 0x2400a80d10dca 0x5bc49240df81be 0x1eac3d789cf1036)) (q (w 0x3860dd82ef04fa 0x355a079c8190cbd 0x25e407ac3830ab2 0x3cc04f88930256) (w 0x38442c81c100ee 0xff437e88b91182 0x2744303897d1296 0x25941b181bb0736))) (q (q (w 0x34406f803b12f6 0x13aa070c009002a 0x25f44a580e10b16 0x2744004803b12f6) (w 0x6ec068839b12ca 0xde407340e181be 0x230413c80f300ee 0x102c15b82e706c6)) (q (w 0x22e43d981c11586 0x16dc42c84eb0ffa 0x274407084d914be 0x25f44bd896509fe) (w 0x54004803b1296 0x37c0dd80d10736 0x262c3ad822281c3 0x9f408090210f5a)))))) (q (q (q (q (q (w 0x4940ba40e79f7e 0x3d44c940f38cbe 0x3cc04f88930256 0x39c42f81c100ee) (w 0x274424583631182 0x25544cf896b117e 0x1bf400a80090076 0x6ec068839b07fa)) (q (w 0x163c2c6858901be 0x39e07086e501c2 0x197c0e080770255 0x22fc1b188c1101a) (w 0x217c1ef81090222 0xec4aa899f12d6 0x1ddc07080150012 0x6ec0738a5f09b2))) (q (q (w 0x1b9406880df0736 0xa3c004880701c2 0xec05d80090076 0xd2c2ee40df8012) (w 0x22e434a88590b16 0xf9c4cc872303b2 0xeac304801513a2 0x25f401d897b12ca)) (q (w 0x161c00480d11296 0x32fc216829c81c3 0x18d436982c9062a 0x1c8c0ec84170212) (w 0xf9c3e986ed18ea 0x18240388015071e 0x25ec4b283ab09fe 0x39e2c380090076)))) (q (q (q (w 0xf9401a8bed039d 0xcc445c87530386 0x2bec07c855b0212 0x274407080171c92) (w 0x542c380e700f6 0xeac03884ff0c12 0x25f401d897b12ca 0x5e00480d11296)) (q (w 0x189c2eb89d10869 0x408439687ff0f76 0x40407c84550fe6 0x28ac33a8a7f0b6e) (w 0x15c4be894b002e 0x259427f860900e2 0x344004803b12f6 0x22e44b78858802f))) (q (q (w 0xeac00b81a30372 0x5ba00bc009002a 0x1af424d8a4b1086 0x24d41cd81bb05d6) (w 0x3444b28071002e 0x25ec304897d1296 0x2200bc0090076 0x160412040e19236)) (q (w 0x38412b897901a6 0x1bf400a8009002e 0xd7c4cc401781a2 0x13fc09788bf0b0e) (w 0x3312070c03b1276 0x13fc0708a7f0a86 0xd7c4b740e180e2 0x24ec07081b910be))))) (q (q (q (q (w 0x4bc45f8dc3002a 0x2401d896b09fe 0x19fc1958a0a81c3 0x1c4070839b0376) (w 0x344004803b12d6 0x122c3ad849c81c3 0x6ec3d087770f5a 0x1b9407040e78736)) (q (w 0x28f2070c0df002e 0x25542c4858d01ce 0x34a073c03b133e 0x35cc66f89930ab2) (w 0x28f41cd81bb05d6 0x384372803b01ce 0x37c0688009002e 0x5e029800900e6))) (q (q (w 0x22fc00fc375003d 0x25a2029c03b1106 0x22da039c87b0ada 0x3d0200fc87b003e) (w 0x264a06fc0b70076 0x353c3f987811856 0xec441805306ea 0x14e27f86e50736)) (q (w 0x30ac42b87f3084d 0x21ec00f807304a2 0x24046839b00a6 0x207406880b7002a) (w 0x7e0048807002e 0x37a029c1a70121 0x22ca039c009002e 0x214a046ce1501aa)))) (q (q (q (w 0x2342c7825100a6 0x1a6c0398e151266 0x5c40e80b7002a 0x22fa029c009003e) (w 0xec441858f01aa 0x2ac128885e80e7 0xec441896b00e6 0x34405b80b90736)) (q (w 0x7c00b881d00a6 0x14d2029c0150012 0x69c575407381ae 0x8dc2ac88b30a0a) (w 0x36406a866510a6 0x221470a864d04a2 0x14c34d860908ce 0x34400b881d003e))) (q (q (w 0x34404a8009002a 0x2401d8053003e 0x2dc0088017016e 0x46004803b002e) (w 0x22cc4298c6d10a1 0x114473c8c0b088a 0x5e51e857700e2 0x258400b8e791265)) (q (w 0x2f46e18011002a 0x2dc200bc0090076 0x3043be881b1bda 0x140c13e87ad0f5e) (w 0x25944bc844510b2 0x4400a857712f6 0xe6c004803b1b86 0x34400b8d7305d6))))))) (q (q (q (q (q (q (w 0x2f3429d401f817a 0x140c13e87ad14f2 0x63428885ca80a7 0x494029885f017e) (w 0x115c0ba88bf038a 0x15dc4b58993167e 0x370c00880151216 0x35cc1cd80090076)) (q (w 0x7c05e80d1002e 0x220a00bc01f0dca 0x2dc372803b00e6 0x15dc00480bd002e) (w 0x2200bc0150022 0x2c200fc017100e 0x14e00880170252 0x2473c80d910e9))) (q (q (w 0x5c00a80110aee 0x75c409407380a6 0xa2400f80d31102 0x5c02980730736) (w 0x442bb800901a2 0x2401d80bb002a 0x252419487068023 0x5e038804c802b)) (q (w 0x3424c8cab1c05 0x7e56083f91b36 0x2cac3a98f5d0461 0x7c4bc820508be) (w 0x15842ad84d51172 0x6ec1cd807b0ab2 0x252c4be801701f2 0x2594306807103fe)))) (q (q (q (w 0xec4bd80111b52 0x2405080bd013a 0x28c3408382803f 0xd428f80a70fce) (w 0x7043a9800d0ae2 0x2b041fc88c11b36 0x44283894b02f2 0x3ef444a40358012)) (q (w 0x216401a88b90216 0x7c31c89171656 0x227c00b80f903fe 0x1834038807b004e) (w 0x440dd8da912ca 0xec4bd897d1296 0x2741cd83fd017a 0x172200bc0090142))) (q (q (w 0x6417488590a4e 0x2400880a10736 0x64668889e8033 0x18dc4bc820500e2) (w 0x5c4bb809d0dd6 0x24dc05e80110012 0x380a00bc0090022 0x4a00cc00d0932)) (q (w 0x242c18c35078e 0x28f2009c0110cee 0x7e00480170dca 0x114c45285711955) (w 0x6424c8d03134e 0xfe46cd8ac1001a 0x264c0088955003e 0x269a00cc0090076))))) (q (q (q (q (w 0x35dc45280130152 0x264c00c88bf0222 0x1c400b80110d62 0x255400f81bb017a) (w 0x4e004803b133e 0x1ccc3bd846b1015 0x1e1450b872b0816 0x269c1cd845f00f6)) (q (w 0x3aec58188a50102 0x267c00982050c32 0x44004803b12aa 0x6ec05e8071002e) (w 0x4e00b86e5003e 0x22fc48c87591435 0x3aec1cd88a50542 0x3b3c2e8899317aa))) (q (q (w 0x5c008803b1312 0x2f4038801f0012 0x4e00b86e50026 0x362c3518ab5108d) (w 0xec6d4896a8033 0x4400986e5003f 0x297a008c0170012 0x4405c40138b12)) (q (w 0x9e4838174802f 0x5c00480110191 0x11ec81384648013 0x151c26885668023) (w 0x284c557890d01fe 0x119c0788621137a 0x1f2456b80710ff2 0x5e0048edd105e)))) (q (q (q (w 0xd600480ff1c8d 0x1efa026c2d50225 0x1e9c25490810036 0x22e403488d901f2) (w 0x397444f8859009a 0x24d40dd8cf31b7e 0x1bcc3718d0b103e 0x20c43ce84ff15ba)) (q (w 0x21bc41787f90f92 0x119c718882d1036 0x2200dc0090c36 0x6c4c280538dc6) (w 0x3440c83768037 0x8f457684c70c62 0x5e44bd889f0b2e 0x1ee3d1889880e7))) (q (q (w 0x21bc56e86e300e5 0x186c233882d1036 0x156c5098c1714ba 0x38c441787f9155e) (w 0x17da039c01b0012 0x18449a810907ce 0x2b744bd88b90042 0x38c4416881b10de)) (q (w 0x186004861b08ce 0x182046c3bb04b5 0x2400d80730dc6 0x217c1ad808280c3) (w 0x228a039c8a51276 0xe3c40b87070cca 0xd6c36b846d1d06 0x209c4e782090d86)))))) (q (q (q (q (q (w 0x18c40ba408387f2 0x2b0409281230d4e 0x20c02e87231612 0xfe40ca85870b5a) (w 0x5d475a902a80bb 0x5ec63185a50c62 0x1ec4608aed0f46 0x1cc02e8c8d0ab2)) (q (w 0x13fc30d846707f2 0x2974718882f0ff2 0x6e40dd80090036 0x154046405d80c2) (w 0xc8419188c7024e 0xd6c2fb823d0db6 0x223c42583e70d86 0x6e402e88b3117e))) (q (q (w 0x297403081bb0346 0x6e004882b0036 0x15600486e311f5 0x176353899d165d) (w 0x162429f8063081e 0x20c43b080f10b0e 0x119c416881b10de 0x1884621842d15aa)) (q (w 0x3b7441787c900e2 0x2d2c64640618012 0x1544c2888d00c2 0x5c0dd8d0b04c2) (w 0x206c43787f9006a 0x310c2168467105a 0x20bc3e480710c42 0x5e004801b1dba)))) (q (q (q (w 0x14ec20785a500b9 0x1b8c4bd889f1172 0x310c21680170d12 0x1f2401a807101e2) (w 0x20b440d886f105e 0x6c31084671dba 0x14c4c040178012 0x2437080170037)) (q (w 0x2439c80091d12 0x1564fe8934802f 0x1e2477689972131 0x1b84004405d821e) (w 0x18e11a834880c3 0x423202ac0551309 0x22e40d0806903d2 0x186c4c280550262))) (q (q (w 0x1a6004894b12fa 0x24d4039c3ed0c79 0x16841d38ed1113e 0x2e2c2b984c480f7) (w 0x38c39784990a22 0x24d2041c5cd11ee 0xfe43f480831da2 0x25e408488cd10b2)) (q (w 0x26f44008135032a 0x1e743b0807b00e2 0x240348e311062 0x1ca03dc0170b42) (w 0x27c40c40738b42 0x1dc04589c90706 0x26442c85111182 0x168437e8073126a))))) (q (q (q (q (w 0x245768577038a 0x233c1d7849880e7 0x419c2e681fd0bd6 0x95c5a382eb12f2) (w 0x1cc4608157126a 0x42340e2857715da 0x38c4418878300f6 0x5c00480690dfa)) (q (w 0x8442d893480e7 0x86004897b12fa 0xc14474822d1209 0xacc16d86cf16e2) (w 0x24d442c83e700ba 0x6840cf889f0212 0x26f417a8197026a 0x186c2ab802100e2))) (q (q (w 0x20c43ce87830ec2 0x22e44a5897d1c62 0x13c449f405d8012 0x1eec3df802508b2) (w 0x4dc020842b2042 0x1e0c3b0861b08e2 0x1f2441389cf0f3a 0x40403880f9105e)) (q (w 0x960048e311062 0x1444053800f012d 0x283c012819f10b2 0x23dc39786a1093e) (w 0x15dc23381dd07ce 0x22e402e908d0042 0x5c4bd806900e6 0x1aca007c97d1296)))) (q (q (q (w 0x8400789350736 0x1cc45c805d0202 0x25f400b897b00d2 0x2437080091296) (w 0x564e78014801f 0x6c00486e3001d 0x3c39c8008801f 0x18a43898984801f)) (q (w 0x24371800f12f6 0xd44ea889e802f 0x26144bd80171d12 0x25ec4c2800b0012) (w 0x3a005c053001e 0x119c1b340178d72 0x25e200dc97b0c52 0xbc434e8615089e))) (q (q (w 0x24358897d1296 0x6e4bd801b1172 0x41f40e081091329 0x6ec4bc889f1656) (w 0xfe44bb8919006a 0x119c45c88591d7a 0x1ecc766876112f6 0x3b7441888270736)) (q (w 0x2c00b800f0036 0x68449640218012 0x1d844e785df0042 0x3c476e8831104e) (w 0x5c1fe839b0036 0x2c004800f08ce 0x68c82d81368017 0x3e08889f10b1e)))))))) (q (q (q (q (q (q (q (w 0x2e00486e30015 0x2200bc51b10c5 0x1b84005401b9d12 0x24371887d0012) (w 0x862bf856e8017 0x41f4311850f0031 0x4cc01c81068033 0x9637488310ec2)) (q (w 0x25ea01ac05512ed 0xe649a8985103e 0x4cc08380250005 0xe37488310ec2) (w 0x25dc42c871101c9 0x1064b288b9113e 0x160c42c82d513b1 0x4c44bb405d9cba))) (q (q (w 0x9e47ea800280d3 0x1d1437488310f66 0x1ce0dd878d0e6a 0x1cc00ec01d04d1) (w 0x16140dd8107004a 0x2437488310f3a 0x9e47e9800280e7 0x1d1437488310f66)) (q (w 0x9400e878d0e6a 0x20c43ce8585020e 0x102001c0090dd2 0x6dc3748831129e) (w 0x1cc00180090342 0x15242d9400392f6 0x25e4628879f0b16 0x426409b80371b9a)))) (q (q (q (w 0x1e343c482630e66 0xf5c315401d91b2 0x13445c801d0722 0x25dc0dd8e5d10b2) (w 0x259444f858303d2 0xc08080f90de6 0x1d844bd8985129e 0x20bc3fc88310ed6)) (q (w 0x24374882d1036 0x198c3e687168007 0x42435d823d2096 0x4cc1ea82bf071e) (w 0x1ecc0dd8ec50ca6 0x20b440d88310ec2 0x7616f80090dd2 0x261400e80691171))) (q (q (w 0x960d08cb4803b 0x4c444f805d12ed 0x22e400e80ff0de6 0xb7c4bd8985004a) (w 0x1fe440d80390006 0x20c4417882d0f66 0xe004800b0dd2 0xabc4fb401d80da)) (q (w 0x396c1ea862b071e 0x96004897b07fa 0x6c4b285bd0b31 0x25ec4c28981004a) (w 0x25f4001800b003a 0x3bcc5a181748007 0x183c4bc85cd0ff6 0x1bcc30087131302))))) (q (q (q (q (w 0x25ec4b289850037 0x2c004894b0006 0x37346c0840e8007 0x7631782210b9a) (w 0x966c086a70701 0x8f434f857102d5 0x243718002806f 0xe60fe87ea8007)) (q (w 0x25dc4a781e9113d 0x2437486531062 0x24d44c0839705ce 0x6c423881f1cb6) (w 0xc9c001828d075a 0xcd40048d0b0016 0x146406640038012 0x1060fe8ca28037))) (q (q (w 0x1ac44f836f10b1 0xe3c1cc82af1172 0x18747d583fb020e 0x6ec004897d1296) (w 0x1763168712809b 0x22e41b78ed510b1 0xe3c1578329211a 0x6ec7d5804d058e)) (q (w 0x1e0c175897d1296 0x2430e86e91062 0x4c4057848e809b 0x1344bb81e9149e) (w 0x187437488310f66 0x45c47d805d1302 0xc9c0018009075a 0xe00580091a16)))) (q (q (q (w 0xcd2026c06b08c1 0x32001c0090006 0xb8c7ec818b02aa 0x8740928079017e) (w 0x70c1f286b10686 0x7dc5d2859e80bb 0x24370800280d3 0x3c2c5d880388007)) (q (w 0x273c418879d072a 0x7403f4039904e 0x2c4b2897b126a 0x1ce0018a5d113e) (w 0x194c31580390c49 0x26044bc860f0dd2 0x297444f8037003a 0x18bc03980030736))) (q (q (w 0x2c4be897b12ca 0x236418940398012 0x273c23b87f902de 0x1ba41e98827105e) (w 0x25e43bb86650c1e 0xe401b801d1302 0x227c039839b0376 0x2c4bd897d12ca)) (q (w 0x76004800314ba 0xde0128aed0019 0x1b8400486e30039 0x744034401d8012) (w 0x22e401cc96512ee 0x13940064069926a 0x1abc6eb89e305a6 0x1ac442d40738aee)))))) (q (q (q (q (q (w 0x24d4036801d12ee 0x1dc030897a80ef 0x1ca030c0090dc6 0x1ce45c908d038a) (w 0x35ec24b85691469 0x216203bc1f30442 0x183c28a83d31472 0x1ee1cd80090cca)) (q (w 0x17346e6843b1ddd 0x1bf4317807b12f2 0x25dc4c080610006 0x14c0058965003a) (w 0x10dc33e4061937e 0x125c03b83a90022 0x1840f985210442 0x2c4b280030dfa))) (q (q (w 0x2400e805312ee 0x15640fe84388023 0x1e7447f8f0b1342 0x7641389cf1062) (w 0xfe44708d8b0019 0x2592030c5a11582 0x25e2039c00b00e6 0xe6c00482211c2e)) (q (w 0x44001898100da 0x1ba203bc00b12ca 0x1a4004861d20de 0x16a4005800300e6) (w 0x1e82034c01100ee 0x2162039c39b0342 0x7740f2889f009a 0x1d8403989350b32)))) (q (q (q (w 0x1a437488310f66 0x4400180770c3a 0x136004800b12ca 0x2b0c32982930891) (w 0x273c3d9839b0376 0x20c43ce8f0b104e 0x81400486170dd2 0x25f4110897900da)) (q (w 0x2b32034c9651302 0x16443e88c672132 0x1bfc33785b30b72 0x3f7c31f89190d22) (w 0x209c41787610ff2 0x25e430b86e91062 0x25944a5897d0442 0x1a40d180091302))) (q (q (w 0x404254843280d3 0x20042ed8627002a 0x1e5c10288350cca 0x209c3ff88310f06) (w 0x1874374882d1036 0x6ec7d540158012 0xcb2039c0090736 0x1e7400489bf0082)) (q (w 0x2430e86e91062 0x20641de8d128083 0x103c4ca80c50b4a 0x2164576801b00ba) (w 0x22e40e186b107ce 0x1d844b28c6100bb 0x24d430e86e91062 0x17203bc38f0012))))) (q (q (q (q (w 0xe3c03b83291daa 0x259400a89790082 0x25f439b8a5d113e 0x1cc49a87831296) (w 0x1a430e86e91062 0x2c02689770012 0x2437180110006 0x10f40ba400390fa)) (q (w 0x461cd8c2a8017 0xe00486e30005 0x26043938a590c8d 0xd84233809304da) (w 0x18544bc4015847a 0x54020c00912ca 0x1364bd86010006 0x1c9c0908dd108c5))) (q (q (w 0x138440e89810056 0x25ec001844f107e 0x183c4bc402b809a 0x1f44b2404d8012) (w 0x186c0268003103a 0xae004802b0d62 0x13640e857d1309 0x20744c083a912f5)) (q (w 0x227c644885880bb 0x10b45ae8361018e 0x441cd87ab07a6 0x2612034c0030cca) (w 0x25e43588069144a 0x1b4449a4069903a 0xac001881d00d2 0xd84025402b80ba)))) (q (q (q (w 0xc4bd80510097 0xbdc001402b8056 0x24371802a80bb 0x1a604488b88057) (w 0x5413780111245 0x6a44bc8361047a 0x18bc049839b00d2 0x226c6be40118006)) (q (w 0x17413680330e4e 0x444c28361047a 0x4600180930c5e 0x213c052803d1171) (w 0x4a443b86fd0736 0x244c083fd0006 0x393c4ab8cb2802b 0x162c49385670732))) (q (q (w 0x6a484385b70b72 0x21dc00a8e771172 0xc1b089790252 0x1744c084ff047a) (w 0x209c3ff88310f66 0x24374882f0ff2 0x25f400889650082 0x14402580028023)) (q (w 0x17bc01580030022 0x24d2008c0090dc6 0x440018053041a 0x243a008c009137e) (w 0x173c77e401586ca 0xb4c704895b0792 0x31147f88b9b0e2a 0x227c1cc8df707aa))))))) (q (q (q (q (q (q (w 0x1bcc49a8d030102 0xce1c280088057 0xf6001804d1301 0xf543d98e5b0055) (w 0xe64374874d1062 0x45c040889f036a 0x2614004898100da 0xb0c70f402b903a)) (q (w 0x1db42208b570a72 0x230425089950186 0x1e840d48033023e 0x309c322838f07ee) (w 0x259427f8f2b0cc6 0x1ecc2c186b100a2 0x397442c81d31062 0x1fe4379882d1036))) (q (q (w 0x261447d86e9105e 0xc40e80090022 0x346472b8f468083 0x397442c81d30082) (w 0x20b43ce87f91036 0x160c3748831105e 0x1ac4001881d04c2 0x244c288fb0de6)) (q (w 0x3462020c02b0022 0xe647d5404b80a2 0xac47d8041036a 0x26140048011103a) (w 0xd441fb89b08057 0x1c9c0ba8a4d0092 0x28c4387802f0dba 0xc0eb8b5d1216)))) (q (q (q (w 0xbe01589850aea 0x1a0c52282051a31 0xcc3438c850336 0x36b47088c01055a) (w 0xbc44f8399149e 0x15d401e804d05d6 0xc01585a900aa 0xae4c280090022)) (q (w 0x2400882e91c0d 0x2592017c02b0736 0xc0948877125e 0x6a44be80090022) (w 0x10f44fd87508067 0x74c04781410e4e 0x15c424c8404807b 0xfe44ca8aed0942))) (q (q (w 0xcc45c811f03a6 0x26040178859007a 0xbe001802b113e 0x209c017891912f1) (w 0xe6c00480110dd2 0x2274781402f8056 0x1b201ec1d506ba 0x1282017c81d005e)) (q (w 0xfe44ca83ff00ca 0x1ecc40d876d1cd6 0x20b442c811f1182 0x233445c88491062) (w 0x259401986e91f56 0x35cc1cd897900a2 0x1bf4004801107fa 0xc40e889f0056))))) (q (q (q (q (w 0x315a019c02f0d62 0xb5c17c85590cf2 0x1c9c0678015121e 0xf9c3b6813f023e) (w 0x7541ae86b10fde 0x259427f80090dd2 0x56001881d007a 0xaf4021801d1dd9)) (q (w 0x95421685f112f2 0x3fac5fc8ce51d36 0x5442c82ed00de 0x1e743e4881b1d4e) (w 0x20c4417882d0f06 0xf44b286e909fe 0x240088033126a 0x207444f802b12fa))) (q (q (w 0xb4a00ac02f0006 0x36cc29a801d9846 0x1e4c008402f8aee 0x109469440338736) (w 0x9fc70e83af02c2 0x120452680b30092 0x1b7436c82d30fce 0x14d4485870f0e4e)) (q (w 0x1446d98447005e 0x15dc216803312f2 0x4400486e716ba 0x227c0eb802b0dfa) (w 0x542d48281126a 0x132c37440158006 0x24001812910ee 0x26fa017c0150056)))) (q (q (q (w 0x321200cc0090032 0x14400c40339b66 0x2604001802f103a 0x15647c388588033) (w 0x24643d58a610982 0x260400c8979040a 0xac00a83a50022 0x66001802f103a)) (q (w 0x1d2419781650e09 0x1eac3d78a3b139e 0x13040d8850300de 0xbac0158015074a) (w 0x14c403a403d8022 0x156439385350282 0x273c2f58705088e 0x2af43d581fd0cc6))) (q (q (w 0x106001840b148a 0x1fa40c785530065 0x22e408f83f90b42 0x26fc2e680410336) (w 0x259401e885903c2 0x95c175897900a2 0xff4017881d0032 0x1bf400880030012)) (q (w 0x660158015074a 0x6743b68f1f1171 0x348c42c87ef032a 0x259437484ff119a) (w 0x1ac43cb897900a2 0xd74140856300da 0x440018019126a 0xac00a83a50012)))))) (q (q (q (q (q (w 0x3e74430800c802b 0x1b8c00a401995c2 0x12c2df40158012 0x5430b86210006) (w 0x3672001c0110012 0x2a12004c003078a 0xcf2008c6e70dc6 0xc1e28a310dba)) (q (w 0x460018010802b 0x260c37280cb1349 0xa62008c0030022 0x6a476c402b8006) (w 0xc18f833a805f 0xf60018c8a8067 0x24ba020c003077d 0x28dc00840438352))) (q (q (w 0x1c0443e40118006 0x70438d40498006 0x2140ba404b8006 0xc1e0404d80f2) (w 0x14e001833680a3 0xce202ac0030675 0xc1a9405d8006 0x1a6001833c80cb)) (q (w 0xc6a037c003067d 0xc1dc40738006 0x1de00183c280eb 0x1ee203cc0030d59) (w 0xc572407b8006 0x1fe0018aee80fb 0x2bd2041c0030d8d 0xc57c40858006)))) (q (q (q (w 0x22e00188708113 0x28ca046c0031159 0xc589408f8006 0x24e00183ce8123) (w 0x23f204ac0031641 0xc00240978006 0x26600181f0800b 0x2562000c0030001)) (q (w 0xc468409d8006 0x28600183dc813f 0x2a5a051c00316bd 0xc4d740a58006) (w 0x2a6001831c814f 0x1d8a055c003146d 0xc13940af8006 0x2ee00182828167))) (q (q (w 0x304205ec003043d 0xc50040bf8006 0x30e0018bf68183 0x4ea062c00317fd) (w 0xc12540c78006 0x32e00183568193 0xdaa066c00306b1 0xc3e740cf8006)) (q (w 0x34e00183b681a3 0x86206ac00304b1 0xc06d40d78006 0x36e001820e81b3) (w 0xa206fc003042d 0xc32e40298006 0x38e001835481c3 0x1942072c0030421))))) (q (q (q (q (w 0xc34240e78006 0x3d6001884c81e7 0x1fb207cc0030e15 0xc12740fb8006) (w 0x406001890881ff 0x25ca001c00311d5 0x26e205fc87b017e 0x2f7c123410397aa)) (q (w 0x37e06f8054820b 0x2be05780f302e9 0x3465d7816d01a1 0x266a083c085044d) (w 0x89a085c0111a32 0x5dc0808069054e 0x19406a41018022 0x44083805481ab))) (q (q (w 0x221c538839c80ab 0x250c06b888a820f 0xd24082805c821f 0x334039803b013e) (w 0x40436e8dc6813f 0x34e069857703ba 0xb4a057c0ff015d 0x29a07fc53b086e)) (q (w 0xfbc010800d0b46 0x2d0a010cd03012a 0x18a049c1750126 0x18e071807307ee) (w 0x211c07288ef00dd 0x8ec1a68349008e 0x1cc06f809d0126 0x3ca031c06301c6)))) (q (q (q (w 0x38c3b8808711de 0x5d402388ee80df 0x38c039803300a6 0xfe4072806f1702) (w 0x8f41a68349108e 0x14ec76585708067 0x1cc0194047933a 0x2cc057403381c6)) (q (w 0x38c01985cf00c6 0x383443d40338022 0x12142fa8f5680a7 0x27a4297902d08fa) (w 0x26044b2834913ce 0xc409080c7108e 0x30c05e8055010a 0x21f401980730196))) (q (q (w 0x7b2031c6e30063 0x51c04880d1015a 0x211c03189b512e6 0x2f402a80850242) (w 0x35c065807f01ce 0x12a031c03300e6 0x38ba025c525009a 0x152018c03100c6)) (q (w 0x18e07380fb01a2 0x1bc402986431112 0xc401d80cd0056 0x62018c03300e6) (w 0x75c0278971002e 0x1a8407d405395e6 0x2142598f73108e 0x32c06180e100aa))))))))) (q (q (q (q (q (q (q (w 0xc42d4805300e6 0x18b407d406f8066 0x38344da883b092e 0x1bc05f86af001a) (w 0xcc0188af300a6 0x36a484840318022 0xc6018887b1112 0x2632029c6e30001)) (q (w 0x2fea037c98f1b52 0x2a42b884370a2e 0x18b41fa8025006e 0xc201bc3f900e6) (w 0x3a24008803300a6 0x36a402c89b880a7 0x26d401589b6810f 0x9140054087810e))) (q (q (w 0x2e3168ef908fe 0x1f94633876b099d 0x1f7c4f88b390ab6 0x333c4eb800b0896) (w 0x16c29280e901da 0x34544f68865000a 0x6ec50b87bd1f92 0x25744cd89ad010e)) (q (w 0x42c781111b52 0x2e00880330062 0x18fc71184c904ed 0x1ff44f88c9f1a9e) (w 0x1d7c3b089cd0f62 0x6ec2c7800b0eae 0x26b404380310002 0x440198da912ba)))) (q (q (q (w 0x9343028cb08017 0x81c011822d134a 0x42404c8e1d006e 0x1cc50b8acd18c2) (w 0x1ac0b1895d1336 0x36a4460804b10ca 0x932011c0110066 0x1a413c81fd0576)) (q (w 0x2d6c5c2838f0726 0x1d7c3bf87b119d2 0x1ac17480230eba 0x2314460804b10ca) (w 0x6ec03981630016 0x36a44d680310002 0x2e0088033010e 0x319a011c58f1565))) (q (q (w 0x9409e800d093e 0x18b42c68541162a 0x333c7228a910d3a 0x41d080130ac6) (w 0xfe400880330376 0x158c1d08023118a 0x26b44ae800b1152 0xc400081bb1b52)) (q (w 0x2e0088033010e 0x2f421e80471701 0xcc039809d00aa 0xfe401188c28027) (w 0x229c04f85630742 0x2c4da80cd0026 0x4a41fe81bb0002 0x14c04386fd0062))))) (q (q (q (q (w 0x152005c0110066 0x2840c180239702 0x250c032807d012e 0xcc03985231b52) (w 0x94005806e804b 0x2e018812900a6 0x259c01886e50001 0x25c40298973003e)) (q (w 0x2e00880330016 0x35e401681871701 0x27402a80bd07ee 0xcc0668073014a) (w 0x371c357801c803f 0xfc444b401d8aee 0x79c4df82251386 0x166401883fd0252))) (q (q (w 0xde0058061003a 0x1b3415482ad00d1 0x1b7c18486a3008f 0x1abc7d78d7b1442) (w 0xdc29080ab00e6 0x166400e806103ce 0xff400580310252 0x1b2005c0ab0806)) (q (w 0x2c012801d8dc6 0x25ca005c0310252 0x2c05580258b7e 0x212c42480dc8017) (w 0xd2402182d7059a 0x31c0168c651966 0x27415a8469108e 0x7f415280bd00aa)))) (q (q (q (w 0x30c065807f01ce 0x119c46b802900e6 0x209c4e788310f06 0x4401981631dba) (w 0x21dc04080c50e72 0x1a3c447402d903a 0x31463284cb182e 0x1d3417082d9011a)) (q (w 0x1fc073838f1966 0x235c01488770196 0x1fe441389cf08ce 0xcc0088edd105e) (w 0xb640e802d0e72 0x158c72880791151 0x163c3728ab3134a 0x23440e80c5016e))) (q (q (w 0x39c70688c5071e 0xa403980cb00fe 0xc4055888a8063 0x12016c00b005a) (w 0x3c50b88bd0bb2 0x1ffc23380f10002 0x1fe441289cd104e 0x1d8409b80eb105e)) (q (w 0x26f40388edd1062 0x4401980290016 0x25dc50d88ba8063 0xcc76e88310ec2) (w 0x3642658030806f 0x3c401b8001001e 0x2734418876108ce 0x3b7441787f9104a)))))) (q (q (q (q (q (w 0xcc008802d0016 0xf42ae848a801f 0x10844868a171316 0x1fe43e480f10002) (w 0x1d8409b80eb105e 0x20c43c18ca100e2 0x119c46b89bd1dba 0x319474480110066)) (q (w 0x94c0fe8069071e 0x3c0108e1d045a 0x1e0c4e781370212 0x3b7441888270ec2) (w 0x2c038846711ae 0xcc0148073005a 0xb64761400f8022 0x221c64f863f1222))) (q (q (w 0x13d43bf87b10ffa 0x10843ae875f0ec2 0x26e430c8d15025e 0x26b44cd895d118a) (w 0x44019800100e2 0xc6044809e8043 0xff401080cd003e 0xcc01480730252)) (q (w 0xde01580588043 0xdc01080ab131d 0x9c6cd86308043 0xfe4039902b15da) (w 0x161c72240278022 0x22a43ee86d50e42 0x333c34e8027162a 0xfe401b84671372)))) (q (q (q (w 0x4401980010042 0xf600f809e804f 0xdc09483fd004e 0x9e019802107f2) (w 0xfe4013803d131d 0x4a400780370042 0xcc00583fd005a 0x43a010c01d001f)) (q (w 0x8600780210156 0x25c041831903f1 0x444a1807d0166 0x3340398030804f) (w 0x8c03e402d8066 0x334094802d007b 0x33a016c03300e6 0x281c04f80970306))) (q (q (w 0xcc066807307f2 0xdc013801f005a 0x3c0108129003a 0x18d2007c00b08ce) (w 0x415200fcb550076 0x260437289a30076 0x16ec00c400f801e 0x21400b80e11442)) (q (w 0x42440398af30196 0x227a010c00f0156 0x27741ea8dc71052 0x3d8436640278e46) (w 0x278c29d84bb1406 0x6401385bb0cfa 0x6646e80170d3a 0x26fa013c2d710cd))))) (q (q (q (q (w 0x1ecc23388d70032 0x840148edd1062 0x3c41d89850016 0x6637180110066) (w 0x2482016c0ab1995 0x8b41218ce3004e 0x161c36986d5161e 0x362c3918a03001a)) (q (w 0xcc46e869d00e6 0x1a47bc8864804f 0x18642bb80510ad6 0xde00880331336) (w 0xe8420082d7008d 0xa403980371152 0x16a441d81030156 0x5e46e80170d3a))) (q (q (w 0x219c1628a1900d1 0xfc442380171f5e 0x1dfc3d8802707aa 0x1d5c3ae875f139a) (w 0x3af446281111a2a 0x18644c1802d0d3a 0x1c405580191336 0x1cc007800b0042)) (q (w 0x5e00880330052 0x19403e80d50045 0x4a4055801d1286 0x8400b803300e6) (w 0x18d4375400f801e 0xcc00880178076 0x3c23384030033 0x7c4b9400b8016)))) (q (q (q (w 0x3e019801110f6 0x184c304803b1325 0x76008803318be 0x1e05180071169) (w 0x32c0738e510115 0x31468586e310fa 0xad45f5401f80e6 0x25e4010c0f50196)) (q (w 0xcc039800b10fa 0x7c011c6e30022 0x32c003401f8dc2 0x222c31d8b431422) (w 0x1cc01586f30176 0x1e01980110b9e 0xcc03980cb00c5 0x158c1d08406804f))) (q (q (w 0x4c04f886907aa 0x220443f888b019a 0x1ac400380c5004e 0xcc01482eb07fa) (w 0x38ac39040078022 0x27a4423808b0a9e 0x2147288c9b01a2 0x3e407380db00aa)) (q (w 0x222c06180cb00fe 0x7c00780070076 0xcc00586b100e6 0x12d46db9026800f) (w 0x384442286f312b6 0x2892007c0110aea 0x8c062401f8022 0x1c00586b1003e))))))) (q (q (q (q (q (q (w 0x4451280c4803f 0x9e00f80b88047 0x66c43287751189 0x30ac3d587a11912) (w 0x22a44d2800d0742 0x3834357804f1336 0xb6008803315e6 0xb4445803b1105)) (q (w 0x7c05f8023004e 0x1e003800b0d62 0x4400fc00112ed 0x9e37180238066) (w 0x4c018402d800e 0x26e40398031819a 0x1c016812907fa 0x3ec40ba40378066))) (q (q (w 0x120c242843d086e 0x2d0c297804d0036 0x1bcc2e7863b0176 0x6e00880330056) (w 0x250400482a9044d 0x260088033002a 0x5fc46c8e23029d 0x1d9c3ad87f9094a)) (q (w 0x1ea43d687b101ee 0x163c1758ec51602 0x14d200ac0330222 0x271a021c89b01fe) (w 0x4440838ce3025a 0x139c05a40478066 0x1a9c2868c1f0e46 0x16c021848d08b6)))) (q (q (q (w 0x7ac00a83d5008e 0x33c4432801b0bde 0x1ac40bc858f0222 0x4a417583fd003a) (w 0x266c4d6898f0052 0x1bcc00488a912ba 0x5600880330056 0x7446f8be71fb5)) (q (w 0x1364084876e808f 0x11c13c837b027a 0x1ac282810700ae 0x17bc00d886503de) (w 0x4a41fe801d0d62 0x266c4d6898f0052 0xfe437980091152 0x44019802b118a))) (q (q (w 0x26943da80428013 0x5446283f90012 0x1a2004c02b0d62 0x1d7c0fe87b1091e) (w 0xbac00e8137177a 0x2401b40158066 0x1c0058023005a 0x25cc01589748013)) (q (w 0x3a2a004c02d0012 0x2c6c3d480050ece 0x163c00582eb1d8a 0xcc00880010222) (w 0x80404d829a8037 0x1d543a3874b0f56 0x13cc27d8c4b1d86 0xcc332841f05d6))))) (q (q (q (q (w 0x33945748d4e806f 0x6c1ec83d7006e 0x33c400a805f00ce 0xbac00e858f0222) (w 0xa4249841f00e6 0xcc00586650002 0xb2c2ea401b8022 0x1fe465284cd1226)) (q (w 0x1ec43ff877d1036 0x743d587ad0f5e 0x2c33280010926 0x2bfa000c0110066) (w 0x7f415f82bb1516 0xdec1cf806904f2 0x43d08409071e 0x26b44cd895d0036))) (q (q (w 0x2401682eb003a 0x1c01480730016 0xff401880110066 0x2437e80070252) (w 0x228200dc03300e6 0x263c0668013100a 0x1c094801b130e 0xcc0058009005a)) (q (w 0x33402e40138022 0x43d0838f00e6 0x25b44b389730376 0xb4004801312d2) (w 0xcc003800b05d6 0x293c4c240018022 0x18ec35489a88013 0x2400780770116)))) (q (q (q (w 0x1b8c0088033130a 0x2c4000800b0d62 0x1c00081290d62 0x3e05580250016) (w 0x1b6400683af1851 0x371c3878a3f1ac6 0x208c401400d8aee 0x260c4bc800d113e)) (q (w 0x36008803307fa 0x1ac400686e30161 0x3c00080070252 0x92000c0ab0016) (w 0x2c35880010032 0x1e00889788003 0x21f47d5838f01cd 0x364c180330052))) (q (q (w 0x424728802f1349 0x39c05e88c50116 0x1b8c71780cb00fe 0x314015881d001a) (w 0x3e03980010016 0x38b40b3895d0009 0x4e461d86e3021a 0x1fdc3d08a17026e)) (q (w 0xbac17287af0eba 0xcc00080710016 0x8c0858e87000b 0x1ac4014800f002e) (w 0x4400084670016 0xad4616400f8066 0x222c4cd80cb19ca 0x13fc039800d0dc6)))))) (q (q (q (q (q (w 0x4175801d103a 0xcc008800b001e 0x3d7c0fe80a4801b 0x21fc441866509fe) (w 0xec31a8b551102 0x423386b1001a 0x44019800b001e 0x266c0dd8004801b)) (q (w 0x9c0088023131e 0x2c3588017001a 0x44019800108ce 0x2340659090800b) (w 0x2e52006c0c5149e 0x21f406180f503fa 0x2c0038665003a 0x3e0198005001a))) (q (q (w 0x1b8c44580211335 0x14005800d001e 0x36008803300e6 0xe3c06c80ef113d) (w 0x252c0048dad0006 0xcc4be8029130a 0xfc04c40039306 0x544088b71194a)) (q (w 0x26f441887b30f06 0xbac00e8e311296 0x1c038802900e6 0x4002800d0006) (w 0xe4c180330016 0x36b406c81110029 0xa403986e31372 0xa003c03300e2)))) (q (q (q (w 0xb3403c40098dc6 0x71470e81930202 0x44446283f90b42 0x1cc2bb80150212) (w 0x23ca007c0330052 0x1142af84a31316 0x2c1c308894d01fa 0x199400788a90742)) (q (w 0x244d6899b12ba 0x340388003000e 0x2c175801d0052 0x4401980050002) (w 0x2c35880188007 0x6001800108ce 0x408786e30091 0xcc008801f0007))) (q (q (w 0x2d3c03a805c800b 0x1cc002837f00ca 0x32445140078002 0x172004c0111272) (w 0x3603980650822 0x2692002c6e30009 0x158c03d80c10712 0x19406488a9011e)) (q (w 0x144a1898f1336 0x4005800700e6 0x19401e40058022 0x4a400089350072) (w 0x142d480730006 0x3400440078066 0x1a004c0010016 0x36f442c40078dc6))))) (q (q (w 0x2403e80410212 0x449a803500ca 0x20c43b088270b52 0xc00280071c62) (w 0x12003c6e30016 0x1ac400181290162 0x338a004c0070016 0x219411682ed0356)) (q (w 0x1940208bc51722 0x244b9807100e6 0x250c06988a91306 0x740018005000e) (w 0x2ac01980010016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h59 h64 h74 h91 h106 h107 h108 h122 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,Z896,(R Z1627 u28 28),Z2647⟩,⟨⟨Z178,Z3932,Z178,Z178⟩,(R u85 Z1064 85),(R Z1868 u108 108),Z2795⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,Z1220,Z2029,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z751,(R Z4129 u107 107),Z751,Z751⟩,(R u85 Z1478 85),(R u106 Z2373 106),Z3514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,(R u37 (R u1 Z1666 1) 37),Z2667⟩,⟨⟨Z285,Z3952,Z285,Z285⟩,(R u85 Z1105 85),(R u37 Z1906 37),Z2839⟩,⟨⟨(R u91 Z546 91),Z4042,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u121 (R u91 Z1274 91) 121),Z2054,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z783,Z4149,Z783,Z783⟩,Z1516,(R u127 Z2418 127),Z3598⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z979 91),(R u106 Z1755 106),Z2689⟩,⟨⟨Z333,Z3976,Z333,Z333⟩,(R u21 Z1145 21),(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4075,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R u91 Z1372 91),(R u59 Z2189 59),Z3341⟩,⟨Z805,Z1543,(R (R Z2482 u108 108) u128 128),Z3652⟩⟩,⟨⟨⟨Z150,Z3913,Z150,Z150⟩,Z1027,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z402,Z4000,Z402,Z402⟩,Z1193,(R u101 Z1996 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1428 91),Z2343,Z3439⟩,⟨Z821,(R u127 Z1583 127),Z2583,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R (R Z1631 u28 28) u64 64),Z2654⟩,⟨⟨Z182,Z3936,Z182,Z182⟩,(R u85 Z1073 85),(R u37 Z1879 37),Z2799⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1224,Z2042,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z765,Z4134,Z765,Z765⟩,(R u85 Z1490 85),Z2383,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,Z933,(R u101 (R u65 Z1703 65) 101),Z2677⟩,⟨⟨Z289,Z3958,Z289,Z289⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u127 Z2850 127)⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,Z1305,Z2058,Z3318⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,Z1527,Z2435,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z1761,Z2693⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R Z2907 u128 128)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4080,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R (R u91 Z1389 91) u123 123),(R u37 Z2285 37),Z3395⟩,⟨Z809,Z1547,(R (R Z2486 u108 108) u128 128),Z3658⟩⟩,⟨⟨⟨Z156,Z3918,Z156,Z156⟩,Z1037,Z1822,Z2766⟩,⟨⟨Z406,Z4004,Z406,Z406⟩,Z1199,(R u101 Z2000 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z695,Z4106,Z695,Z695⟩,Z1432,(R u106 Z2356 106),Z3462⟩,⟨Z825,Z1587,(R Z2591 u122 122),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z920,Z1644,Z2659⟩,⟨⟨Z186,Z3941,Z186,Z186⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2803⟩,⟨⟨Z519,Z4031,Z519,Z519⟩,Z1228,Z2046,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z774,Z4139,Z774,Z774⟩,Z1501,Z2391,Z3528⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1728,Z2681⟩,⟨⟨(R Z295 u69 69),Z3964,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,(R u101 Z1932 101),Z2859⟩,⟨⟨(R Z587 u44 44),Z4066,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 (R u106 Z2100 106) 121),Z3323⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,Z1533,(R Z2457 u44 44),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1012,Z1773,Z2697⟩,⟨⟨Z371,Z3987,Z371,Z371⟩,(R u85 Z1170 85),(R u37 Z1969 37),(R Z2911 u128 128)⟩,⟨⟨Z645,Z4087,Z645,Z645⟩,(R (R u91 Z1393 91) u123 123),(R u101 Z2311 101),Z3418⟩,⟨Z813,Z1551,Z2541,Z3665⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,Z1041,(R Z1842 u44 44),Z2771⟩,⟨⟨(R u65 Z447 65),Z4011,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1205,Z2017,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z719 u74 74),Z4110,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1438,(R u106 Z2362 106),Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 (R u91 Z1592 91) 127),Z2613,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3828,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R Z1655 u128 128),Z2663⟩,⟨⟨Z247,Z3946,Z247,Z247⟩,(R u21 Z1085 21),(R u101 Z1898 101),Z2813⟩,⟨⟨Z539,Z4037,Z539,Z539⟩,Z1234,Z2050,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z779,Z4144,Z779,Z779⟩,Z1512,(R u127 Z2411 127),Z3568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,Z1750,Z2685⟩,⟨⟨Z305,(R Z3971 u107 107),Z305,Z305⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R Z2880 u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4071,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1337 u74 74) u122 122),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3328⟩,⟨⟨Z795,Z4165,Z795,Z795⟩,Z1539,(R (R Z2461 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨Z139,(R Z3908 u107 107),Z139,Z139⟩,Z1016,Z1791,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,Z1187,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z656,Z4095,Z656,Z656⟩,(R u91 Z1424 91),Z2329,Z3433⟩,⟨Z817,Z1561,(R (R Z2565 u49 49) u58 58),Z3689⟩⟩,⟨⟨⟨Z174,Z3927,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),Z1851,Z2791⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,Z1216,Z2024,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z724,(R Z4125 u107 107),Z724,Z724⟩,Z1447,Z2369,Z3506⟩,⟨(R u85 (R u65 Z873 65) 85),(R u127 (R u91 Z1598 91) 127),(R Z2642 u123 123),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R (R Z1628 u28 28) u64 64),Z2648⟩,⟨⟨Z179,Z3933,Z179,Z179⟩,(R u85 Z1065 85),(R Z1869 u108 108),Z2796⟩,⟨⟨Z476,(R Z4024 u107 107),Z476,Z476⟩,Z1221,Z2030,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z757,(R Z4130 u107 107),Z757,Z757⟩,(R u85 Z1481 85),(R u106 Z2374 106),Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,(R u37 (R u1 Z1672 1) 37),Z2674⟩,⟨⟨Z286,Z3953,Z286,Z286⟩,(R u85 Z1106 85),(R u37 Z1907 37),(R u127 Z2840 127)⟩,⟨⟨(R u91 Z550 91),Z4043,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u121 (R u91 Z1277 91) 121),Z2055,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z784,Z4150,Z784,Z784⟩,Z1518,(R u127 Z2424 127),Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z980 91),(R u106 Z1756 106),Z2690⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2886⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4076,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u91 Z1373 91),(R u59 Z2190 59),Z3351⟩,⟨Z806,Z1544,(R Z2483 u108 108),Z3653⟩⟩,⟨⟨⟨Z151,Z3914,Z151,Z151⟩,Z1030,(R Z1813 u107 107),Z2753⟩,⟨⟨Z403,Z4001,Z403,Z403⟩,Z1195,(R u101 Z1997 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u91 Z1429 91),Z2345,Z3456⟩,⟨Z822,(R u91 Z1584 91),Z2586,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R (R Z1632 u28 28) u64 64),Z2655⟩,⟨⟨Z183,Z3937,Z183,Z183⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),Z2800⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1225,Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,(R u85 Z1493 85),Z2386,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R u101 (R u65 Z1704 65) 101),Z2678⟩,⟨⟨Z291,Z3959,Z291,Z291⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2851⟩,⟨⟨Z567,Z4047,Z567,Z567⟩,(R (R Z1309 u25 25) u28 28),Z2060,Z3319⟩,⟨⟨Z788,Z4155,Z788,Z788⟩,Z1529,Z2437,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1001,Z1765,Z2694⟩,⟨⟨Z346,Z3982,Z346,Z346⟩,(R u85 Z1166 85),(R u37 Z1960 37),Z2908⟩,⟨⟨Z618,(R Z4083 u107 107),Z618,Z618⟩,(R (R u91 Z1390 91) u123 123),(R (R Z2299 u41 41) u61 61),Z3399⟩,⟨Z810,Z1548,(R (R Z2487 u108 108) u128 128),Z3660⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z1038,Z1825,Z2767⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,Z2009,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z697,Z4107,Z697,Z697⟩,Z1433,Z2358,Z3467⟩,⟨Z826,(R u127 Z1588 127),(R Z2592 u122 122),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1646,Z2660⟩,⟨⟨Z187,Z3942,Z187,Z187⟩,(R u21 Z1080 21),(R u101 Z1894 101),Z2804⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,Z1230,Z2047,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z775,Z4141,Z775,Z775⟩,Z1504,Z2395,Z3545⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3866,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z962 u27 27),(R Z1734 u42 42),Z2682⟩,⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 Z1933 101),Z2872⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4067,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3325⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1536,(R (R Z2458 u44 44) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1013 u28 28),Z1774,Z2698⟩,⟨⟨Z372,Z3988,Z372,Z372⟩,(R u85 Z1171 85),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,(R u91 Z1421 91),(R u101 Z2320 101),Z3427⟩,⟨Z814,Z1552,Z2560,Z3666⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,(R u21 Z1044 21),(R Z1843 u44 44),Z2776⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2019,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z720 u74 74),Z4111,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1439,(R u106 Z2366 106),Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z1595 127),Z2627,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R Z1656 u128 128),Z2664⟩,⟨⟨(R Z269 u5 5),Z3948,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1102,(R u101 Z1901 101),(R Z2832 u63 63)⟩,⟨⟨(R u91 Z541 91),Z4038,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u121 (R u91 Z1265 91) 121),Z2051,(R u127 Z3251 127)⟩,⟨⟨Z780,Z4145,Z780,Z780⟩,Z1513,Z2412,Z3569⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z970 91),(R u106 Z1752 106),Z2686⟩,⟨⟨Z309,Z3972,Z309,Z309⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R Z2881 u64 64)⟩,⟨⟨Z596,Z4072,Z596,Z596⟩,(R (R Z1338 u74 74) u122 122),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3331⟩,⟨Z796,Z1540,Z2465,Z3641⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z1018,Z1797,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z395,Z3994,Z395,Z395⟩,Z1189,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z657,Z4096,Z657,Z657⟩,(R u91 Z1425 91),Z2332,Z3434⟩,⟨Z818,(R (R Z1579 u27 27) u63 63),(R Z2567 u58 58),Z3694⟩⟩,⟨⟨⟨Z175,Z3928,Z175,Z175⟩,(R u85 Z1060 85),(R Z1865 u108 108),Z2792⟩,⟨⟨Z465,Z4019,Z465,Z465⟩,Z1217,Z2025,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z743,(R Z4126 u107 107),Z743,Z743⟩,(R u21 Z1449 21),Z2370,Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),(R u127 Z1599 127),(R Z2644 u123 123),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,(R (R Z1629 u28 28) u64 64),Z2651⟩,⟨⟨Z180,Z3934,Z180,Z180⟩,(R u85 Z1066 85),(R Z1870 u108 108),Z2797⟩,⟨⟨(R Z481 u42 42),Z4025,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1222,Z2031,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z761,(R Z4131 u107 107),Z761,Z761⟩,(R u85 Z1482 85),Z2379,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,(R u101 (R u65 Z1692 65) 101),Z2675⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,(R u85 Z1107 85),(R u37 Z1908 37),(R u127 Z2841 127)⟩,⟨⟨(R u91 Z555 91),Z4044,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u121 Z1280 121),Z2056,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z785,Z4151,Z785,Z785⟩,Z1519,(R u127 Z2428 127),Z3610⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z982 91),Z1757,Z2691⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,(R u85 Z1157 85),Z1957,Z2892⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4077,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u91 Z1375 91),(R (R Z2192 u41 41) u44 44),Z3357⟩,⟨Z807,Z1545,(R (R Z2484 u108 108) u128 128),Z3654⟩⟩,⟨⟨⟨Z152,Z3915,Z152,Z152⟩,Z1031,(R Z1817 u107 107),Z2764⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,Z1196,(R u101 Z1998 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z689,(R Z4104 u107 107),Z689,Z689⟩,(R u91 Z1430 91),(R Z2351 u42 42),Z3458⟩,⟨Z823,(R u91 Z1585 91),(R Z2588 u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1634,Z2657⟩,⟨⟨Z184,Z3938,Z184,Z184⟩,Z1076,(R u101 Z1889 101),Z2801⟩,⟨⟨Z516,Z4029,Z516,Z516⟩,Z1226,Z2044,Z3193⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,Z1496,Z2387,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,Z1712,Z2679⟩,⟨⟨Z292,Z3962,Z292,Z292⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R u127 Z2852 127)⟩,⟨⟨Z576,Z4048,Z576,Z576⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2061,Z3321⟩,⟨⟨Z789,Z4156,Z789,Z789⟩,Z1530,Z2439,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3899,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1010 u28 28),Z1770,Z2695⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R Z2909 u128 128)⟩,⟨⟨Z621,(R Z4084 u107 107),Z621,Z621⟩,(R (R u91 Z1391 91) u123 123),(R u101 Z2304 101),Z3412⟩,⟨Z811,Z1549,(R u121 Z2516 121),Z3661⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,Z1039,(R Z1839 u44 44),Z2768⟩,⟨⟨(R u1 Z411 1),Z4009,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,Z2011,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z713,Z4108,Z713,Z713⟩,Z1436,Z2359,Z3488⟩,⟨Z827,(R u127 Z1589 127),(R Z2593 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1653,Z2661⟩,⟨⟨Z190,Z3943,Z190,Z190⟩,(R u21 Z1081 21),(R u101 Z1895 101),Z2806⟩,⟨⟨Z530,Z4035,Z530,Z530⟩,Z1231,Z2048,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1507,Z2400,Z3564⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u91 Z967 91),(R Z1737 u42 42),Z2683⟩,⟨⟨(R Z298 u69 69),Z3968,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2875⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4069 u107 107),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1325,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3326⟩,⟨⟨Z793,Z4162,Z793,Z793⟩,Z1537,(R Z2459 u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1014 u28 28),Z1775,Z2699⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,Z1180,(R u37 Z1972 37),(R u121 Z2940 121)⟩,⟨⟨Z648,Z4089,Z648,Z648⟩,(R u91 Z1422 91),(R u101 Z2322 101),Z3428⟩,⟨Z815,Z1553,(R (R Z2562 u49 49) u58 58),Z3668⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,(R u21 Z1046 21),(R Z1844 u44 44),Z2777⟩,⟨⟨(R Z455 u74 74),Z4013,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1214,Z2022,(R u121 Z3137 121)⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,Z1440,(R u106 Z2367 106),Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),(R u91 Z1596 91),Z2630,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R Z1657 u128 128),Z2665⟩,⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2837 127)⟩,⟨⟨Z543,(R Z4040 u107 107),Z543,Z543⟩,(R u121 Z1268 121),Z2052,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,Z1514,(R u127 Z2416 127),Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z971 91),(R u106 Z1753 106),Z2687⟩,⟨⟨Z318,Z3973,Z318,Z318⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,(R (R Z1339 u74 74) u122 122),(R u59 Z2187 59),Z3337⟩,⟨Z797,Z1541,Z2470,Z3645⟩⟩,⟨⟨⟨Z146,Z3910,Z146,Z146⟩,Z1019,Z1798,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z400,(R Z3997 u107 107),Z400,Z400⟩,Z1190,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1426 91),Z2333,Z3436⟩,⟨Z819,(R u91 Z1580 91),Z2579,Z3696⟩⟩,⟨⟨⟨Z176,(R Z3930 u107 107),Z176,Z176⟩,(R u85 Z1061 85),(R Z1866 u108 108),Z2793⟩,⟨⟨Z470,Z4020,Z470,Z470⟩,Z1218,Z2026,Z3158⟩,⟨⟨Z746,(R Z4127 u107 107),Z746,Z746⟩,(R (R Z1470 u25 25) u61 61),Z2371,Z3510⟩,⟨Z883,Z1606,(R Z2645 u123 123),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R Z1630 u64 64),Z2653⟩,⟨⟨Z181,Z3935,Z181,Z181⟩,(R u85 Z1068 85),(R u37 Z1875 37),Z2798⟩,⟨⟨(R Z484 u42 42),Z4026,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1223,Z2034,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z763,Z4133,Z763,Z763⟩,(R u85 Z1487 85),Z2382,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,(R u101 (R u65 Z1698 65) 101),Z2676⟩,⟨⟨Z288,Z3957,Z288,Z288⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R u127 Z2849 127)⟩,⟨⟨(R Z560 u107 107),Z4045,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1288,Z2057,Z3317⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1525,(R Z2430 u107 107),Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z985,(R u106 Z1758 106),Z2692⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,(R u85 Z1158 85),Z1958,(R Z2906 u128 128)⟩,⟨⟨(R Z616 u108 108),Z4079,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1384 91),(R u37 Z2278 37),Z3380⟩,⟨Z808,Z1546,(R Z2485 u128 128),Z3656⟩⟩,⟨⟨⟨Z155,Z3916,Z155,Z155⟩,Z1036,Z1818,Z2765⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,Z1197,(R u101 Z1999 101),Z3052⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,Z1431,(R Z2354 u42 42),Z3460⟩,⟨Z824,(R u127 (R u91 Z1586 91) 127),(R Z2589 u122 122),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1643,Z2658⟩,⟨⟨Z185,Z3940,Z185,Z185⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2802⟩,⟨⟨Z517,Z4030,Z517,Z517⟩,Z1227,Z2045,Z3204⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,Z1500,Z2389,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,Z1724,Z2680⟩,⟨⟨Z293,Z3963,Z293,Z293⟩,(R u85 Z1112 85),(R u37 Z1915 37),Z2855⟩,⟨⟨(R Z586 u28 28),Z4065,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 (R u106 Z2096 106) 121),Z3322⟩,⟨⟨Z790,Z4157,Z790,Z790⟩,Z1532,(R (R Z2456 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3900,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1011 u28 28),Z1771,Z2696⟩,⟨⟨(R Z352 u69 69),Z3984,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R Z2910 u128 128)⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R (R u91 Z1392 91) u123 123),(R u101 Z2307 101),Z3417⟩,⟨Z812,Z1550,Z2537,Z3663⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,Z1040,Z1841,Z2770⟩,⟨⟨(R u65 Z443 65),Z4010,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,Z2016,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z718 u74 74),Z4109,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1437,(R u106 Z2361 106),Z3491⟩,⟨Z829,(R u91 Z1591 91),Z2594,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R Z1654 u128 128),Z2662⟩,⟨⟨Z191,Z3944,Z191,Z191⟩,(R u21 Z1083 21),(R u101 Z1896 101),Z2812⟩,⟨⟨(R Z538 u27 27),Z4036,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1233,Z2049,(R Z3209 u122 122)⟩,⟨⟨Z778,Z4143,Z778,Z778⟩,Z1511,(R Z2408 u63 63),Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,Z968,(R u106 Z1749 106),Z2684⟩,⟨⟨Z300,Z3969,Z300,Z300⟩,(R u21 Z1131 21),(R u101 Z1935 101),Z2878⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4070,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1336 u122 122),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3327⟩,⟨⟨Z794,Z4163,Z794,Z794⟩,Z1538,(R (R Z2460 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1015 u28 28),Z1788,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z379,Z3992,Z379,Z379⟩,Z1182,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z650,Z4090,Z650,Z650⟩,(R u91 Z1423 91),Z2325,Z3432⟩,⟨Z816,Z1556,(R (R Z2563 u49 49) u58 58),Z3670⟩⟩,⟨⟨⟨Z173,Z3926,Z173,Z173⟩,(R u21 Z1052 21),Z1848,Z2790⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,Z1215,Z2023,(R u121 Z3138 121)⟩,⟨⟨(R Z723 u74 74),(R Z4124 u107 107),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1446,(R u106 Z2368 106),Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 (R u91 Z1597 91) 127),(R Z2641 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R Z1658 u128 128),Z2666⟩,⟨⟨Z284,(R Z3951 u107 107),Z284,Z284⟩,(R u85 Z1104 85),Z1905,Z2838⟩,⟨⟨(R u91 Z544 91),Z4041,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u121 Z1271 121),Z2053,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z782,Z4148,Z782,Z782⟩,Z1515,Z2417,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,Z1754,Z2688⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨(R Z612 u74 74),Z4074,(R Z612 u74 74),(R Z612 u74 74)⟩,(R (R Z1340 u74 74) u122 122),Z2188,Z3339⟩,⟨Z804,Z1542,Z2476,Z3651⟩⟩,⟨⟨⟨Z149,Z3911,Z149,Z149⟩,Z1022,Z1801,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z401,(R Z3998 u107 107),Z401,Z401⟩,Z1191,(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1427 91),Z2339,Z3437⟩,⟨Z820,Z1582,Z2580,Z3716⟩⟩,⟨⟨⟨Z177,Z3931,Z177,Z177⟩,(R u85 Z1062 85),Z1867,Z2794⟩,⟨⟨Z471,Z4021,Z471,Z471⟩,Z1219,Z2028,Z3178⟩,⟨⟨Z747,(R Z4128 u107 107),Z747,Z747⟩,(R u85 Z1475 85),(R u106 Z2372 106),Z3512⟩,⟨Z894,Z1614,(R Z2646 u123 123),Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
