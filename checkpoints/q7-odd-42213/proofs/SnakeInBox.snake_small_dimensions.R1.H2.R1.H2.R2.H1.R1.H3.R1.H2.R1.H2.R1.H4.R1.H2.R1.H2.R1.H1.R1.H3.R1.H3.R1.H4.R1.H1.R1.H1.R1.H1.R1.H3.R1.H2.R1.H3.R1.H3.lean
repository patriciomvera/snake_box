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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 8560118009301034123400) (lf 53331750412361) (lf 3162391)) (node (lf 86321394720901) (lf 132503030849705) (lf 1585320401457250336) (lf 3490145)) (node (lf 101165808427158) (lf 136901614182553) (lf 136904835899593) (lf 109961363914776)) (node (lf 123705863905425) (lf 106115691389089) (lf 17181909224) (lf 98967321215016))) (node (node (lf 11074117765) (lf 1417261) (lf 1080987069898670280) (lf 3260711)) (node (lf 82209907429036952849055752) (lf 8855301943827497320592) (lf 1892455) (lf 3457393)) (node (lf 10537361549) (lf 68723839311925) (lf 68727060930661) (lf 109961632350236)) (node (lf 55528894308389) (lf 1646725) (lf 17249034463) (lf 125356405981236))) (node (node (lf 11208417415) (lf 1433647) (lf 16980386011) (lf 3424565)) (node (lf 15944596496389) (lf 103366442524836) (lf 62129454243941) (lf 3219847)) (node (lf 8191210140627843104918) (lf 106115557073053) (lf 13503516619794991923246) (lf 125354929586206)) (node (lf 8412526040113556504708) (lf 1477237857751474246) (lf 17249018097) (lf 138551351017536))) (node (node (lf 110511187370119) (lf 35737416622121) (lf 15101321423) (lf 3457353)) (node (lf 1253527) (lf 12416622745) (lf 66528037642313) (lf 9664225296)) (node (lf 35736342700049) (lf 1581247) (lf 132506789224625) (lf 13423108168)) (node (lf 10920940892388331929608) (lf 15705260238) (lf 3252619) (lf 136352864600136)))) (node (node (node (node (lf 1204357) (lf 16107044971) (lf 1204357) (lf 1204357)) (lf 876603) (lf 62128917192781) (lf 3424537)) (node (lf 25840603766799) (lf 106114751766697) (lf 15101206689) (lf 3424613)) (node (lf 10404369013426366930962) (lf 4228341787) (lf 132506789159081) (lf 10201423896)) (node (lf 8264866511433774596240) (lf 141300197728417) (lf 2072827) (lf 123156577386536))) (node (node (lf 1543577607) (lf 4094009381) (lf 1818774) (lf 3506473)) (node (lf 7674638256168252850316) (lf 1532083) (lf 128108608643239) (lf 3228023)) (node (lf 1302559) (lf 68723570810925) (lf 68726792429613) (lf 10469859356)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 16846282975) (lf 131953475846196))) (node (node (lf 22541666164743) (lf 4228243495) (lf 16980336797) (lf 3195197)) (node (lf 10182728842672787832836) (lf 12819308711) (lf 66528037642343) (lf 3473789)) (node (lf 18144022470681) (lf 139100905971869) (lf 16175194319) (lf 131951999451166)) (node (lf 96218610196615) (lf 14027399367) (lf 17248952513) (lf 15435874371))) (node (node (lf 110510650499205) (lf 35737416605737) (lf 15101321375) (lf 3244363)) (node (lf 10671546503) (lf 16711688377) (lf 132506789404901) (lf 9664552976)) (node (lf 88521357631641) (lf 1564859) (lf 9445818464107209818288) (lf 15302156388)) (node (lf 128104447402149) (lf 6375989319) (lf 3326211) (lf 15033262176)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 62128917192721) (lf 3293467)) (node (lf 96217938927759) (lf 132504104607917) (lf 1876069) (lf 3359079)) (node (lf 981886983952629915) (lf 1548349) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 303139) (lf 7121298999747529801888) (lf 2072701) (lf 15771959336))) (node (node (lf 4764917767) (lf 15906250925) (lf 1794139) (lf 3244331)) (node (lf 1812111379) (lf 169328817643556) (lf 127008828350631) (lf 3375481)) (node (lf 52231030431767) (lf 106115557187765) (lf 132507057823917) (lf 138548935098396)) (node (lf 99517145063557) (lf 13490512007) (lf 140754267521214) (lf 109964048269376))) (node (node (lf 40133852209157) (lf 11879702671) (lf 2072733) (lf 3408193)) (node (lf 17044108140551) (lf 12819161239) (lf 66527500754985) (lf 83572547584016)) (node (lf 53328528793625) (lf 35738356244511) (lf 8855513644349823500462) (lf 11275624488)) (node (lf 127004935774343) (lf 630851) (lf 141303956250849) (lf 16643981379))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 1827023) (lf 3211601)) (node (lf 1253401) (lf 106115288703145) (lf 136905372803303) (lf 85772107743256)) (node (lf 106113677910169) (lf 1564831) (lf 2056371) (lf 1335403)) (node (lf 97318121808009) (lf 14027448463) (lf 3178765) (lf 138553498501216)))) (node (node (node (node (lf 2483200005) (lf 138555109113976) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 132506252353737) (lf 3178789)) (node (lf 927837190414786694) (lf 132503030800529) (lf 1603340847951945764) (lf 3244399)) (node (lf 10478020867438799962132) (lf 68723570860085) (lf 1958123) (lf 92369446043676)) (node (lf 1466531) (lf 9445602264933327044768) (lf 208915598770236) (lf 105565196386356))) (node (node (lf 11208302727) (lf 12684992653) (lf 1794203) (lf 3178801)) (node (lf 97866870866067) (lf 846777897163571364) (lf 1044962122311188646) (lf 3473785)) (node (lf 122606352326807) (lf 139100906021045) (lf 1135039063399415980) (lf 105563719991326)) (node (lf 125906229502117) (lf 15503777927) (lf 17249050873) (lf 12885778496))) (node (node (lf 40134926082057) (lf 16040583343) (lf 53332689936415) (lf 3522881)) (node (lf 10671562903) (lf 104465954029718) (lf 62129454227497) (lf 10939924496)) (node (lf 18143888220177) (lf 12953575611) (lf 13577312605488242360368) (lf 12886237248)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 3162371) (lf 126457259802696))) (node (node (lf 7379382255801213173892) (lf 91882494582086001678942224) (lf 1843297) (lf 3318163)) (node (lf 1261025489527685128) (lf 136901614280857) (lf 136904835915945) (lf 92369177608216)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 25099698278) (lf 16643981347)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 3178773) (lf 131956697071716))))) (node (node (node (node (node (lf 548869) (lf 131956831289446) (lf 548869) (lf 548869)) (lf 8560118009301034107016) (lf 62127843434569) (lf 3277079)) (node (lf 95117487743109) (lf 106114751783057) (lf 193520556703776) (lf 3514795)) (node (lf 101165338640520) (lf 9150449853405299277976) (lf 136904835899561) (lf 123155503644696)) (node (lf 123708011454617) (lf 106115557171377) (lf 140754200363192) (lf 105564391079976))) (node (node (lf 1155205) (lf 3288703013) (lf 1008921229322158224) (lf 3408169)) (node (lf 6493974569610265067656) (lf 1482931) (lf 61029808136231) (lf 3482023)) (node (lf 12684894365) (lf 35738221912093) (lf 62129722662957) (lf 123155772080156)) (node (lf 55528088969221) (lf 15369576581) (lf 17248936159) (lf 126455917625396))) (node (node (lf 13355901063) (lf 3288719399) (lf 15101288605) (lf 3473717)) (node (lf 29139004497941) (lf 12819308723) (lf 66527500755045) (lf 3391869)) (node (lf 8191210140627843104910) (lf 139101174472877) (lf 16175194343) (lf 126454441230366)) (node (lf 1368103) (lf 1477237857281687560) (lf 17249018081) (lf 13422362691))) (node (node (lf 110512261111943) (lf 26941189333009) (lf 1843423) (lf 3490121)) (node (lf 10671546515) (lf 16711622837) (lf 66528037642281) (lf 109960827043856)) (node (lf 53328528744465) (lf 12953575599) (lf 9445818464107210014928) (lf 15033172003)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 3260675) (lf 138551887888456)))) (node (node (node (node (lf 1335429) (lf 16108052592) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 62128917192777) (lf 3473689)) (node (lf 9961593105863934074886) (lf 97318390276241) (lf 1153045214564843680) (lf 3457381)) (node (lf 87421711769747) (lf 12819341499) (lf 136904835670185) (lf 15771828248)) (node (lf 8265006124671624773784) (lf 141300197695665) (lf 16980599003) (lf 125355600674856))) (node (node (lf 2617319431) (lf 4094009357) (lf 1622166) (lf 3522857)) (node (lf 7674638256168252850312) (lf 1466515) (lf 131407277777095) (lf 3252619)) (node (lf 34636696870935) (lf 68723570810909) (lf 110016382146554406048989228) (lf 15771861020)) (node (lf 99517413531813) (lf 56629748359175) (lf 16846282943) (lf 136351522422836))) (node (node (lf 40133852209159) (lf 7449600047) (lf 2072801) (lf 3211583)) (node (lf 10182836931262867980292) (lf 12819308695) (lf 62129454243913) (lf 3506557)) (node (lf 35736342749213) (lf 7084401006900703232156) (lf 16175194287) (lf 136350046027806)) (node (lf 127005338443943) (lf 15638012103) (lf 17248821441) (lf 876611))) (node (node (lf 92919001325701) (lf 26941055115281) (lf 1827035) (lf 3293515)) (node (lf 10671546503) (lf 12416524441) (lf 136904835916005) (lf 15771762704)) (node (lf 88521357631633) (lf 12819325087) (lf 9445818464106941382832) (lf 15435874339)) (node (lf 101716705222823) (lf 14027448519) (lf 3350935) (lf 15772418144)))) (node (node (node (node (lf 89070240841860) (lf 16913358972) (lf 89070240841860) (lf 89070240841860)) (lf 1925293) (lf 101553901283135817486237712) (lf 3440925)) (node (lf 113810124972175) (lf 132503030833297) (lf 195720318353509) (lf 3178861)) (node (lf 981886983952621714) (lf 35738222026805) (lf 893035) (lf 86871887822876)) (node (lf 319523) (lf 9445602264933595545776) (lf 25502392428) (lf 131952670539816))) (node (node (lf 4765048839) (lf 12684992677) (lf 6376087579) (lf 3260715)) (node (lf 1812127763) (lf 169328817643540) (lf 131407143297191) (lf 3408249)) (node (lf 86440483642843358226989070) (lf 106115557187741) (lf 139104396091565) (lf 10940039198)) (node (lf 125906229469349) (lf 127007083520135) (lf 140754267390142) (lf 123158187999296))) (node (node (lf 22541666230281) (lf 12819226791) (lf 138553499271324) (lf 3440961)) (node (lf 1252017190627065862) (lf 104465954128038) (lf 57731273269289) (lf 85771570872336)) (node (lf 35736342749201) (lf 35738356146207) (lf 1974385) (lf 12080021539)) (node (lf 11745419399) (lf 745549) (lf 141303956250817) (lf 16912449603))) (node (node (lf 110511187435657) (lf 62126769446953) (lf 14966972575) (lf 3293521)) (node (lf 18143619751945) (lf 106115288703129) (lf 132506789404873) (lf 86871619387416)) (node (lf 106113677910161) (lf 1581121) (lf 1859763) (lf 1925283)) (node (lf 128104447385737) (lf 14966972615) (lf 3195149) (lf 126459138850916)))) (node (node (node (lf 9463472261) (lf 1532067) (lf 123709085524113) (lf 3227941)) (node (lf 927837191354310790) (lf 132504104607889) (lf 15369789605) (lf 3285391)) (node (lf 10478020867438799962124) (lf 68723570860061) (lf 1925347) (lf 98966515908636)) (node (lf 1859747) (lf 9445602263833815416992) (lf 208915598770236) (lf 12080144436))) (node (node (lf 13355786375) (lf 15906349229) (lf 16846151899) (lf 3211569)) (node (lf 15944596496403) (lf 103366442524850) (lf 1071984270166769830) (lf 3506553)) (node (lf 122608365592727) (lf 106115557138605) (lf 1135037413930598572) (lf 10603749406)) (node (lf 125906229436549) (lf 1035941177416278150) (lf 17249050865) (lf 15772155968))) (node (node (lf 92918464454791) (lf 16040452239) (lf 1576312652513886286) (lf 3547567)) (node (lf 10671562903) (lf 104465551376534) (lf 66527500738633) (lf 92368640737296)) (node (lf 35736342732825) (lf 12953575611) (lf 13577312604388730732592) (lf 548899)) (node (lf 1384489) (lf 1794255) (lf 3187075) (lf 13422649416))) (node (node (lf 7379454313395251101828) (lf 91882494649641645491191824) (lf 53332689952801) (lf 3408225)) (node (lf 1261025489527668744) (lf 106115288604825) (lf 128108608430249) (lf 98966247473176)) (node (lf 106113677893777) (lf 1441187619047604256) (lf 2039929) (lf 16644333688)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 3195157) (lf 136354743648356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354877866086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 62128917192783) (lf 3293463)) (node (lf 95118293082253) (lf 132504104607919) (lf 15101321377) (lf 3539297)) (node (lf 828750302635278472) (lf 1531963) (lf 136905372803273) (lf 125354526933016)) (node (lf 123708011454609) (lf 106115557105825) (lf 17181909176) (lf 11274838056))) (node (node (lf 1351813) (lf 4094042157) (lf 14966907031) (lf 3424553)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 13208364209916567142438) (lf 3506545)) (node (lf 12684861581) (lf 68723839311917) (lf 68727060930605) (lf 125354795368476)) (node (lf 55528894275589) (lf 1876101) (lf 17248936127) (lf 12080472116))) (node (node (lf 13356032135) (lf 4228259887) (lf 2072795) (lf 3506485)) (node (lf 29138736029701) (lf 12416606375) (lf 57731273498697) (lf 3416479)) (node (lf 8191210140627843072142) (lf 103915996946589) (lf 132507192058063) (lf 10604077086)) (node (lf 10847144907794593103878) (lf 12101532530700077023240) (lf 17249018049) (lf 15033172035))) (node (node (lf 84122371432581) (lf 62125695688745) (lf 15101321375) (lf 3162443)) (node (lf 10671546515) (lf 12953526441) (lf 62129453998121) (lf 123154966773776)) (node (lf 53330676293657) (lf 12953575583) (lf 9445818464107210014896) (lf 15033720928)) (node (lf 101716168335525) (lf 5436448781) (lf 3293443) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 16643981419) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 53331750363153) (lf 3490073)) (node (lf 87420906365063) (lf 132503030833321) (lf 15504023779) (lf 3506533)) (node (lf 102815008792731) (lf 12685107355) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 8265006124671490523280) (lf 141300197695649) (lf 2056411) (lf 126455112319016))) (node (node (lf 2617368583) (lf 7315365933) (lf 14899789974) (lf 3162411)) (node (lf 7674638256168252833928) (lf 1482805) (lf 128108608413863) (lf 3277175)) (node (lf 52231030431771) (lf 68723570745373) (lf 110016824881924623630434348) (lf 131951865233436)) (node (lf 95119098552453) (lf 13893181639) (lf 16040845503) (lf 138550545711156))) (node (node (lf 40134925950983) (lf 11879702695) (lf 1843357) (lf 3244351)) (node (lf 1237015) (lf 12416508055) (lf 62129454243881) (lf 3539325)) (node (lf 53328528793629) (lf 9298023808194401632412) (lf 16040911055) (lf 138549069316126)) (node (lf 11342766215) (lf 13490512009) (lf 141304224751841) (lf 1925187))) (node (node (lf 110511187370117) (lf 62125695672361) (lf 14967070879) (lf 3342667)) (node (lf 1302679) (lf 16711622825) (lf 128108608659657) (lf 131951059927056)) (node (lf 106113677910173) (lf 12819226783) (lf 9445818463007429755056) (lf 15436374118)) (node (lf 128104984289447) (lf 14966989007) (lf 3416479) (lf 131956428636256)))) (node (node (node (node (lf 1089541) (lf 136355548954736) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 132506252353743) (lf 3522845)) (node (lf 113811198713999) (lf 106114751733905) (lf 1603340847951945764) (lf 3195245)) (node (lf 1286173) (lf 35738222026781) (lf 909419) (lf 10469269532)) (node (lf 1351843) (lf 9445602264933595545760) (lf 208915598770236) (lf 136350717116456))) (node (node (lf 9597689991) (lf 11611185293) (lf 1827035) (lf 3309867)) (node (lf 10403111059) (lf 169328347742228) (lf 1071984270166999238) (lf 3424633)) (node (lf 86441664369572614550798358) (lf 139101174472891) (lf 139104127590573) (lf 92369580261406)) (node (lf 125905424130181) (lf 15503843527) (lf 140753462083774) (lf 125357211287616))) (node (node (lf 40133852274697) (lf 11745419407) (lf 1826911) (lf 3473729)) (node (lf 10268893331) (lf 104465954128022) (lf 66528037642341) (lf 86871082516496)) (node (lf 53328528793617) (lf 1432179870104240174) (lf 13577312605488510992464) (lf 12080930868)) (node (lf 15503581351) (lf 876623) (lf 141303956119745) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 62125695639569) (lf 1826975) (lf 3211615)) (node (lf 1261025489527685140) (lf 136902151184565) (lf 132506789404841) (lf 10200834072)) (node (lf 88521223381137) (lf 1441187619047702576) (lf 16779067570) (lf 16107044899)) (node (lf 128105521225897) (lf 16040714439) (lf 3162383) (lf 15301697636)))) (node (node (node (lf 11074084997) (lf 1925307) (lf 132505178546321) (lf 3211559)) (node (lf 44533509398541) (lf 7084346957107568115856) (lf 15638241445) (lf 3408241)) (node (lf 103914654638235) (lf 35738221977645) (lf 2056427) (lf 105563585773596)) (node (lf 1351717) (lf 581699) (lf 1153060609606910140) (lf 109963242962996))) (node (node (lf 11208351879) (lf 15906218125) (lf 16846119067) (lf 3309873)) (node (lf 29138736029715) (lf 101167217918116) (lf 1071983720075411622) (lf 3539321)) (node (lf 122608365592719) (lf 106115557138589) (lf 1957999) (lf 109961766567966)) (node (lf 6641602578041397330052) (lf 1646665) (lf 17249050849) (lf 131954281152576))) (node (node (lf 110510650499207) (lf 8781505959783715618958) (lf 1576312102422429726) (lf 3408201)) (node (lf 10268893319) (lf 12953526453) (lf 66527500738601) (lf 98965710602256)) (node (lf 53328528777241) (lf 12953575599) (lf 132507192074449) (lf 1335363)) (node (lf 10920940892388331929636) (lf 1925327) (lf 3195139) (lf 15772221512))) (node (node (lf 7379454317793297612932) (lf 106114751783081) (lf 193520556818512) (lf 3440993)) (node (lf 828750302635278472) (lf 136902151184553) (lf 136905372803301) (lf 105563317338136)) (node (lf 123705863938193) (lf 1441187618913386528) (lf 25233924200) (lf 16912449571)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 3277077) (lf 138553766936676))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 876591) (lf 53331750395977) (lf 3408153)) (node (lf 94568470126724) (lf 132503030849681) (lf 17248821457) (lf 3391845)) (node (lf 101165808427144) (lf 4228358203) (lf 136905372803241) (lf 126454038577176)) (node (lf 7084274890716363292816) (lf 141300197728433) (lf 16712007864) (lf 109962437656616))) (node (node (lf 1105927) (lf 7315267629) (lf 1818822) (lf 3457321)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 128108608643271) (lf 3539313)) (node (lf 846764701413228684) (lf 68723839311901) (lf 68726792429645) (lf 126454307012636)) (node (lf 88253503491431971867082756) (lf 15302459524) (lf 17248805055) (lf 15772057652))) (node (node (lf 1122313) (lf 7449485359) (lf 1794205) (lf 3522869)) (node (lf 29139004465157) (lf 12416606359) (lf 57731273498665) (lf 3441021)) (node (lf 1318945) (lf 139100905971885) (lf 132507192058031) (lf 15771877406)) (node (lf 11745435815) (lf 1477237857751474184) (lf 17248952545) (lf 15301640259))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 15101321423) (lf 3195211)) (node (lf 1237139) (lf 12953526425) (lf 66527500509225) (lf 125353990062096)) (node (lf 53330676293649) (lf 12819325087) (lf 8892402629997261095088) (lf 15301640227)) (node (lf 92919941079177) (lf 6376005711) (lf 3318163) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 16644923512) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 62127843385361) (lf 3522841)) (node (lf 96216999387271) (lf 106114751766673) (lf 1053968771944571042) (lf 3539301)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 1335331) (lf 141300197630113) (lf 2056379) (lf 11275165736))) (node (node (lf 2617434119) (lf 11879686309) (lf 14899789974) (lf 3195179)) (node (lf 1543675923) (lf 33538661720085) (lf 131407143526599) (lf 3309943)) (node (lf 34636696838159) (lf 95507501207548606221221916) (lf 139104396091621) (lf 136349911810076)) (node (lf 125905692598437) (lf 15503794375) (lf 140754267521246) (lf 12885450816))) (node (node (lf 22541666164741) (lf 12819243183) (lf 16980385949) (lf 3277119)) (node (lf 17044108140563) (lf 12013854871) (lf 66527500755017) (lf 3383707)) (node (lf 35736342749209) (lf 1564735) (lf 16040911023) (lf 11274616867)) (node (lf 15503532199) (lf 1044949476249747592) (lf 141304224751809) (lf 16107044931))) (node (node (lf 110512261111941) (lf 62126769446957) (lf 14967070879) (lf 3178833)) (node (lf 1237127) (lf 16711622809) (lf 128108608659625) (lf 136349106503696)) (node (lf 88521357598865) (lf 1564847) (lf 2056419) (lf 1925155)) (node (lf 101716705222821) (lf 16040730831) (lf 3547567) (lf 136354475212896)))) (node (node (node (node (lf 1409359877) (lf 138554572243056) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 132505178595473) (lf 3522847)) (node (lf 96217938911367) (lf 132504104607913) (lf 195720049893412) (lf 3309933)) (node (lf 10477894764999764770828) (lf 68723839311931) (lf 1941739) (lf 10940022812)) (node (lf 1368227) (lf 9445602264933595480224) (lf 25502392380) (lf 138549740404776))) (node (node (lf 10134560903) (lf 15906218149) (lf 2056411) (lf 3326251)) (node (lf 12013723795) (lf 1387141674136010772) (lf 1071984270166999206) (lf 3449251)) (node (lf 86441664369572064459407374) (lf 103916399665309) (lf 1080994218402152620) (lf 98966650126366)) (node (lf 99517413499013) (lf 13893165191) (lf 137454927200446) (lf 126456722931776))) (node (node (lf 40134926016521) (lf 16040452263) (lf 53332690034719) (lf 3506497)) (node (lf 10268893331) (lf 101167016493206) (lf 62129454227529) (lf 9663963152)) (node (lf 53330676293663) (lf 1432179320012783646) (lf 13577312605488510992432) (lf 12885426211)) (node (lf 15503515783) (lf 876635) (lf 9482761497348356702400) (lf 125357748158536))) (node (node (lf 110512261243017) (lf 62126769446929) (lf 14966972575) (lf 3293535)) (node (lf 1261021641035644936) (lf 136901614280873) (lf 136904835915977) (lf 10939990040)) (node (lf 106113677893785) (lf 1441187619047702560) (lf 991335) (lf 16107462768)) (node (lf 128104984289417) (lf 13893165199) (lf 3522833) (lf 15772450916)))) (node (node (node (lf 1122437) (lf 1053944579064430754) (lf 132506252353681) (lf 3227943)) (node (lf 82209907429036952849072136) (lf 8855301943827497320616) (lf 1062977070778040484) (lf 3441009)) (node (lf 103914386186381) (lf 35738221977629) (lf 1941613) (lf 10469531676)) (node (lf 55528357437477) (lf 1876169) (lf 17249034479) (lf 123157382692916))) (node (node (lf 13355835527) (lf 8707709976289488437388) (lf 1843419) (lf 3391797)) (node (lf 29139004465171) (lf 103366241173668) (lf 1908841) (lf 3187075)) (node (lf 8191075032088930599054) (lf 139101174472885) (lf 62129856897071) (lf 123155906297886)) (node (lf 8412490009117514285188) (lf 44535120453641) (lf 17249050817) (lf 136352327729216))) (node (node (lf 92919001325703) (lf 1450033) (lf 15101321435) (lf 3424585)) (node (lf 10268893319) (lf 12416622761) (lf 57731139051561) (lf 105562780467216)) (node (lf 53330676293661) (lf 12953575583) (lf 141303419314353) (lf 13422362659)) (node (lf 10920940888539839889416) (lf 1925339) (lf 3227907) (lf 131954818023496))) (node (node (lf 9887797121270329483268) (lf 97318524493969) (lf 193520556818464) (lf 3473761)) (node (lf 87971199107208) (lf 136902151184537) (lf 132506789388457) (lf 10201096216)) (node (lf 106113677861009) (lf 106115691421857) (lf 141303956185273) (lf 16912769148)) (node (lf 8560118005452542083208) (lf 1712209) (lf 3293461) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206e30486b70cf9 0xd14160481d88fe 0xa8c16a481f836e 0xd6c1b1821e9043) (w 0xd8e362868686b7 0x11c421346878d3a 0x209636286c29047 0x20a62c988278cf6)) (q (w 0x15cc25b482b88fe 0x20be06d8428905b 0x161a310c69b0c41 0x17343d9483185ee) (w 0x17543e048338b9e 0x184a419c8330fe2 0x1942309c6410d6e 0x16e43e048358d8a))) (q (q (w 0x1b0433348378b8a 0x20ee2dc85809073 0x1efa320c6b70c81 0x20de41b88190b7e) (w 0xb5241ec37105b1 0xbac3c1483f86e2 0xb9437e484185ce 0x12e2420c8410df2)) (q (w 0x21161d78843839e 0x195c340c6830d01 0xde4424c481108f 0x213641a863e9097) (w 0x1672427c3af0855 0x130c3f248518b12 0x2156144821e90a7 0x181242bc50b0b0d)))) (q (q (q (w 0x19e433545e78bce 0x181610583d90c6a 0x216628c854b043d 0x4a42dc1cd05ad) (w 0x6ac160485d8762 0x82c2f5863690bf 0x218615582d48c6f 0x20ba431c34f06f5)) (q (w 0x111c1f0486588ea 0x21a615182ba90cf 0x21ae240884706f5 0x21b617082eb0f01) (w 0x18fa437c22f043d 0x1dec00948718d8a 0x21d61d8842a90e7 0x21de38684d50e09))) (q (q (w 0x12ea43cc2ab0025 0xda410f487b839e 0x21fe426837c90fb 0x1ad2440c2f70b05) (w 0x221632988838d6e 0x82a348c6cf0d21 0x74410046358c6a 0x21e416b46cf89f6)) (q (w 0xf8243cc1cf0766 0x5dc0834887886a 0x222e39980129113 0x22360cb819905ad) (w 0xacc320c6410d8d 0xcac448c597111f 0x1adc36348938186 0x225e3208596912b))))) (q (q (q (q (w 0x21fc15b4899856e 0x15d244dc1a104e6 0x2134159489d886e 0x16862d08574913f) (w 0xddc41ac8350d85 0x228e32082b09143 0x229631286b70ca5 0x82c2f886bf0c59)) (q (w 0xb8c2c345f180fe 0x22a60ab86f2914f 0x19f432fc6b70cbd 0x16ba456c3c51157) (w 0x8dc10148af8b12 0x87a101c5390462 0x1adc31248b1868e 0xce619c88b08c4b))) (q (q (w 0x22c62f686c30b2d 0xac2459c8270b2d 0x1b0c2ca48b58642 0xa8c15e46c38bda) (w 0x22e60d08496916f 0x2e22f4c5eb0bd1 0xaa42ba45eb854e 0x13640d081dc9177)) (q (w 0x22fe154821e917b 0x120a2c5c58b0ae9 0x211c1bb4827904e 0x22842cb48c188fe) (w 0x230e20584829143 0x23162b583eb07c1 0x87a463c8b308fd 0x20d42ca48c98b1e)))) (q (q (q (w 0xc84466c37d1197 0x198e3418662919f 0x17bc30748d18c52 0x233a469c0fb0c1f) (w 0x3e246ac2730a42 0x26c05548d7819a 0x17842ef800491b3 0x178640e80fa8bbf)) (q (w 0x50240ec4df0785 0x14843ef48db821a 0x16440e48dd8fae 0xffc28f8566903b) (w 0x238615182b891bf 0x87a315c5ef0c55 0x13941e248e38396 0x239e02c88e58816))) (q (q (w 0x23822f7c5ef0c8d 0xb8c45b46478372 0x23ae455848291d3 0x82a476c40b0781) (w 0xd3c2db46318c62 0x23c626f87f891df 0x87a334c66907b1 0xcdc10f48f38662)) (q (w 0x1eec38e88f5868a 0x1a8635186a091ef 0x120c2ad88f98cfe 0x23f645583c091f7) (w 0x1b1631f86c50c0d 0x1f247fc2731179 0x8cc15d4901803a 0x198635186609207)))))) (q (q (q (q (q (w 0x21411f49058c16 0x241e48280fa847f 0x1b6a484c2e311c1 0x2392485c05900aa) (w 0x120a483c059120e 0x2082486c0fb1036 0x14d424f490f85c6 0x5940ae871c9223)) (q (w 0x176c2ec80049227 0x176e47a82ba8bb3 0x182c313c6a30c4d 0x245e1b085b0922b) (w 0x246615182e30575 0x1942464c51d1191 0x182248dc37d1162 0x247632986098d6e))) (q (q (w 0x16242d8491f81ea 0x17b431f82b29243 0xdf448e80f88bdb 0x16407c463f80b2) (w 0x249613988ce9247 0x3ea493c3710b6d 0x137c0ef4929818a 0x241407c492b8342)) (q (w 0x24be1748586925b 0x10a42ba851d110d 0xed42c382cd058a 0x24aa162c4b1095a) (w 0xaac2ba44b180b2 0x24c608580b8910f 0x246a469c8d30d09 0x211c241493384e6)))) (q (q (q (w 0x24de03280a4926b 0x161a49cc2ef0b0d 0xbfc2c3493b8602 0x24fe2908592927b) (w 0x11741ec88390ce9 0x20e604089368ceb 0x41a04cc2550131 0x9c41be493780ee)) (q (w 0x250e195871c9283 0xd32479c33b11e5 0xc841be42338466 0x247e48f837c928b) (w 0x251e193815b06f9 0x3ea4a4c2550135 0x16427281e1122a 0x253602c81e09297))) (q (q (w 0xa3c1ad494f89ca 0x2aa4a8c3950736 0x17542c249538122 0x255e24684b892ab) (w 0x153c10f495989d6 0x257644a868892b7 0x10aa4afc461084d 0x39c439496181ce)) (q (w 0xd8423185b292c7 0xccc1a0821e92cb 0x259e28085868667 0x25a6021804505ad) (w 0x161a4b5c48d096d 0x94c0ec496d89ee 0x25c601c810492df 0xb5c16a896912dd))))) (q (q (q (q (w 0xcca4b7c0e10856 0x25ce1cc839b06ba 0x202a344c6b70d11 0x223235bc7dd0a0a) (w 0x25be4b7897581c2 0x25de20a84610915 0x65c12680dd03b1 0x41a4bcc2d305aa)) (q (w 0x14842ca497b80da 0x25fe1d484bc92fb 0x12b621584ad05ad 0x1a8c345498181c2) (w 0xaec18582328d17 0xa4410f4233857a 0xe541cd835906ba 0xe5644a86b48617))) (q (q (w 0xb4a187c10d061d 0x7416046a386c2 0x22562e589648d6b 0x1f624b2c04112e1) (w 0x16724b8c4e709a2 0x167440949838a5e 0x93e127886e930b 0xae2437c03b0971)) (q (w 0x17a400249878ae6 0x2626231842c8bd3 0x262e24684e90971 0x1fe24c6c28511e5) (w 0x23ca4c7c4e309ba 0xe6e1cd839906ba 0x2aa4c8c0910289 0xdbc43e4993811a)))) (q (q (q (w 0x265610b834c90fb 0xb4a4cbc1bb0579 0xdbc2d8899984ae 0x94c16b499b8b12) (w 0xaf2129c2a31042 0x118c21449039206 0x267e29088ca933b 0x208232cc65b0cb1)) (q (w 0xd8441049a190fa 0xa8c4cd83389347 0x269646485b09337 0x269e15e839f037d) (w 0xaf24d4c04105a5 0x87a4d5c1950332 0x12d219ac343066a 0x232c1bc49ad891a))) (q (q (w 0x196c30b43798a42 0x26be442837a8c2f 0x16d42d9854b1191 0x139c27187de9363) (w 0xa8c06c883e9367 0xe6c4c6830a936b 0x87c1b585b28617 0x8d40df439b9192)) (q (w 0xf44a442358042 0x26601e80989293 0x154211ac1950469 0x65c0ec45518a32) (w 0x14de28b853683b3 0x14ea29cc5170a71 0x6540df453b8a2e 0x6f60ca81bc837f))))))) (q (q (q (q (q (q (w 0x268a0e0c1950381 0xb844da498d85ba 0x93e0ca824e9347 0x14aa296c5130a59) (w 0x64c0e2452b8a26 0x69e0c881a6838b 0x6a22a0c5150a81 0xbcc44441a98322)) (q (w 0x1b3e03186ce9113 0x20e247bc75911ed 0xbb442b483982ea 0x231610988c490af) (w 0x12101c5170405 0x177400245e58bca 0x162f180048bbb 0x82a2f1c62d0415))) (q (q (w 0x18cc105462d8c5e 0x18be33283d88417 0xf62319c66707b1 0x19b41ec46658cd6) (w 0x199e354857887b3 0x15e2335c6ad0af1 0x1a0c30645798d5e 0x185632d86148c1b)) (q (w 0x17d22fbc65b0bed 0x1afc30045f58d7e 0x178e35f85e28c03 0x17ca317c6bf0c5d) (w 0x1b042fd45f38d82 0x192636086488bf7 0x177232dc6c10d29 0x1b0431645dd8d82)))) (q (q (q (w 0x18ce36086328c5b 0x187a30dc6ab0c35 0x1aac333461f8d56 0x1634d80048ccf) (w 0x17fa105c69b0415 0x19e430845ff8cf2 0x19b633c86728c23 0x1792339c6790ced)) (q (w 0x19e433245e58cf2 0x19de3b983e08ccb 0x123a33cc7730025 0x63c009448f8336) (w 0x1a563b880128d07 0x4a34dc75d0025 0x1d4400946a98336 0x1ab63b480128d57))) (q (q (w 0x4a357c7610025 0x1dfc00946bf8eb2 0x26d63bb80128d83 0x4a4dbc76d0025) (w 0x1d9400949b98dee 0x26f63aa80129377 0x4a36cc6d90025 0x68415a49bf8e2e)) (q (w 0x270e0d082b09383 0x271627384dd0fad 0xaf4481801d037d 0x271e43889c2803b) (w 0x12524e4c80f07c1 0x35400949cb86c6 0x21ca4e7c0dd139b 0x16524e8c0dd01aa))))) (q (q (q (q (w 0x228e0d085211146 0x274e22f846707c1 0x1b3c0ff822f0381 0xb52367c1d109f6) (w 0x22141bb49d590fa 0x13d42a1856493af 0x276e0d882bc93b3 0x13843eb49dd8546)) (q (w 0xc9c38d49df89aa 0x136c3d049e18642 0x136c3f149e38f3a 0xda412749e58ffa) (w 0x20b410081ff05a6 0x279e0e7854309ea 0x27a62a184f51059 0x26f24f5c82512f9))) (q (q (w 0x23224f6c0dd01aa 0x16c425b85310396 0x13fc246854313b2 0x27be0e784b68397) (w 0x13fc24689f18a86 0x21fe43f82b093e7 0x230a46ac16511a9 0x33421549f582ca)) (q (w 0x9cc4cf837c93ef 0x27e620583c6933f 0x16ca4fdc8eb078d 0x70c0ee49fd8b12) (w 0xa8c47082d3033a 0xa3c141821e93ff 0x78c02380ac851f 0x28060ed819d046a)))) (q (q (q (w 0x280e202840907b1 0xd5c502c45708fd 0x18dc3168a030c96 0x67c24a464b860e) (w 0xa94187419f8a46 0x14f422a85ae861f 0x214428f855708fe 0x9cc1be4a078b12)) (q (w 0x144c28a85569413 0x64c0c881dc9417 0xa9c07280b8941b 0x143014a0f8216) (w 0xb744ff460381a6 0x3b41af82d493ff 0x1ae2508c2a305ba 0x28562be8a138c4e))) (q (q (w 0x285e27184d90ff5 0x27f41fc846b1391 0x67415f4a199242 0x1c9250dc62503c6) (w 0x11443894a1d88a2 0x11d41b289fc943f 0x5740a88a1f0b7e 0x288e22889129443)) (q (w 0x142fe4a219442 0x10a40758012800b 0x8bc0df45fd854e 0x11542fe82bf1402) (w 0x18ac0ed83a108fe 0x17f635d86810d7a 0x280615182dd0575 0x1a0451085bf140d)))))) (q (q (q (q (q (w 0x15f435c86a10d76 0x2ec08b4a07942e 0x1c4c23a8426822f 0x192c2478353075e) (w 0xdf4151819f0aea 0x1c8438e872b06f6 0x1acc1b18659143a 0x282c35e862b141a)) (q (w 0x1a042c484830816 0x15f435c86a10d76 0x115423f419f88a2 0xebc512c427143b) (w 0xa8c2ba848f144f 0xafa514c7bb0f62 0x28b60ce8a2b8546 0x192c517c24903ba))) (q (q (w 0xdec2418a0b141a 0x67c514837d0646 0x281c35e862b0cb2 0x1a042c484830816) (w 0x15f435c86a10d76 0x10a20cfca171442 0x281e23a864b81da 0x1f1c510ca2d092d)) (q (w 0x15f43598363033e 0x1144397419f942e 0xeb44114a3182ba 0x28d622289c89467) (w 0x19f42414a379466 0x1f8402c840b1436 0x28c450b82a3146e 0x2ec2f2419f833e)))) (q (q (q (w 0x28c602c89f88177 0x28c4514c5891451 0x1964331868106fa 0x285c2be86bd0d76) (w 0xcfc1a489130622 0x28dc3f04a39833e 0x194c32f8a171462 0x244c51c87bf06fa)) (q (w 0x67c188833f0692 0x20403480ac833f 0x28e62df89fc80d3 0xe5a02ec05d1325) (w 0xb741c8499386ca 0x28f616e82d49477 0x1ed251fca111225 0xd7c51d4a419422))) (q (q (w 0x102620484829487 0x291628985150aa9 0x291e0c884950ecd 0x5445118a43143d) (w 0x67c12f814702ba 0x288e0768738943f 0x290e39083af0e4d 0x1a0451882731451)) (q (w 0x285c2be86bb0cc6 0x29261b085b29453 0x2874525c5890b7e 0x15f435d86811452) (w 0x28760cf8a1f142e 0xcfc1a489131451 0x1f21a4c19f143a 0x29c1c080370d6a))))) (q (q (q (q (w 0xfd41fd842f0152 0x11c411e88af07de 0x214450c8a350a6e 0x1bbc19f8837146e) (w 0x9d413983490f7e 0x3c42c8819f04be 0x124a0cfc55303b6 0x1f1c3e982758a42)) (q (w 0x54451f87128693 0x1654408438182ba 0x28443a645378a26 0x244e2bb8806906f) (w 0x164a50eca25075e 0x1d0250fc521104a 0x21d2512c1511482 0x283c1d086c101d6))) (q (q (w 0x5740a887310e9a 0x198c51887e3143a 0x28762be86bb0d02 0x287e2be8a1f0d65) (w 0x10b2514c1651449 0xc6c2cb4a3788e6 0x3bc1d086ac8637 0x11fc22a842901ce)) (q (w 0x198c5148a310fae 0x287450f86bb0d02 0x287650b819f0afa 0x28cc50fc4471391) (w 0x39407588729453 0x258e07789629463 0x1a2636386890925 0x148450b8a3f927e)))) (q (q (q (w 0x67c50e88190ff6 0x285e1b889fc833f 0x144c31786930a59 0x29062288380943b) (w 0x18e24c9c5c91325 0x1f02526c27b0bc6 0x5940a88a41106e 0x29061d78426906f)) (q (w 0x196c24982270a59 0xef41f384130ce2 0x124a32dc6b306c6 0x1acc1b1865b07c6) (w 0x16ec457465b8afa 0x29460668428949f 0x29560298a5381f2 0x1af4307819f0cb6))) (q (q (w 0x20dc23f84550906 0x196e2be86bb0d02 0x207252bc33f1401 0x150c2474a59873a) (w 0x16ec45782a30aea 0x1f7c3ee8a5b8b12 0x34c018881c94bb 0x287434984570c02)) (q (w 0x198c52c82270a5a 0x3e407d80af0d76 0x14b635e860f00b2 0x296a349c5bb13f9) (w 0x1aca50ec7bd0f76 0x95c19c4a5b9396 0x16da52fc1970a32 0xb6c52f8a618b12)))))))) (q (q (q (q (q (q (q (w 0xc441bb834f0546 0x287452d819d1456 0x101c07c80cd0a5a 0x19640cf8a5d00b2) (w 0x11542be86bd0c1e 0x11fc32d8a5707ce 0x1aec34088370906 0xcec4d8452d8afa)) (q (w 0x172416e83610726 0x3bc07386c08cb7 0x2072360c4290742 0x3e4066842f0752) (w 0x183c36087e300b2 0x115435d86630d7a 0x20dc23f852d0afa 0x14b62be86bb0d02))) (q (q (w 0x20761b0833d1475 0x1074034808d0d7d 0x3b41b88a0f028a 0x1ef43d887390dbe) (w 0x5940a38381103a 0x10ba41bc16302a2 0x1ce41d48a3b81da 0x20dc40e8059078a)) (q (w 0x5440b281470702 0x296e289859294af 0x198c12f847b14ad 0x11ee22a857d0d76) (w 0x295e0c9819103bd 0x14a4112c2250b35 0x297e18b859694bb 0x115c000c00101a5)))) (q (q (q (w 0x3e431980af0196 0x104c02c8a5901f6 0x180433685930a4e 0x18e431e831b0bf6) (w 0x183c13d8a4d0c76 0x297452d86630d7a 0x120c1f386b3104a 0x34e2be86bb0d02)) (q (w 0x9ee35e860f14a5 0x177403f8117065d 0x104c33885f30c92 0x1fe02c804f0092) (w 0x19d42cb843304f6 0x296c35e8615055a 0x11542be86b3104a 0x5cc4c9411787ce))) (q (q (w 0x1ebc370873b11e6 0x45c3ae87cd0f9e 0x3440d185de822f 0x16407c81df019e) (w 0x18bc334866f0826 0x147c2a1856882e7 0x129424985c90f92 0xd8c1ce87cf0f5e)) (q (w 0x9ee35886910d66 0x183c08b845702e5 0x209452d86bd0c56 0xffc13d83e70d66) (w 0x15f435d86810906 0x5ce2938592822f 0x8141238243022d 0x97c15680d30482))))) (q (q (q (q (w 0x209423d817314ba 0x125a069c57d0d66 0xd8c06981178322 0x32a069c57d0d66) (w 0x115c2cb83270002 0x3ec07c8605015e 0x19b4209805914b2 0x183c31a85ff0bce)) (q (w 0xf9c52d86630d7a 0x1aec340848302e6 0x15f4359882514be 0x34c13081170003) (w 0x209423d8a5d055a 0x34e2be86b306c6 0x10a2002c0050195 0x2954069420588aa))) (q (q (w 0x183c0cf845508f6 0x34e2be852d0d7a 0x2074123c4750e71 0x5940a38381106e) (w 0x23dc516427b82a2 0x5140e1809103be 0x11d415180ed05b6 0x16439c86df06e2)) (q (w 0x51c1c0827b103a 0x58c0a8816502ba 0x18ac34080d308fe 0x67c2be86bd0d76) (w 0x28743e040d384be 0xcfc19e873084f7 0x11ee30786bc865f 0x15aa252c4750e99)))) (q (q (q (w 0x1640ef452d8a86 0x17ce23d857c8bcf 0x150c2da45fb81f2 0x18e61d784b48c03) (w 0x125231ec54309e6 0x1641e246498a3e 0x1a4628984948cdb 0x12358c2a31479)) (q (w 0x940094005815e 0xc5c1a88376903b 0x23de20683c6906f 0x1ab402c83a10fad) (w 0x33407780e701f2 0x59430784291327 0x11fc22a857d0d7a 0x5942be86bb0d02))) (q (q (w 0x183c4c9898c943b 0x1ed44c9c57d0d7a 0x34c50e8a25143a 0x896113822481a7) (w 0x16cc2db85430bad 0x68c02781e2943b 0x1b0636087e2947b 0x3e407d802f0009)) (q (w 0x3d2017ca0d03c2 0x28540f04a538be6 0x15f450981e294ab 0x296633186ba9427) (w 0x78a52ec5430975 0xd8c24b4a2d945a 0x65440e4a638c46 0x2996442857c903b)))))) (q (q (q (q (q (w 0x28f40174a6786fa 0x29ae07682da94d3 0xf82516c62b1459 0xea42174a6d8f76) (w 0xc94517862c94df 0x299c1bd8a5f0622 0x1af43158a0d0cb2 0x15f4359882514b6)) (q (w 0x5ac18885fc945f 0x1b7c39c871d0b2e 0x34c51787590f62 0x5cc209867107fe) (w 0x11fc1f386b3104a 0x15f435d86810906 0xc9c53345fd833e 0xcb4219807e945f))) (q (q (w 0x28bc3d785970c66 0x185415685fd0636 0x34c35e862b141a 0x14c209867114b6) (w 0xf9c359882502e6 0x1aec340848308fe 0xdea03fc19f0afa 0x1ebc000831b86a6)) (q (w 0x115c249862f0a52 0x14c209866f00fe 0x283432c819f055a 0xf9c06986bd0c56) (w 0x120c0b98a5b08fe 0xd8c41286bb0d02 0x28b2000c57d0d66 0x209435e85970622)))) (q (q (q (w 0x203fc57d0d66 0x6069807f00b2 0xd8c53383111441 0x67c13d857d0d66) (w 0x1a0423f845501a6 0x6000857d0d76 0x20942cb83111401 0x263203fc57d0d66)) (q (w 0x124a0b9c0f9019a 0xcfc360427b8a26 0x11fc03f84551402 0x1fe2be86bb0d02) (w 0x403f805902e5 0x62be86bd0c1e 0x1fe1a3853310a1 0x504049843914d9))) (q (q (w 0x1ce40768371028a 0x1b7c0a88147048e 0x5ce000816302ca 0xe041b0833d13fd) (w 0x42be86bd0c56 0x2a2000c0d302e6 0x11cc20b813f0242 0x486075808d07c2)) (q (w 0x4fe04984170151 0x1c942238a3307c1 0x5ce0b287f7145e 0x11540b986930ff9) (w 0x28b402c87d708fe 0x299c188819f0ff2 0xdec1a786bb0d02 0x5942be86bd0cb2))))) (q (q (q (q (w 0x34e00087b501a6 0x5b44d88291072d 0x14aa0b9c5c906ca 0x1ab2196c6650d2e) (w 0x17620e806900ba 0x34c1b98a251325 0xb4421740018002 0x206c07c40698b6e)) (q (w 0x1154066847f01a7 0x1b9a1c0c4270856 0x11c02983cf083a 0xebc4c784bf0702) (w 0x271426e84d10fe6 0xa6c02e43818002 0x1ed43a086e7141e 0x5940a881630e4a))) (q (q (w 0x13741c0814702ba 0x6000898f138a 0x18d202ec543096d 0x12da1c0c26104d2) (w 0x2802209c54703aa 0xa444d84433867a 0x14a62e483610cb6 0xf1a295c35b1361)) (q (w 0x18be24085fd9156 0x194c304862514d1 0x1644fd463386fa 0x19be51487e10cb7) (w 0x19bc39783270b2d 0x19be241867b104a 0x19d452f8835106d 0x24c4e446718c0a)))) (q (q (q (w 0xdc40b58693828a 0x10c422b874b01da 0x28a43f084070ce2 0x11543e8880d0ef2) (w 0x9c4377826904c2 0x1d2a34bc3e70002 0x1de433884570c96 0x1b0622a87d1101a)) (q (w 0xc2422e86730701 0x18541bb811b025a 0xf942cd86cd0cb2 0xc9c1f383d30a4e) (w 0x1a5c1e9c72f0d82 0x984134866f07ce 0x43fd880d0ef2 0x1176514872e87cb))) (q (q (w 0x19641be8697864e 0x16401746c18d0a 0xc9c360802f8fc2 0x183c315837d147a) (w 0xab424186850cb2 0x193c1ab46e78fa2 0x193e1d7842e86af 0x1f8421483a112c5)) (q (w 0x10c4349483588aa 0x19d4076837102d6 0x11543e8880d0e96 0x1814329831a8863) (w 0x18cc18b83251436 0x1f444068779055a 0xa8c08a843108ae 0x194a08ac6e707ce))))))) (q (q (q (q (q (q (w 0x1cbc193837d1436 0x101c20686ef022a 0xf94373883500b2 0x45600082a30ff6) (w 0x20343bc8a2907a5 0xc6e134826107ce 0x68c30180310785 0x3ec0e180af03be)) (q (w 0x18ac32f82db01f2 0x1b1c07683710c1e 0x115c2cb874b0d9a 0x1f8402c84070ce2) (w 0x1de413082690636 0xc4415187d1101a 0xc4448d866f07ce 0x45600087fb022a))) (q (q (w 0x125a18dc05911ad 0x3ec05780cb0346 0x28a43f0805901f2 0x17fc46383270e5e) (w 0x20343bc82ad0702 0x297c1b186850c1e 0x45423f867b104a 0x11fa065c0010ff6)) (q (w 0x28f4193802f0d82 0x183c31580cb06fa 0x45423f86850cb2 0x43fd87d1055a) (w 0xdec45281e0805f 0x401787be8197 0x4562b785b6805f 0x297432784b505a2)))) (q (q (q (w 0x11540d1c3af0a86 0xf4c34b88c687a7 0x131c40284bf0f7e 0xbc3fd84df0fc2) (w 0xbe000819f102a 0xe841538903134d 0xf96077842a87a7 0x21f42d944318762)) (q (w 0x17fe2c485bb00fe 0x2862319c8ad0905 0x1dec2dd807f10fa 0xdda327c819101e) (w 0x3ea337c6090ca6 0xbc3274671923a 0xbe000819f102a 0x193e23584711391))) (q (q (w 0x14aa33ac77b0a52 0x19d4017452b8b92 0xbe0cf8001102a 0x10343058661078d) (w 0xd6c4d2467581f2 0x1a4e2e48291050a 0x109a0d1c4f30345 0xebc1e74697875a)) (q (w 0x20405443cf89e6 0x48404984170026 0x203c3bd8a1f088e 0x1d2c377829b141e) (w 0x5440b1872f0f7e 0xbc0a3815d02ca 0x60cf8001102a 0xb8c017c5c10b09))))) (q (q (q (q (w 0x2600483a68243 0x27f445782590735 0x17042c0407f80fe 0xe6e0908000833f) (w 0xdda360c3271141 0x298c52b46e79196 0xea44fb48358322 0x170427885809143)) (q (w 0x22b6423847e9157 0x2142465c0ed107d 0x1394478491b8b72 0x245648a80f891e3) (w 0x12b4077881d11d1 0xa8c2c380090a1a 0xe6c00081db05c6 0x24761f584208737))) (q (q (w 0xa161488285043d 0x16ba148c40d0c5d 0xaf24c9c5190a3a 0x33453749a58ae2) (w 0x27de2e28584934f 0x10aa4fdc81b0901 0x17f423e49ff8772 0x28061b184928bfb)) (q (w 0xf8250cc3ad07c1 0xb8c0004a1b9016 0x29042d184ba943f 0x14944664a21875e) (w 0x162c33b48cd864a 0x162e35480130332 0x1682247c51b091d 0xf2c4b084270d52)))) (q (q (q (w 0x161c1d082a30862 0xe6e1cd8001143e 0x15422d0c2e30b09 0xe6c2d04a1f84b2) (w 0xa8c46540018002 0xb8c4cd89188737 0x115446349198b72 0x28962e785849337)) (q (w 0x109a47bc05511ed 0x149c2494a2d8796 0x28be02381fc8a4f 0x28f61ce83c10f85) (w 0x298e055801b0151 0x2972534c4590901 0x29be28483af039e 0x27c2538c46b084d))) (q (q (w 0xb1425b49f189ea 0x165253ac4b514e7 0xfd41dd45958642 0x1aea53cc4ab14ef) (w 0x6c0434a7b8d02 0x161200dc0a90156 0x170c2c245cd8b9a 0x29fe298835a94fb)) (q (w 0xeea349c5430d25 0xe44374a818076 0xb5c01c810290df 0x1484344859a8073) (w 0xb62542c3211507 0x10a40228a878b4e 0x3842144a898856 0x2a3619588c69517)))))) (q (q (q (q (q (w 0x2482547ca7b0901 0x3842154a918b7e 0x2a561f983ba9527 0x2a5e3c384cf0f19) (w 0x9408383890581 0x209c2cd4389803e 0x2a6604280ac904f 0x160a54dc4e10f25)) (q (w 0x2a7e2e08a9d89fa 0x243a12cc2591331 0x20a24ccc2a31352 0x8c41c94aa18a42) (w 0x16cc12c88c88463 0x125212cc87d0b6a 0x8941be4aa38982 0x122a552c325044b))) (q (q (w 0xc844514aa78832 0xaec153881c9553 0x30c07a4aab8582 0x2abe2a585b4955b) (w 0x2ac61ce84e111d9 0x2ace3e3839f0f85 0x2a941be809d0be1 0x57c19384830236)) (q (w 0xf4400187cb0eb6 0x27626e84968007 0xf0a08dc5430b5d 0x119c2da43d194b2) (w 0x139c1e144678a92 0x68404e45f1873a 0x5c60b88100813b 0x17c43adca590af9)))) (q (q (q (w 0x1f2e02c85f189ce 0x1f0a55ac5770f91 0x167255bc7c9109e 0x14d629a85890686) (w 0x10aa55cc5ef0d1d 0xaea55dc42907e6 0x14140cf42f985f2 0xacc3098118957b)) (q (w 0x2afe17f85848c27 0x2b060b7807101f9 0x1602561c5b913f9 0x2ae41584ac589ee) (w 0x2b261da8822958f 0xdea565c15708fd 0x170c2c04acd84e2 0x2b462758580959f))) (q (q (w 0x2b4e21380430851 0x2b56023829903f9 0x2b5e3c28aa90f35 0x16ca56cc05501f1) (w 0x1d6a50fc5af143e 0x80256dcab109c2 0xaca56ec05f05f6 0xe340814adf863e)) (q (w 0x51c23f438d81fe 0x2b8e2a485b495c3 0x17aa572c15b06ed 0xfbc2da4ae781ae) (w 0xebc25d43ef87da 0x9dc207855895d3 0x2bb627c858695d7 0x1612577c65f0ca5))))) (q (q (q (q (w 0x9cc2ac4af18602 0x1fe2dd807e95e7 0xdda57ac1db0a1d 0x1ac34d4af782be) (w 0xeec213469b80be 0xb64154824e95f3 0xbac0ff820105ae 0x139c3e48785039e)) (q (w 0x1e12127c7cd099e 0xf0a2f8c2eb0be2 0x2bee1ce875b8eb6 0x73c34d82ab05ad) (w 0x133c27387c90f0a 0x2bf60e781fe8d37 0x93a01cc0dd0071 0x16e42c2424f8d36))) (q (q (w 0x2bfe0e78ab48d37 0xd8c580c6b30af9 0xb62581c4dd013a 0x2c1e0e78b0586c2) (w 0x2ade26d84c3156d 0x13743e481cf0f09 0x3844ce4b098986 0x2740d08ac69617)) (q (w 0xb5a04ec7850642 0x273c4d04ac7839e 0x273e15e8903004a 0x2c3615187cd0eba) (w 0x2a4a587c01f0205 0x24e43e84a938076 0x120a588c4bf09c2 0x198433f8101028e)))) (q (q (q (w 0x29f43e2840b147a 0x28f61cf87c31622 0x15f413b888506f9 0x6040bc86e113c2) (w 0x11c0828147161a 0x2c4456d8afb0f8a 0x28f43e8839f0f86 0x1b840c080fe82f3)) (q (w 0x2b6c02380570f8a 0xbac3e887850be2 0xe7c3e1817905de 0x102c4758ab082f3) (w 0x4040a381830f8a 0x1ebc173839f0f86 0xb9c4fb488582f2 0x23ac44287d091d7))) (q (q (w 0x1f120bcc1790f5e 0x198c4ce87c31562 0xd243e4868d109e 0x1a363e384d50aee) (w 0xd2434586c9127d 0x1a343e88587097e 0xd260bc87c70b22 0xb841758ad70f5d)) (q (w 0x5e43e3834905ce 0x1e6c04e87d082f3 0xb8417782eb0f5e 0x11c081409d85ce) (w 0x1f0c32e83c30693 0x161c25f8505138e 0x1f3c1ce8b030fa2 0x161a1cec09d02f2))))))))) (q (q (q (q (q (q (q (q (w 0x13d455a468d8a0e 0xd3c12f8374910b 0x67457f82d903f6 0x1acc32c8363092e) (w 0xb5a49fc57d0d7a 0xe8443c88430ae6 0x2c2426187c30f92 0x1f44442893f09b6)) (q (w 0x1d741ce87850d1a 0xe7604e81790f9e 0xa8c442c9031341 0x1d743d7839d0f36) (w 0x4021cec09d0f9a 0xa44370493f8306 0x1dc03881470f86 0x11540818101008e))) (q (q (w 0x24fc3e28429156e 0x5e43e7868d0fa2 0x8144634291813a 0xe740c187c5028e) (w 0x1ea1cec09d0202 0x40454983cd02fe 0xa4403dcb0f0206 0x1e6a148c09d0856)) (q (w 0x1a36188832110d2 0xe7434682910f5d 0x13a455a409d813a 0x2743e38a9f0fa2) (w 0x2bea148c1790f9e 0x93c1cf87c30692 0x2a7c3e8839f0f86 0x5e43e7809d0f8e)))) (q (q (q (w 0x12fc12741798522 0x2a340968002849f 0x1c7c39d824506a2 0x5bc1bb837d0f8a) (w 0xc840a3818102ea 0x209435e86150cb2 0x15f435d86810d66 0xc02380fe8007)) (q (w 0x139c2f880570dc2 0xe7c3e182eb0f0a 0xbbc3e8809d0f8e 0xb9c3d782e10f36) (w 0x81423f400382f2 0x1a04228871f02be 0x15f458587c50d76 0x214204ec0030fa6))) (q (q (w 0x95c19a821f0462 0x16fc16a82d90552 0x1ebc17383611522 0x1f4c3e6875d013a) (w 0xbbc34d409d8006 0x1f4c04e87d1025b 0x21e425c40038006 0xb5c3e487850ae6)) (q (w 0x1f1c58484c309ba 0x93c3e1839f0742 0x12fc3ae85870fa2 0x139c559409d8006) (w 0xbac3e8878509ba 0x384001809d05de 0x2761b882da8007 0x1bfa0b7c2df0575))))) (q (q (q (q (w 0x7fa0bcc0030f96 0xdda118c4fb00de 0xdac187424f8642 0x87c46488f50523) (w 0x2152187c293050e 0x940de436b84fa 0xe762468842837b 0x15f22f8c1651151)) (q (w 0x1c2c1f0468d89c2 0x133c27088028dc3 0x1f1e228872c8e77 0x52455647c98186) (w 0x1f362238a1a8f97 0x55620681550901 0x19c0d6828b03f9 0x200c1d789568fa7))) (q (q (w 0x12fc4d9898f09a2 0x22a6070842c90ab 0x15421cec4ef0739 0x22d249fc25b07f6) (w 0x23441e348b58322 0x453e876292af 0x1a0c4cb81b10e9e 0xa8c47480ef01ce)) (q (w 0xc9c463498f85c6 0x63c3b78918947b 0x2a4e25f85869233 0x29f2337c66f01e9) (w 0x21f41694a9f85c6 0x102c31941e983d2 0x23cc47a8232955b 0x94c48c876f031e)))) (q (q (q (w 0x263c48782e30546 0x243e17182a30576 0x273a48cc5210929 0xb8c151876f031e) (w 0x164a487c90f0dea 0x1d9c2908a4712ba 0x25764c0896e8b27 0x179e0c881930bcd)) (q (w 0x221242dc0ef10b5 0x216c442c68301ce 0xb7c151876f031e 0xaf448181e892df) (w 0xb7c151876f031e 0x26062bb876a83d3 0x240c4d0887d1351 0x2214151876f031e))) (q (q (w 0x2216151876f031e 0x179a4c7c3cb12c1 0x10c434149a9942a 0x1bd44d4875f131e) (w 0x25bc3a7888505c2 0x22164878779097e 0x232445d498f8742 0x12a40ea821f1177)) (q (w 0x265c43e850f05a6 0xa8c3b7818f1206 0x263c44281e9121e 0xb844d486f48953) (w 0x1d3c4c7875f0952 0x243c3bc84bf03d2 0xb7c4ed896e83d3 0x15f43bc44a98546)))))) (q (q (q (q (q (w 0x221616f89dc8a1f 0xb4a4b5c1d512d5 0xa8c4b7c1d506de 0x263e48787791302) (w 0x25ac2b386490ecd 0x1dd436b8547083a 0x97c13982710ebe 0x18ac1b18a0d0bce)) (q (w 0x15f40c886bd0d66 0x1d9c1d7898a8a8f 0x139c26e88550ebe 0x1de40ea854709c6) (w 0x12a43a781e9121e 0xb8437a82dd0eae 0x15dc3bc41d5931e 0x7543b5890f03d3))) (q (q (w 0x151e246863c83ab 0x1dac26e86498ece 0x1dd4273875f09a2 0x1de4254874f09c6) (w 0xd240ef4855921e 0x1de42be86bd0c56 0x21540c88193121e 0x38417084a90e9e)) (q (w 0x10741e789808693 0x1de43ab82730eea 0xb7447982ba879f 0xa8c3b7818f079e) (w 0x754254874f121e 0x26a4029875f0dae 0x77c02383490dea 0x15f435e862b141a)))) (q (q (q (w 0x243c3bc81910326 0x14e42a84a90e9e 0x138c0c9c2731419 0xd262a1892083ab) (w 0xf3e20881670905 0x12a62ba84af085d 0x18e20c9c1930e9d 0xea44c444af891a)) (q (w 0x243e4e5862290ab 0x24da4c5c40d0905 0x1484523498f8306 0x24f43bc49cf8ece) (w 0x24da49ec4bf09ba 0x45c49e874f05f6 0xcac3ab871502ee 0xd8c02987530642))) (q (q (w 0x14843ba41178ebe 0x141c49bc767148e 0x1d4a49ec4bf0a06 0x219a4edc053116a) (w 0x13544e748678ede 0x13bc49b4a158ece 0x125c3b3493789ea 0x29fc4ec4a478322)) (q (w 0x1d5c34985c90396 0x1dac3a787750ece 0x139c27084db13b6 0x72e3b7818f099e) (w 0x161a4ecc87113b5 0x114438a4a7f85da 0xaa41b54ab1863e 0x2ade17489f69567))))) (q (q (q (q (w 0x189c2f382ef0de9 0x2ac43be4ad78c86 0x1d7c56b88b50562 0x16142c084bf0a0a) (w 0x14c3a981910b82 0x2ac6283819e916b 0x160245ac8b50e9e 0x22d43ab85d30a0e)) (q (w 0x1d7c02c883495af 0x13f428286f50ece 0x1d3c2c08abf097e 0x22d43ab85d315ae) (w 0x1644ab85e6906b 0x14042c948b58816 0x1df43b188b50ebe 0x30c38a8451089a))) (q (q (w 0x20d43ba80530ea6 0x6442c082b5097e 0x17142c9c0530ea6 0x1df42dc8592916b) (w 0x164e45a875713b6 0x9cc3ab82e91449 0x24ba45ac8350eea 0x22d43be89cf0a02)) (q (w 0x179c139875f0eae 0x189c41a8775141a 0x164e2c986430d16 0x213c1d782cd12b1) (w 0x161c3b3875f0ed6 0x12fc26c84e5099a 0x164e41a87750b26 0x1d3a2f3c4bf14fd)))) (q (q (q (w 0x24f245ac59314fe 0x1df43ab89db1572 0x16124abc5b90b8a 0x22d44ab895985da) (w 0x2bc22c9c5930e9e 0x22d62c986f50b72 0xac217fc2ff1449 0xc7c50686270c86)) (q (w 0x1d3c17f875704e6 0x6442288715116a 0x20d43ba80530ea6 0xbfe25f85930dea) (w 0xbfc45ac9db0ef9 0x1a2c49e819292af 0x276431189570c86 0x1df425f88350eea))) (q (q (w 0x23ac3ab419385fe 0x24e42c986f50326 0xf820c9c5930dea 0x123442242ff8ede) (w 0x213a41ac76b0b27 0x37c427484581ae 0x1a0e1d188450d06 0x213a0f4c19303d1)) (q (w 0x7a60f4876b01c2 0x23ae0c9868d0ef1 0xbfe235847105fd 0x1dac2c485430b5e) (w 0x24f60c987790aee 0xbfe07082ff0851 0x1d3a4abc54f12d5 0x13743ba875f14de))))))) (q (q (q (q (q (q (w 0x64c3bc84d509b6 0x1d5c18f8ae492d7 0x118c4fe834f112a 0x30c15a88710ca2) (w 0xbfc37a84510e2a 0x16240c880530ea6 0x27664f98766939f 0x1acc475893d0ee9)) (q (w 0x30c0c882b510e2 0x14c3a984510e2a 0x143a49ec2ff0dea 0x213c3b5450f8326) (w 0x33449e875f0aee 0x273c3b1815d01ea 0x30c15a86450c1a 0xbfc37a84510e2a))) (q (q (w 0x1d4c0c987790322 0x1acc287464580a6 0x107c245450f90e2 0x19143be41818302) (w 0x1d3c273875e8c8b 0x25ac3b389f30a8e 0x1de42be85770ed6 0x276c43886b30326)) (q (w 0xaa414245478c8a 0xd84070839905aa 0x1d5c3b7818f05ce 0x11ac22942858a8e) (w 0x60c0bb80e10852 0x1d5c3228591050a 0x150c4c042858a8e 0xe660c987790b62)))) (q (q (q (w 0x1d3c49ec4e71351 0x18f44f8875f12d7 0x64c3bc85770ed6 0x1bd41b083990ade) (w 0xa162a38757050a 0xac408b839f0ecd 0x14c3a9819110e2 0x1a0c3b341178ebe)) (q (w 0x15dc26a875f0ed6 0xa143ba857d11d6 0x1d3a1ccc1930ef2 0x12fc271875f0b26) (w 0x1acc50a857d11d6 0x1dd432188710d16 0x15dc3b58645050a 0x28522a3c1930ef2))) (q (q (w 0x1d7c359839f06c6 0x1dd4271893d0afa 0x64c3bc8645050a 0xe4c55982d28d07) (w 0x1a0c3a782e5039e 0xac43ab831106c2 0x15dc3b5854713b6 0x1d4c0c8876f031e)) (q (w 0x64c3bc864500a6 0x3fc02383c6831f 0x1d5c195871502ee 0x276c158840b09c2) (w 0x1aec2f781170cc6 0x3841cc86bd0d66 0x1dd402987530322 0x64c3bc8645050a))))) (q (q (q (q (w 0x1d8a08bc18f0dea 0x25aa0c7c1171616 0xebc169875f05ca 0x15c42da84270966) (w 0x1dac231889506c2 0x1bd408b87630aee 0x45e0c98779031e 0x15dc25f88350ebd)) (q (w 0x28542be868d0e9e 0x189c34586b303aa 0x1d5c4ed864310e2 0x19141428775022e) (w 0x1dd208bc1930ef2 0x138426d876b13b2 0x64c3bc857d0aee 0x72c2dd877c831f))) (q (q (w 0x1de42708775022e 0x22d43ab41cb8326 0x124426d8a46850b 0x219a1ccc1930ef2) (w 0xe643b3839d076a 0x151e510875e8733 0x1de42be818f097e 0x151a0c7c1170326)) (q (w 0x72e08b84bf0396 0x24dc51083990ebd 0x1c540e584510efa 0x17bc1b182b50186) (w 0x73c0c786bd0d66 0x14c3a981170322 0x63e0c987791302 0x63e0c782ff0de9)))) (q (q (q (w 0x45c2de85cb0509 0x190c31381d48397 0x172c0e587750eae 0x63c3a781170b8e) (w 0x1dd20e5c1930ef2 0x138c26e875f0c92 0x1dac0c7874f09ce 0x7560c987790aee)) (q (w 0x3cc51342858a1e 0x72c3b181e90dea 0xa1415a85770ed6 0x295c35d86810322) (w 0x7542be86bd0c56 0x14c3a981930ef2 0x1c52079c18f0e9e 0x3fc3ab8175063e))) (q (q (w 0x1bd436b80e1071a 0x3cc3af893d00ae 0x1af43158a57008e 0x75414282b10afa) (w 0x63c3a781170322 0x14c3a981930ef2 0xe00186fe80a7 0x14d2079c2e31331)) (q (w 0x16ec1a441178b7e 0x6462778592831f 0x1b3a0c9c01107a5 0x57c36041cb800e) (w 0x7a62e4830a83ab 0x1ea142c26f1199 0x18c0e5407b85ce 0xad617983888397)))))) (q (q (q (q (q (w 0x21ca03dc0e100f5 0x2ea031c79500c6 0x2a5a05dc0530182 0x16f445740c192e2) (w 0x9424e83a685ff 0x102c29088268617 0xe263fb83e08693 0x6021c6c5890ae9)) (q (w 0x7340ff418188c6 0x272c33d439980be 0x27721e9c5211186 0x136c3ef449d85e6) (w 0x4a287c9df0ff2 0x167c2ba4535832a 0x7260e481f88a8f 0x21a22c9c0dd0205))) (q (q (w 0x2b7429a464385e6 0x7c40834535893a 0x1dc00441f1870a 0x7c40d982010a6a) (w 0x72410f400985e6 0x4c1ef805f06d6 0xcf40cc82a708a6 0xaf419d833f0662)) (q (w 0x17e24e82f30582 0x1040ca849d1399 0xbcc02f81e70206 0x240f985928393) (w 0xbcc02f81c90c86 0x240f98103139a 0x17c0ca81c90c86 0x256a004c2f3093a)))) (q (q (q (w 0x1b8a02fc4bd0a32 0x102c20887dd051e 0x7c637583e08393 0xb620f9c5b9115d) (w 0x1a8a1b5c35f05ca 0x5ba1c2c2e5039e 0x16f450b416f8546 0x14d602985d8893b)) (q (w 0x17a22c9c0530bb9 0x14c2ef45d980a6 0x177e02985e48bbb 0x18da2f2c0530c69) (w 0x14c31845e980a6 0x178e02985e28c63 0x82a316c0530c59 0x14c301420b80a6))) (q (q (w 0x181602986048c07 0x29321c0c0530701 0x14c002463580a6 0x97c1ff856c800b) (w 0x18de2818a7e80a7 0x4d2257c4ed095d 0x2bb209ac0af0162 0x13bc25b464385da)) (q (w 0x12ea322c48d039e 0x25b442783af059a 0x8bc2b3464989ee 0x102c2ac422f846e) (w 0x1a0e3f583e0846f 0x27f421a83f90dc1 0xe5a360c5bf1522 0xd8436046cf82f6))))) (q (q (q (q (w 0x1b5e07384288d83 0x94a371c19711c5 0xb7c470425385c2 0x7441dc84b88deb) (w 0xb540e388be8dff 0xb844cb471585b2 0x1d4e43e85b68e9f 0x12f23abc1c312fd)) (q (w 0xa5c3c8475f839e 0x1d5c4a747639016 0x1d5e28d85190cda 0x1d8e27384e10ec5) (w 0x1d9e28d851913dd 0x20023b5c4e9096d 0x14742ce476f8aee 0x15dc407459d8a2e))) (q (q (w 0x1de61cf87dc8eeb 0x16c23becad315f1 0xd843ba88278b8a 0x167241ac51d0a32) (w 0x1de43fb459d8b9e 0x1de628185868b9f 0xa8c28d851d0ae9 0x264c7800890cf)) (q (w 0x684290890f03c5 0xbd42ce87a71026 0x1d5a1c1c25f0706 0x1a9c34f862b0cbe) (w 0x1a0c0e4859d8ab6 0x204c29085850baa 0x1dcc12f8383144a 0x13c440584bf043a)))) (q (q (q (w 0xf741ef84eb0712 0x200427c879100b2 0x146453a87dd106a 0x72641a88010a36) (w 0x14640e484f714e9 0x72641a88010a36 0x1e4402a82950dd5 0x203c3b1866d078a)) (q (w 0x43d343838392 0x1f7420783828bab 0x146428e85b08eaf 0x1d5c0f8486986c2) (w 0xf7c1ee829509f6 0xf0a3abc8351002 0x1e4425f87dd00b2 0x12f41d487570796))) (q (q (w 0x157c405851b0a32 0x21a42be86bb0cc6 0x1b840e4880f097e 0x20d440083dd07be) (w 0x22d647087a68eaf 0x1f742768389117a 0x1e440ee894f033a 0x97c3ab81c303da)) (q (w 0x157c405838b070e 0x20042be86bd0c56 0x203c25f8869106a 0xf741ef86e10392) (w 0xe26228872a870f 0xea425a438b9026 0x7c4405840f0706 0x146c28c8295052e)))))))) (q (q (q (q (q (q (q (w 0x15f435d8663070e 0x203c41a88010ec6 0xf741ef86e10392 0x7840e184b683e3) (w 0x18ac0f8879100b2 0x97c3b1857d0d7a 0x724407851b0a32 0x20041ee83df0dc2)) (q (w 0x1f720e4c387106a 0x146c1c381c90c72 0x72641a88010a32 0xd8428c851d104d) (w 0x3841c7810083e3 0xd8428c851d0b62 0x7260e482e70392 0x145c10981bd093d))) (q (q (w 0x13ec14f41bd8a36 0x72410c821309e6 0xe1e06b81028707 0xe3e28d851914e9) (w 0x146420f85c70ac5 0x84c14e829f0a2e 0x12d21efc1c90432 0x3fa2b1c51b0a32)) (q (w 0xc9c409475782ea 0xdec1be834f031e 0x3843ab872b02be 0x78402380590e16) (w 0x15f435e86590c56 0x70c1d787dd09ce 0xf7c3f58563096e 0x146c28c838f101e)))) (q (q (q (w 0xa743c887bb04be 0x8640e48213053e 0xe3e4d7857c83c3 0x16c43f5834f02be) (w 0x97c28c851d0302 0x203c2af84bf053a 0x84c14f81e109e2 0x6060e487bb0432)) (q (w 0xf7e3d381a11425 0x4c155895d05c2 0x1cac3ab804700ca 0x97c3b980e10302) (w 0x1fdc25f829d0f22 0xa7c278880f09d2 0x7840e482190426 0x41ef45638772))) (q (q (w 0x264a1efc7f704be 0x1d8e3f5875788c6 0x158c385805907be 0x1f742af84bf0f22) (w 0x13c440784e90706 0x724109829f03c2 0x1641ef45638432 0xa8c17082bc87bf)) (q (w 0x7740ce81a10f4e 0x15f438586bd0c56 0x7763fb825f07be 0x19e439589491071) (w 0x22a44b0818108ca 0x75c2b0829d07ba 0x12f40e181dd0fd6 0x203c28d85190ac6))))) (q (q (q (q (w 0x13a41c187dd09e2 0x8640e48213053e 0x6063c881e1097e 0x604385805914a9) (w 0x14642b184bd0386 0x12fc3c8825f0a36 0x13c440783830fba 0x724109829f03c2)) (q (w 0x15f440741818432 0x203a0eec4bf09f2 0xc7c1c541e1871e 0xd3c4d7429d8642) (w 0x1c2c0a785b703ba 0x147407680e10e8e 0x7243dd825f0a32 0x77621481810ece))) (q (q (w 0x1c2c22781650fd5 0xc7c08288130e56 0xdec1ba81470642 0x1e9c34686bd0cb2) (w 0x12b416c82a3069e 0x13d40fa880f1016 0x73c3b384f903ee 0x7243dd825f084a)) (q (w 0x4163ee81dd0302 0x60428d85190ebd 0x4141c1876683bb 0x1dbc082c18103ba) (w 0x147423185b68303 0xa8c16941dd8a32 0x130c26785ce8707 0x2204228834a8717)))) (q (q (q (w 0x874109891b0b72 0x1fda1efc1c90a2e 0x1f74412839f12fa 0x12041be840b0ca2) (w 0x211c0e487bb04be 0x7243dd825f06fa 0xc8441887a689e3 0x7243dd83df1026)) (q (w 0x127c0f787788ac3 0x16dc1a783790fee 0x5942b084f108aa 0x146428e893b0e16) (w 0x1eec12f851b0a2e 0x170440583df1026 0x60440781c90b02 0x7bc56787ea83df))) (q (q (w 0xdd20f7c181101e 0x68443f43df909a 0x59402c80ca89e3 0x158e19286048ac3) (w 0x203a33cc16510d5 0x7bc14f8181033e 0x7be0e482190426 0x1e9a3afc2ef0b09)) (q (w 0x18940f181a10242 0x76c14f825f0ca6 0x7243fb82190426 0x97c0b2837b00b2) (w 0x4861a781c90f76 0x16c4090875f0e15 0x12fc28c851d09fa 0x84c0ed829f03de)))))) (q (q (q (q (q (w 0xdea090c2190392 0x4843ba462582ca 0x1dd2090c1051002 0xa7c2a981210d6e) (w 0x72410c821303b6 0x4860f781051002 0x4ec0b280fd0e15 0x1eec0a381570e8e)) (q (w 0x16bc2d881f503ee 0x1e440e485190a3a 0x204a09dc1ef0242 0x246c2ad86b78a42) (w 0x212c33f83110d42 0x1154205813b0902 0x16c42d7880b069e 0x142c28387f70fba))) (q (q (w 0x1e440c0880f0a06 0x145c28c851d0242 0x12fc0e487bb04be 0x1adc3fb412183de) (w 0x1dd209dc5030b72 0xa7c08288010a16 0x84c0f781210abe 0x78235bc2190392)) (q (w 0x7bc25f87bb04be 0x4ec47d41e18392 0x1adc3ee840b03c2 0xa7c40584bf04be) (w 0x84c0f781210abe 0x1c2a0f0c2190392 0x1eec0a38165020e 0x156c09d880e8d6f)))) (q (q (q (w 0x19fc44186a10afa 0x12fc20584810cfa 0x203c14e8a668cff 0x115433f87dd0a16) (w 0xb4c15185b70f4e 0x1eec12f85190a3a 0x7841a7880b097e 0xa7c0fb81f50d6e)) (q (w 0x4842af82130432 0x16da090c1c903de 0x170c3ba41c988d2 0x4843f581051002) (w 0x48609087eb0eae 0x26120f0c05903c5 0x145c28e83110642 0x10ac54080fe83df))) (q (q (w 0x76402283e481ff 0x7de02283ba83eb 0x203a2afc2af06f9 0x7ac0f681810b0e) (w 0x48410c81f50242 0xbb43c84105820a 0x204c45387a711aa 0x170440585871076)) (q (w 0x1eec2c085c30fd6 0x48649c870b125e 0x1fdc45382ed0379 0x2302090c5870242) (w 0x1c435b418182ca 0x7ae3dd81670dd6 0x11542408a010cf5 0x48425f83dd0efa))))) (q (q (q (q (w 0x1f740b2840b03db 0x102c0f687ea83eb 0x1c2c0f587dd0fd6 0x170c09d87eb03ea) (w 0x1fdc27c89f70f76 0x141c405850b0a06 0x4ee09087910b0a 0xdf20f5c02f1015)) (q (w 0x148441541ed915a 0x1bac039810683eb 0x1752039c14702ce 0x28b233fc7f711aa) (w 0x1c2c03981f508aa 0x4ec2dc88130cfe 0x161409085010fee 0x1ce0f589f70f76))) (q (q (w 0x7cc1a784550cf1 0x16720fac5b91242 0x12fc248850d0a42 0x16763ee855303b6) (w 0x1a8433684a3046d 0xdec32986550cbe 0x11542db834f0ac2 0x1fdc27588010c5e)) (q (w 0x14740fa88130b3a 0x9cc09084bf0a32 0x4ec02c81eb0816 0x1f744fb87bb02ca) (w 0x115443541f580e6 0x16e449081f3069e 0x204c29088fa8ac3 0x48425f85190ac2)))) (q (q (q (w 0x27dc3dd813b04e6 0x7ac03987dd0816 0x4f409280a88ac3 0x16e449081f310a2) (w 0x49608285170a32 0xc44190819d1169 0x1a74412859b1396 0x49440985210ab6)) (q (w 0x57c37587470e56 0x12fc0a3816702ae 0x1eec09d82730242 0x11e42a9842113ee) (w 0x1cc3ee840b07ba 0x212a092c56103d6 0x21441a784550622 0x14642dc892103e6))) (q (q (w 0x1eec09d82730a2e 0x1cc3ee840b13ee 0x5d4083413d83d6 0x15c19386eb0e56) (w 0x12fc317837d008e 0x1c2c09d82730242 0x196409e881303ea 0x1f7420584810d0a)) (q (w 0x7ac4fb87bb00e6 0x5d63408482827b 0x16dc1a7893506f5 0x146428e813d08aa) (w 0x27dc3dd813b04e6 0x7ac03987dd0816 0x4f64b281d880e7 0x76c10c80d9107a))))))) (q (q (q (q (q (q (w 0x1eec0ab87470276 0x1c2c039814713ee 0x4943fb84eb03ea 0x29f43f540738242) (w 0x19c41be407380e6 0x1e9c0f7837681b3 0x120434280010cb2 0xd3c4c9845502ca)) (q (w 0x145c2b483ff09fa 0x16c41b087bb020a 0x146428e80730afe 0x48440585070f22) (w 0x484039857f0ec6 0x4ee177870a824b 0x272a092c073024a 0x6020f5c1a10a42))) (q (q (w 0x16c41a7899308aa 0xc440f887bb0a32 0x15fc28e851710a2 0xd2a0c0c12100e6) (w 0x6043f5844f05c6 0x145c10e821310a2 0x7c409080730afe 0x7be17680728303)) (q (w 0x1fdc55482e30f4d 0x7bc3c881811026 0x1cc0f887bb024a 0x1f7420586788303) (w 0x1e4413981810a02 0xd3c4c9845503de 0x484039857f0b62 0x1eec09285190a3a)))) (q (q (q (w 0x1cc2bf876303e2 0x1ce039813b0242 0x4861be88a503c5 0xeea092c8d31185) (w 0x147448b403f807e 0x108a09dc5190b92 0x1eea0c0c3dd0eae 0x1dd209dc80b0276)) (q (w 0x13d43b341ef80e6 0xffc1d4866c83e3 0x145c28c8567096a 0x203c27381050a36) (w 0xc844e141f380e6 0x15f435e85ef03eb 0x1754039880f09ce 0x198c0f984e90fee))) (q (q (w 0x1e44273857d0d76 0x202c0f7880103e2 0x1c2c039880f0276 0x7ce1c0837c83e3) (w 0x202c0f885c70fd5 0x7bc31e880083e3 0x84e40587dd0a36 0x87615580e31261)) (q (w 0x1baa0f8c1f10425 0x5940b087eb083e 0x7be0f788008427 0x14642b287dd09e6) (w 0xf1a1a5c1050a2e 0x1aec331834b00b2 0x12fc039880f0afa 0x14642b483ff0aca))))) (q (q (q (q (w 0x6021a5c1050a2e 0xd2c3c88509083e 0x146408285650ad2 0x264a0c0c80b0a2e) (w 0x6043f5848108aa 0x84c2be86bb0d02 0x15942b484bf07fe 0x41428b851903e2)) (q (w 0x203c385813b1016 0x16ec409418180e6 0xf1a0f8c80b0302 0x112c409434b880e) (w 0x5d435d41818302 0x1fac1e3c57d02eb 0x12fc1ff82130302 0x14640f885650ad2))) (q (q (w 0x4ec40581050a2e 0x4ee039880f0e16 0x18ea0c0c4070905 0x9e4028804b0b26) (w 0x84e0ae838883e3 0x7720e4c3710391 0x172c4344279869e 0x9e613c87ea8713)) (q (w 0x141e0ad844d0e55 0x1eec32c827906f6 0x138c2be86bd0712 0x1fac039880f0276) (w 0x1eec139870b0f22 0x4ec3f587910712 0x146428e88ee8713 0x54423f450988aa)))) (q (q (q (w 0x15862db84750e8e 0x1a0428c851d069e 0x138c385857d0d76 0x1cc40783890f22) (w 0x16fc434459d8276 0x1582317c8130bab 0x1a0428c851d06c2 0x18943dd85618d76)) (q (w 0x138c2be86bd0cb2 0x203c3c883890276 0x16762ce870b00e6 0xd842db45098a12) (w 0x142431287bb0c77 0x146428e859d08aa 0x1c2c2be86bd0cb2 0x203c1c4879109c6))) (q (q (w 0x15f2284c13b00e6 0xe24271870b0ac2 0x1e4428482730f76 0xe26039880f0276) (w 0x1eec1c484550c75 0x14743c8850904e6 0x20021c4c13b0a32 0x203c25f84c90ece)) (q (w 0x14261c4813b00e6 0x10a22b0c2df1041 0x1faa232c0ed08ca 0x7222cec8130896) (w 0xeea0e4c5190a3a 0x5bc3d3463b958e 0x19641bb83110642 0x1d1c0a7857d0d7a)))))) (q (q (q (w 0x147444a81c90f76 0x16743f583890e16 0x9e42848073101e 0x135427085ce8393) (w 0x7240b2847e84f3 0x19c635d86810e16 0x15f4338862f0f75 0x18be2848073101e)) (q (w 0x1d40bd843111b1 0x104439587dd0dd6 0x120454683ff0816 0x1d1c3d3867182a2) (w 0x16c42eb847510ce 0x146428e834f0b6e 0x154c08283dd0432 0x18bc2c884790712))) (w 0x1c2c2be86bb0d02 0x4ec039880f0392 0xcf3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227352682521),(1,548888),(2,19949194611138482535448580),(4,7416460413526540099737),(13,62870636648581770155008142),(14,8412544059460740776073),(23,16712081592),(28,101167016386695),(31,1035941177416278159),(41,9445818463007428714545),(46,1085495069049110694),(47,69823804902881143901438114),(49,74960817064825511073480744),(52,1126030763626119335),(57,2040043),(61,109414360350873),(63,76473450475233194047455391),(76,113260906021007),(78,97867676246166),(93,14942159953224739758086),(96,1035937876733272169),(101,257511175503540295367743766536),(105,1589788262325731336),(108,19647258394216945212882952),(121,136901949825159),(127,8486430125391533514902),(130,1925297),(138,130857119236286),(139,139103590424749),(141,1153058959735447774),(144,257511175429753319072771342344),(146,34155733401243940500439048),(150,16980582553),(154,86441664369572614550757395),(157,15771828336),(158,69520023813379008008290457),(159,72845418376549429549342860),(170,12986944728737324982289),(183,12617949353),(184,869295893823824022),(185,72845971855448227865419933),(186,207264452050976),(188,66525352976425),(192,1585320400316342304),(199,139104396042430),(200,127008962584745),(201,905324692319305875),(207,16712081640),(209,132506655113417),(211,10773132750418941878276),(212,10773348923201055662084),(222,1058473471150293160),(223,1026915284316102788),(224,1026919682631049348),(226,1324114368627269638),(228,15771828320),(229,69823878703367138647023751),(234,563003284097843229),(236,1035923583082487942),(238,15772426430),(240,89464347903039054343864345),(244,72846414577303799146496160),(245,126035128889807458126962729),(246,3579091724402780667936),(247,1925350),(248,152458630924802334858062705820768063848457),(249,1000352269719158943043914375200),(250,11363757354888204820521),(251,1035941177416278183),(257,76171182140357685976309896),(258,1228895),(261,1806001728584532012),(265,1139539904850829337),(270,10671595667),(274,114859759342582637286236192),(279,8892402627796626940069),(280,69822882502617717389164677),(281,76169411045734638519992476),(282,125355601207437),(283,111225344864159682557190192),(287,71333560125763489279221905),(291,122608431923230),(295,11806479192865823432736),(297,99517547618454),(300,77379886531463047544144034),(314,1603350194404786277),(316,129200737362025),(317,195720251244645),(322,563012080190726176),(327,8633945523490613641361),(328,9224218816401206665373),(334,129196978839605),(346,1157531219254255749),(354,136904701436071),(380,1121499673456427161),(383,139104194666718),(389,15638003877),(391,596757827774519329196113895569),(397,10330856764956007989273),(406,2271899778577775274351287710793772),(407,869298644079050780),(409,8633945525139679756445),(410,9335106449725394895010),(412,9335106447525834768546),(420,37783101282034713646039072),(421,12101532540046194319368),(427,1801474489457164318),(429,1053948428495978658),(433,3416421),(437,869287647956426902),(444,309519165702284252952962400288),(448,14905446628855839596585),(449,104465954152614),(450,127006546477225),(451,101165338615944),(452,15771959448),(453,129200737296487),(454,16980394162),(455,4464580475937247068192),(458,3121529),(460,8560118005452407775367),(461,12349513887),(462,127008962560169),(483,544992736026689568),(487,1585329197751476241),(488,1697914239022841864),(489,309519165813126866224130850848),(492,15053020595190753755202),(495,1391648023146627120),(498,1622151),(503,140751515803838),(516,1585329197751574560),(521,1085495069049110703),(536,1646727),(537,12953493661),(558,136352931708956),(562,1843359),(563,1153054010859184318),(573,3088665),(583,15436906723),(590,139103322226847),(594,138553431392286),(596,9224448524174209990806),(598,1049465719119822998),(599,130857387729097),(600,89464237222577360865640473),(632,30527775292244086824968224),(643,1058469611852537881),(644,15771828329),(647,1080989268317249641),(659,1603350193800781901),(660,1085489568940466338),(661,8892384607899552678050),(662,9445818460808339390640),(666,1751936540138848260),(667,208924121587772),(668,138554573168812),(669,138554371768492),(672,1648378493358686254),(675,141303285039282),(680,1080995317645164718),(687,96716463884617087231197205),(688,104465752727702),(689,20771337592410081520240230993746149422),(700,27112964198),(709,1139523965221388420),(713,1769950938648330244),(714,1711436585125814325),(718,15771598944),(720,17181909173),(742,139104932864184),(743,15771402312),(746,16980467905),(748,1842008532686258180),(749,70728949664524332602507421),(750,1787965337157812228),(751,1823994134176776196),(752,3579091706258489769992),(753,1751958533056086060),(754,1819512527466643500),(755,16711491689),(756,1842030525603495980),(757,99516138307731),(758,229252201357332),(759,3547445),(760,711652310518341665),(761,18858582120),(762,3186959),(763,3547409),(765,4464580457792821968904),(766,3837359668177857486856),(767,9335137997464989507746),(768,1153054011261960382),(769,2435105338364073656324),(770,262470492037476332793191841836),(772,3449113),(774,3514649),(775,3547417),(776,3318043),(777,2213847997219529244692),(778,3547421),(779,3547423),(781,3252517),(783,3252519),(784,3285287),(786,11806353092076257017881),(787,3481897),(789,3547433),(790,1769972931565568044),(791,129202817826910),(792,1783483730447679532),(793,31435650338658765257310216),(794,277330607695589446404865884176),(795,16711983273),(796,1071984270166999241),(797,510091749819190306252889702534),(798,132506655146185),(799,180758892994059742028757147670),(800,3121461),(801,16711999657),(802,130857387729065),(803,1031427681110368429),(804,136905171460297),(805,1818783),(807,16644825208),(812,3547457),(813,31435650338658763311153177),(815,3449161),(816,3481929),(817,3514697),(818,14942340130748496445506),(819,26643202150),(820,14610298737421724516418),(821,26844528742),(822,99135754491495030974652441),(823,19647332235236435579551764),(824,2157929588235161008942404607959758222842691398937576988697),(825,3318111),(826,257520847315853515631546736648),(827,14631420067),(828,1058429482295869503),(832,3514721),(833,123159933730912),(835,3023205),(836,209464213700709),(837,3481957),(838,206716307120201),(840,1603340298196131876),(841,8892384612847355044002),(842,80273342496875),(843,14899863753),(845,16980582584),(848,3481969),(849,106115221569702),(852,124804368744580),(853,756685010740740136),(854,1026900988382969956),(855,900800198816596040),(856,106115624247446),(858,846777897163235461),(863,864771401797632064),(864,139101174169624),(865,229256563884092),(866,2531609),(871,77378373754336014173970577),(875,1818771),(876,657604719426961424),(880,119860593098776),(881,8634116660276118233255),(883,4612172442925433061408),(890,103366241099940),(895,1044962122310951047),(906,70729171038960717128810646),(925,1080990362527146057),(935,1031423832416788613),(937,9224444022223850012834),(939,17181794529),(941,544992734415994888),(943,17181909145),(949,8892402627248280846502),(956,136904567095465),(958,126458737049800),(995,139104327958556),(996,9335133426783810166805),(997,10330415389101976133654),(998,131955221045360),(1001,8560068465856640852101),(1037,2892057),(1038,11074158726),(1039,828761848849604741),(1041,1695942),(1042,3416445),(1044,23690453100),(1045,563009333559541792),(1046,1071984270166614182),(1047,14899470489),(1049,1157562001754161216),(1051,11806479192865621934111),(1054,101166211129494),(1055,101167016435862),(1056,101709120864280),(1057,1044962122311188649),(1058,127007083143315),(1059,2892097),(1060,1445708813008764960),(1063,15503794326),(1065,8412724170455587283040),(1066,15100723271),(1067,16711753897),(1068,1085498914319466658),(1069,101167016517767),(1070,905332937381265540),(1071,846777897163530409),(1072,104465953898643),(1073,1441256888481480736),(1074,1302681),(1075,1925301),(1078,101715093651496),(1079,1044962122310688903),(1080,3416373),(1081,1116972980930379896),(1082,13490110599),(1083,8855464059666629992472),(1084,571989054014914218706867503236),(1085,1071984270166769833),(1086,128655679652002),(1089,3449209),(1090,12148088965),(1091,16779067539),(1092,869294244422164616),(1093,711649014467035166),(1094,12349366422),(1095,209460992057364),(1096,68723503702036),(1097,68723033743385),(1098,16779059393),(1099,20737663036),(1100,562982942327210004),(1101,279804976653788186213557207060),(1102,15168397490),(1103,176475643224084),(1104,581655),(1105,4612194980714644938793),(1107,16712007861),(1109,16712081639),(1111,140754468847838),(1112,27985420348),(1113,23690453052),(1115,12349513892),(1116,1603338648726970409),(1117,1017916331801280674),(1120,3579091724402914983968),(1121,1585329197751541792),(1122,633898146676441616215547707565),(1123,563003286043983904),(1124,138000387637410),(1125,12349489311),(1127,4612172442924828983328),(1128,2695465),(1131,1261090910939324424),(1133,67102393593621030745907350),(1134,8855464086055177527368),(1135,8892402627794478932049),(1138,99136086609449551411879944),(1139,99136086609449551411879961),(1140,16711590052),(1142,12101573076292473528390),(1143,137454927200319),(1144,1080989261941514281),(1145,8633945525140149616802),(1146,8633927506343123763357),(1147,12101532540045925490705),(1148,3023201),(1149,34156139369260888378179616),(1150,1589827848435736646),(1151,89464680070542517336350758),(1152,7379454324941129851014),(1153,101167217918125),(1154,2695449),(1155,279803768023161506162335227924),(1156,136901815607460),(1157,756683907134595081),(1158,3579028655863706583048),(1160,9335097462319832473764),(1161,138553901154425),(1162,1337586683192983560),(1164,13134644792564009181220),(1166,1080987069898621127),(1167,19647258394216945212899348),(1168,140754468847806),(1169,10330505466592283009046),(1170,37783101313542317509255200),(1171,137454927200415),(1172,10330415389651463372805),(1173,89464237222577360865640456),(1174,1481701871268839432),(1177,4612194960923435540512),(1178,176478126473248),(1180,16712007833),(1183,131957436235919),(1184,11806208974137992675345),(1185,7084252354570109820981),(1186,11806479192865219412000),(1187,11806479192864883712025),(1189,279796513545776008663348224020),(1190,89464347903039054343880729),(1192,633896029395852146902847193233),(1193,62870636662092569238446216),(1194,136904298733752),(1195,127558852845743),(1196,17181909161),(1199,15101190342),(1200,1622163),(1201,136349576364152),(1203,136904567234744),(1204,109413756452999),(1206,136904701452472),(1207,127005942497455),(1209,633896029395834128106291200157),(1210,12349366425),(1211,1153054010859184288),(1212,69520245219349387025907865),(1213,905324690909896837),(1214,1711436585461653564),(1217,9445872513900143747260),(1219,1022420481855627428),(1220,15101116566),(1221,1585320400047570961),(1222,12953493654),(1224,67102393539577835217404049),(1226,9298023808193663434908),(1227,1031425481885761669),(1229,1004371442890407968),(1230,1843350),(1231,37783101282017120587423776),(1232,8633904988344852693142),(1233,12148007065),(1234,138001058799780),(1235,14898749463),(1237,12349513891),(1238,1071984270167023814),(1240,9445818455308029493410),(1241,1080973869852729385),(1242,1080944183911415920),(1243,1035908187637710950),(1244,684627416702812184),(1245,1008886589873487968),(1246,810728206269186100),(1247,702641815212294172),(1248,1387164214124421140),(1249,1387164214594281513),(1250,1026930674324283433),(1251,1878056573977665577),(1252,136354073264248),(1253,1878060425221546020),(1256,1116976830361927800),(1257,15705317599),(1258,8633904986695585251478),(1259,1697892797807820832),(1264,810733703222796349),(1265,8412616116501197168692),(1266,9298185943824139755625),(1267,8892384612846750998664),(1268,1085494515803168934),(1269,1878069771674361916),(1270,810732055700734004),(1272,132506655146153),(1273,132506655170729),(1274,12987016787980630630425),(1275,16711688376),(1276,12101573076292473528328),(1277,1265564827913945120),(1278,140754468716734),(1279,15503376519),(1281,123314603042287727034376258),(1282,1585320401255530527),(1283,159),(1284,11806425149670160670752),(1285,1657386792460812336),(1287,99516473909395),(1288,12953493663),(1292,128657491828935),(1293,131956026753136),(1294,623997346814183088106639982782),(1295,9445858997602965242062),(1297,105563250229278),(1300,136352932012152),(1301,12617949348),(1303,8560081976655523119113),(1304,1116980128896811128),(1305,1695945),(1306,139104865599608),(1307,113812742332566),(1308,139103120662718),(1309,14899789983),(1310,4612122919272651685917),(1311,563012083076890725),(1312,15503966409),(1313,896302094599389212),(1314,1657386792460812368),(1316,140754267390145),(1317,16980361409),(1319,139104396099806),(1320,1818647),(1321,4464580457792821968916),(1324,3088713),(1325,25502392427),(1326,1085495069048881318),(1327,208915598417979),(1328,139104194642110),(1329,7674638256168252850309),(1330,21542936680),(1331,4464580475937112850464),(1332,12986944721041146249247),(1333,104465551376543),(1334,119860593426496),(1335,132506654941353),(1336,1794246),(1337,9187550532977523704007),(1338,1121527164670107874),(1339,1076486768202145926),(1340,1076488417469587590),(1341,3088737),(1342,16711950520),(1345,563012082808430652),(1346,4612194982366663942197),(1347,1157547712130105494),(1348,141299593429127),(1349,1818777),(1351,1697910392141512736),(1352,139104194404542),(1353,16711614569),(1354,1035950523265114246),(1356,62870636653085369849487496),(1357,8855193826645483528232),(1358,1153058409979617464),(1359,16711950517),(1360,194072191836261),(1361,13134590746619634556964),(1362,14020966716623856967712),(1363,9445818456959444656288),(1364,4612194980714980483113),(1365,103366442524806),(1366,34155991763769906499420168),(1367,1153054010657718447),(1368,16712081577),(1370,15436030019),(1371,2040001),(1373,1695894),(1374,16712081609),(1376,6789163014883583901841),(1377,139104932839614),(1378,140754200355017),(1379,1040432680939102358),(1380,1892559),(1381,1585320401457127455),(1382,11806208975237504303121),(1383,16712007905),(1384,140754200355045),(1385,1818759),(1386,72846340682231216505757705),(1388,10330505461644010897425),(1391,1387144422915022868),(1392,193524851810398),(1393,1153054010657857726),(1395,99516138332307),(1396,1071984270166794406),(1397,111225344864159680946511889),(1399,2695489),(1401,111225344864159681416273961),(1402,9150634525732254580777),(1403,11806353092076257116189),(1404,1035949973911961734),(1406,8560329682881567031432),(1408,27918278760),(1410,106115221471382),(1411,1040437629144080534),(1413,1843353),(1415,101165338640517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a127c165049d 0xd842db84750ce2 0x219c3d3824f0f76 0x86428c851d0cf2) (w 0x18bc1c4810507ba 0x1aec34086bd0cb2 0x203c0e4870b0afa 0x416284813b00e6)) (q (w 0x147414e88ef06ed 0x72608284550a32 0x19640e485d50f75 0x1cc407857d0d7a) (w 0x219c3d3870b0426 0x203c13c88130b3a 0xf020e4c13b00e6 0x203a109c3e707d2))) (q (q (w 0xdda10cc07314ca 0x1eec19082190a0e 0x1d5c0ee85cb069e 0x1c2c3f588670f4e) (w 0xd842eb41dd8392 0x146428e85af0b6e 0x164408284550aa6 0x4ec0e481dd08f2)) (q (w 0x203c09d827900e6 0x107c2b4410580e6 0x2c2c082413b8b8e 0x103437541c98fd6) (w 0x1ac07e41dd8902 0x14d42fc80c88433 0x9e64eb857c8193 0x16dc23a8acb0e8d)))) (q (q (q (w 0x1a041a785190a3a 0x203c0e4857d0d76 0x6f21c4c7bb00e6 0x6843fb81ef09d2) (w 0x9cc40585ef0562 0x15f435e865906ea 0x203c43387a70712 0x6f63dd879100e6)) (q (w 0x59c3a38ac10dd5 0x3840e4827902ae 0x4141758073101e 0x6f63dd8389037a) (w 0x4120f7c3cb0855 0x5fc0ee41018202 0x7bc3ee8101028e 0x6740d087f7093e))) (q (q (w 0x1aec2f786810562 0x146c28b857d0d7a 0x7240828073101e 0xb9c35887a7037a) (w 0x1e440de810501c2 0x2002080c1bd06c2 0x1cc4078577160e 0x6f40bfc10505f6)) (q (w 0x40608280e10202 0x1eec14e88670f4d 0x1ec21541018202 0x4140708101020a) (w 0x414070810102fe 0x40601d842e80f7 0x414070820500f5 0x137427385ce80f7))))) (q (q (q (q (w 0x5fe03d8073101e 0x20740f281e7070d 0x1f7426d87f7093e 0x1e4437f8639096e) (w 0x12fc1c5880102fe 0x1cc407810500f6 0x1ce28c85170a36 0x27f203dc4690939)) (q (w 0x9540ec41058b7a 0x1c4a0bfc145007a 0x90c0e241bd813a 0x20220e4c1df03c6) (w 0x1ec3cf41dd8aaa 0x26c203dc7370f5a 0x1c420b9c1730682 0x79638186f1089e))) (q (q (w 0xa8c16b81971341 0xa8c481807305c2 0xb8416b41e785c2 0x8161398a0a83df) (w 0x12e214ec6c10e21 0x65c10f42fb83ae 0xb5416b835906ba 0x640f1435980e6)) (q (w 0xb84388435d802e 0xe2615181ee870f 0x18c21c5c61d0391 0x150c4d6426384c6) (w 0x1d6443e43cb89d2 0x18c21eec07306c2 0x98a1f3c26d04ca 0xc64158426384d6)))) (q (q (q (w 0xd441a9863084d7 0xf601e81d887d3 0x113e0cc819705a5 0x127624685430ed5) (w 0xd6a173c2e70d45 0x1cc10f435b80e6 0x141e03988f4843f 0xcca284c07311e5)) (q (w 0x1cc4b9433380e6 0x1466039887c8a2f 0xce219ac0730669 0x1cc4d0433980e6) (w 0x147603989d48a37 0xf822cec07313cd 0x1cc4a843e180e6 0xa3e039828e8b9f))) (q (q (w 0x17fa2eac07313a5 0x1cc03f45f980e6 0x14ae039852a80ff 0x7a22edc0730bb5) (w 0x1cc34941e980e6 0x18be0398a188bff 0xc3a12cc07304b1 0x1cc3a9430f80e6)) (q (w 0x19c603986e28c73 0x2042039c0730e29 0x12743b6467994b6 0x19fe0cb87690eee) (w 0x156a349c9a30e25 0x1bdc294469d84e6 0x1ef40b6872c8d6f 0x1b8e27a8a5c8d83)))))) (q (q (q (q (q (w 0xb9e0cc819705cd 0x1bae189831d0bc9 0x1b4a385c3270e31 0x2c44546d382c2) (w 0x141c42f47158022 0x7ba395c36f0a32 0xa3410f41ef839a 0xd9c10f47478502)) (q (w 0xa7437e436786da 0x1d4e4c687ac86db 0x7ba039c51900e5 0xaac56341ef8546) (w 0x150c14685648eaf 0x14fc2ac476389ea 0x1d9e1518ac68a7f 0x13ec56385731085))) (q (q (w 0x1dbe0e782d28ed7 0x7460e884ef03fd 0x1dce1b388db043d 0x3c0cb836b0e29) (w 0x1c5643c876a86d7 0x6740d986910fe9 0x156647c85588ed7 0x24423bac9d10a35)) (q (w 0x23241484791835e 0x59c4c54291843e 0xde613b83788f4f 0x7423ddc17b0721) (w 0x14e424f41d190de 0x1f7622183e08a73 0x5f407c80550db9 0x24fc2db417d828e)))) (q (q (q (w 0x169441647eb828a 0x16960e78ac705b2 0x1fde241884706f9 0x1692400c9690025) (w 0x5a410c45a589f2 0x8662778afc82d3 0x120a405c2e51609 0xfa2208c1630822)) (q (w 0x65c0fd480f8bba 0x9bc1be4813832a 0x209e20683c49043 0x27f208bc11706b5) (w 0x20c62c485b107f2 0xf9a41ac6a1046d 0xf9e0e481e30c3e 0x160230fc25705b1))) (q (q (w 0x25c10f48398a02 0x1e2426e87e4812f 0x210e4d987869077 0x12da423c54f1521) (w 0x1374382484b8a9e 0x21461ad82d2909b 0xcd41a1835b108d 0xd0e36282b6866b)) (q (w 0x212a299c5330ec5 0x254a338c21f0ce2 0x56c39146c5850e 0x211e2a889208ec7) (w 0x2b40528251053d 0xa7e02480f884a3 0x211a425c165120d 0x56c06c48479062))))) (q (q (q (q (w 0x13447240d980b2 0x1a1e343869c809b 0x27e234ec2670dd5 0x5e00b835d11a2) (w 0x226a424c84906f9 0x8c043485f82b6 0x219e235842e810f 0x1d9a3a7c2a30e9d)) (q (w 0xbac1cc476785be 0x21a626388b88733 0x812004c2f30011 0x1744553420589c6) (w 0x1fe23a807e8ba3 0x1692148c5070521 0xb7c39545a585da 0x5ce1b281728e57))) (q (q (w 0x5ca1e9c4d707a5 0x134c40141738b92 0x15c416d486b89ca 0xd9c4c8877290df) (w 0x21e60ad80f48ee7 0x1bc243ec10f0281 0x1dd243fc15f02ca 0xb84151874f1206)) (q (w 0x27143c3474f8ef6 0x213642686f88eeb 0x27143ba84db0f15 0x26cc54d88428eeb) (w 0x1e3c27188089087 0x63c29985189103 0x231433845338b76 0x66c4f848a58e8e)))) (q (q (q (w 0x130c3d145338a66 0x214c3f348a98f42 0x1c14261870690a7 0x22d62618724915b) (w 0x22e63b484c30ed9 0x22f626d84c30fb1 0x22f43eb84cf0fe5 0x65c0cd805c917b)) (q (w 0x15cc154867080bb 0x73c28c82d3117f 0x1f7c26487d8919b 0x21c643889c091a3) (w 0xac0e248d38c0e 0xc74124862d0c3a 0x11141f041c58626 0x12062ac84808493))) (q (q (w 0x3d22acc3611061 0x17cc07d461d9036 0x18b602c84e70be7 0xdea189c3130701) (w 0x51234ec3770d3a 0x82c1ab481b8126 0xd5e30789288417 0x179208fc11f0145)) (q (w 0xdf218ac3150646 0x88e18e82b70446 0xe2a18ec16504f1 0x51c07c43238b26) (w 0x1a342058a8e8717 0x23560a887368b27 0x195c2afc55f03c5 0x3e4305860d0c4e))))))) (q (q (q (q (q (q (w 0x1f7c26c87d691b3 0x137c0e448db91e2 0x58456c41c98342 0x1964315855e91c3) (w 0x238e4fd80f88abf 0x1a34472ca7b13e9 0x8c00f80a491d7 0xc06448ef874e)) (q (w 0x5e27280168193 0x212620582731091 0x1d5e17580d50ead 0x1eda1efc3df1385) (w 0x1543f048f18aee 0x66c2ba48f38dde 0x30c46948f58332 0xd0c07d47cb8f96))) (q (q (w 0xf121a1c31f0186 0x13f40cf48d3925a 0x117e22f811a91f3 0x23420acc15915b1) (w 0x6841a1473b8e76 0xba42c2434382b6 0x1f7c26687d891a3 0x132c3c6486b90d6)) (q (w 0x241e43587930f0e 0x6a487c6650701 0x87a00dc0a90472 0x13c4944287850e) (w 0x81610288089223 0x1ffa48bc5bf0f71 0x14540ee418f831e 0x29ec2be41dd8a26)))) (q (q (q (w 0x6960d284968a2b 0xdf224bca4b0f71 0x260c188848300a6 0x19642dd85890a5e) (w 0x14e35d86810d7a 0x14be38384c90e19 0x246e3da84db0f61 0x248639384c90e59)) (q (w 0x24b63db84cf0f61 0x1e72497c0c315bd 0x1c02498c7a3099e 0x1ed249bc707099e) (w 0x3e249dc7bd09aa 0xb7c1c1493d8292 0x136c3b04383839e 0x1a1c551493f8ed2))) (q (q (w 0x19844fc44c7898e 0x1a1e1fa85508cc3 0x21bc21782570966 0x1f6a4a4c5b30b6a) (w 0x1e3c3ff880914de 0x253e2bb84dd09aa 0x87a4a8c463084d 0x163c20984b5118a)) (q (w 0x17fc2d8856f0b1a 0x104e1b085c90a86 0x13543ed81910fe9 0x16c6404888109c2) (w 0x22063b884bf0826 0xcd422a8ae1072d 0x1fa433c8917092e 0xdcc3b883af12a2))))) (q (q (q (q (w 0x1a04359882506c2 0x1a84505825f0d76 0x2024440857d0d72 0xe5c1888536866b) (w 0x118c2e581851496 0x102c20787e90dd2 0xcd43ed439786c2 0x282c0ee825f072e)) (q (w 0x1acc35c88250d42 0x1ffc44088090afa 0x1acc4128a5a866b 0xcd40c788110afa) (w 0xcd63ff83611102 0x1e920c7c18f0cf1 0xb2440885950c8e 0x144c274849d00a6))) (q (q (w 0xddc18887710a32 0x19641b8874502ae 0x1fd2029c34f0d7a 0x63c029827b84f6) (w 0x15f435983630ffe 0x64413d40538f72 0x7743c7840b0fb6 0x1a840298809040a)) (q (w 0x15f435986b906c6 0x1f6a029c7b90ffe 0x27cc257878f09ce 0x253a0c7c5b10a86) (w 0x63e0c787f509b6 0x14e2be839500a5 0x1ffc2a182ff0cf1 0xb7c0fd419188c6)))) (q (q (q (w 0x14644fe42ff8ed6 0x165440885bd0f22 0x123427782ff0f4a 0x73c23187710a26) (w 0x282c3c7825f04f6 0x1a840c88809040a 0x1acc35c8363104a 0x1ee402987e90afa)) (q (w 0x14e0c787ff066a 0x12e20c7c7ff0af2 0x12ea0c8c3af09f6 0x1ffa102c42f0b5a) (w 0x16942c1405380a6 0x10a213dc4f905da 0xbfe41685810b46 0xcd602985811019))) (q (q (w 0x16e440883210dcd 0x1ee4384814f066a 0xd3c1b082ef0e8a 0xbfc16d82d7013a) (w 0x14c40687ff0a26 0xcd622383e085ff 0x270406187291576 0x1d7a1cac78f0fea)) (q (w 0xbbc21482d90b4e 0x1a3c2f783950e12 0x13ac3fa81a10d22 0x203413d878f05fe) (w 0x10aa1cac7ff00a6 0x20343ff8395058a 0x2494404439580a6 0x144c2dc85c11022)))))) (q (q (q (q (q (w 0x1604176878f072f 0x161c17487b9029e 0x38438480ed0e8a 0xd5422d8136892f) (w 0x53c0a8802d0212 0x3e40ef81c9017a 0x183c315861701ee 0x1640d086910d1e)) (q (w 0x1fd43ed878f0f96 0x125c27584f709f2 0x3b407087450e12 0x8241ea8395019a) (w 0x18443ff83d7040e 0x1884406818f0ce6 0x14c333864d0cd6 0x1a544cb8000805b))) (q (q (w 0x384073878f0e12 0x146428d80f30706 0x1fa415187711206 0xb43d282e314fa) (w 0xb6029880d0ffe 0x16043f48165072d 0x161c17487b91312 0x1e3c16289390e12)) (q (w 0x1e9424b827b05fe 0x203401684bf114e 0xf82016c7ff00a6 0x10a455d805388d6) (w 0x4262318a4081e7 0x290432485a31589 0x1a2c3648594826f 0x63e28981a10d22)))) (q (q (q (w 0x20220e4c1f705b1 0x2b3c1dd82730a0a 0x53c40883f5119e 0xb2c3a28ac30b6a) (w 0x26742138ad301da 0x1e3c2e184630a26 0x1ee417187a505da 0x15dc016420785d2)) (q (w 0x77420587da8413 0x1b243c786a110ae 0x594467859504e6 0x17043dc88111012) (w 0x144c2c28ab70d36 0x43c741dd9526 0x230a13dc96710ae 0x102c52286a50d02))) (q (q (w 0x1704404827b0fb6 0x5442c38585097e 0x7743d2839b0e8a 0x8244068a7d0fd2) (w 0xe3416380f283bb 0x157c07d4209891e 0x9cc52286a70c1e 0x1f6c40480590816)) (q (w 0x12fc0b2850109fa 0x8240c7881084f7 0x160425f827b0fea 0x1e943dc8165072e) (w 0xbb417182e90f1e 0x8262bb880c831f 0xb425081dd031e 0x81c104418f8e12))))) (q (q (q (q (w 0x7740c787e90942 0x8220c7c02d0e12 0x161410441dd85de 0x81c2dc8208840f) (w 0x55c415420783ba 0x144c22a84750e8a 0x20344fb87b91516 0x2c2c3f488110aee)) (q (w 0xb40c781dd040e 0x63e2a289ac805b 0xf120eec0e105b5 0x183c33180f9134e) (w 0x1762103c6bd0d76 0x8261ec80cf01a2 0x9ee0b0814f0da9 0x78a163c04505b5))) (q (q (w 0x68402c892b0486 0xbfe253848e8487 0x34a1aac4610d2d 0xed425a40d380b2) (w 0x39c00943958a9a 0xc94090439781de 0x18c2090c16504d2 0x4121cdcaa514be)) (q (w 0x13ac25a410588c6 0x39c05c43d5891a 0xc7c44d40b98556 0x116e0d681f887af) (w 0x80a230c5d311a1 0x1ac0094203803e 0xbac0e781ff0732 0x66c25c43998eae)))) (q (q (q (w 0x14a24bc3af032e 0x1642fd44a788e2 0x66c0cb84bc895f 0x151617789748a6f) (w 0x2aa43b484eb0a71 0x66c0ca820f0b22 0x162447a45798eee 0xba2d1c77f0b07)) (q (w 0xc841ba402f85de 0x16962dc884686eb 0x1dea2d8c2730d55 0x7722a2c6f70a8a) (w 0x138433f45bd869e 0x3c00586af09b6 0x28bc3a845fb8022 0x8dc57983c504be))) (q (q (w 0x198c0cb81950816 0x184635c86a10d76 0x1844310cb0b0ec9 0x44007800b0d5e) (w 0x17ec02e87770d1a 0x12e425b83a90a7a 0x2c357819b032e 0x1afc3b68011001e)) (q (w 0x17ee008800f0016 0xc4419082bf0ea9 0x9e2308c1950332 0x1844310864782ae) (w 0x219444585830efe 0x3c008800b0d7e 0x12fc0cb81990b7a 0x163447a45bd8bf6)))))))) (q (q (q (q (q (q (q (w 0x10b62d6842c8bf7 0x65c0cc81dd01c2 0x18862de876d075e 0x16f431083af0a6d) (w 0x65424f45378eda 0x15dc29b45bd8336 0x10aa29bc5450dee 0x15160708a8b152a)) (q (w 0x18862c485bb1305 0x19360a283f7085d 0x1bda333c3eb0775 0x26aa335c53705ce) (w 0x11f2339c75505e6 0x118c245445988b2 0x23ac29b46798b96 0x1a463bb868f86e6))) (q (q (w 0x4c405780330c05 0x3ec4a6835d11ce 0x18ac32f837b01f2 0x1a9c34f86590c1e) (w 0x1641398af30902 0x1a443bd85030d56 0x1d74007800b0022 0x14dc0b284bf0a7a)) (q (w 0x2be3bb840b06e6 0x9cc4738aef06f5 0x29842eb435d82ca 0x115429e84818b6a) (w 0x2bc2de4691869e 0x175c29085b50ed2 0x155428f85830efe 0x11e42a9834f0d22)))) (q (q (q (w 0x5942c984550816 0x14dc2be86b90d42 0x2c43984e106e6 0x162a057c00f0022) (w 0x2c00884bd076a 0x15560cd8197001e 0x4417b85b10c49 0xdcc29b800f0016)) (q (w 0x19641278755057a 0x14dc0ca81990d0a 0x1dfc347877b06e6 0x14dc0b288c30b06) (w 0x151c2c042f786e6 0x151e0cd819914ea 0x15e42c5c0010ea9 0x4427c84eb0d56))) (q (q (w 0xdcc29b800f0016 0x1db42a985470b46 0x247a2a3c2f7015e 0x1aac02c827311b2) (w 0x113c16d82ed019a 0x3c00581990022 0xc841b98537032e 0x132c1b9853702ca)) (q (w 0xd3c05785a50efe 0x151c250855305ee 0xb8c2274547842a 0xd3c05785470eaa) (w 0x54425740af85ee 0x222c43986ab1086 0x3b44dc82e905ca 0xb6c0ee844f019a))))) (q (q (q (q (w 0x2c0cc80110aa6 0x1d641de8197001e 0x2bc10783dd015e 0x6541078538815f) (w 0xcac45141dd8336 0xf760d089ca85ef 0x13542be86c30d65 0x3c008800b10e6)) (q (w 0x12be2c1877f0a42 0x1d542578311057d 0x25f2257c1950332 0x1acc41289cb055e) (w 0x135429084af0afa 0x2c43985830efe 0x1da2257c00f0022 0x2bc3b084af073e))) (q (q (w 0x14e62bb89b6895f 0x1da4057839f0ec1 0x162c4388b008a8f 0x135433584910d56) (w 0x2c43984af0a8e 0x22322bcc00f0022 0xd3c127458b85be 0x3342c582db137a)) (q (w 0x1af432c860f01ea 0x65c0cc81650afa 0x12bc2a384d50cd6 0x2c43985830efe) (w 0x162e2bc800f0022 0x1b6414a82e503f1 0x440058197032a 0x162c3ac8579001e)))) (q (q (q (w 0x13ec3b645a5808e 0x1b6414a81fd0aee 0x294c07b8163008e 0x654007800b0022) (w 0x1af43078761032e 0x10442d245b18afa 0x19ac2be86bb0d02 0x2c439854709aa)) (q (w 0xdaa208c00f0022 0x33420880fb02a2 0x15f435e860f0b62 0x12bc2a384d50cd6) (w 0x3c008800b10e6 0x162c3ac8579015e 0x104628081dc86d7 0x7fc40980750541))) (q (q (w 0x8540cb8195041e 0x66417486a280eb 0x1d52150c36b032e 0x65418883211212) (w 0x142c1768074895f 0x1afc257899f0ea2 0xdac20886ad0efe 0x442a980af0ec2)) (q (w 0x1afc0b2800f0016 0x44007800b0542 0x1d9203ac66b0b06 0x2be174807512aa) (w 0x1d92150c4eb159d 0x1d521b5c075159e 0x1d43b28aa9153e 0x2c00880af0d7e)))))) (q (q (q (q (q (w 0x15543bf44af801e 0x1aac27b8a79095e 0xa84356836b09f2 0x2c00880750eca) (w 0xb2c4c444af801e 0x1d5226ac5cd020a 0x4435f8aa90b42 0x170c057800f0016)) (q (w 0x1aac25784d50efe 0xa84356836b09f2 0x2c00880750eca 0x26ac3aa42a1801e) (w 0x25f21b5c2ad05c6 0xa844db84c10d12 0x2bc35f83210a42 0x26f4007800b0022))) (q (q (w 0x2c008877f06d6 0x11343b242a1801e 0x30c06c436b80ea 0xb8c4de836b137e) (w 0x77428186ab04e6 0x14dc2a984110d5e 0x1dfc15087690c22 0x2c00880af0d7e)) (q (w 0x1d942e18585001e 0x1d43b2844b00ea 0x66416e86a2815f 0x86c2c1834d032e) (w 0x66415f40d9841e 0x27206cc0d9032a 0x5841be419581da 0x53c445419984ee)))) (q (q (q (w 0x1d840c8875083bb 0x132427084e30eda 0x2bc439819b032e 0x64600780110016) (w 0xdda06cc36b01b1 0x441a7837103ba 0x19da0cdc00f0016 0x113438b41dd887e)) (q (w 0x1af42f782b30186 0x1d43b281910afa 0xc8405788730a6e 0x26f42c1877f0d7e) (w 0x44005800f01b2 0x3661b085b4815f 0x85452083550aa2 0x3620c8c5cb08c6))) (q (q (w 0x172c23183bb07ea 0x3641da81dc81b3 0x118c21385530322 0x1d43b280af001e) (w 0x2be076877280eb 0x287a0c8c0750025 0x73c28841dd89ee 0x12d2107c4bd096a)) (q (w 0x15bc2c6858f114a 0x171c08d854309ea 0x15d421e83e0842b 0x205210dc48d076a) (w 0xe9435442a189ca 0xdae2148ad301ae 0xb744c680410d45 0x3740f740418546))))) (q (q (q (q (w 0xb0618582c083df 0x1942185c1671281 0x24540f144119396 0x12be02c88e2887b) (w 0xed40c744d582a2 0x30c1958898831f 0x2b41f880a289ef 0x174c54e417b82f6)) (q (w 0x13e645988c287e3 0xcca1f8c2e907e1 0x24d418542838506 0x9cc1ba430b881a) (w 0x1484366859486eb 0x12d41fc84268a8f 0x154602c8206896b 0x49a2aac3b512bd))) (q (q (w 0xcac15b40b5816a 0x10e408942b78186 0x78627381e08227 0xf822bcc0bb0701) (w 0x29cc1ea458b88da 0x54c56643d5891a 0x14b62e3852c8b4b 0xf822d8c2cb0b69)) (q (w 0x254416585b507ea 0x118c2e1858d133a 0xb2c21445bd94fa 0x29f42de85b30b9b) (w 0x114a2dec4630b86 0xfb41f045d387b6 0x10fc1f043ed886a 0x96e12d809a8cd7)))) (q (q (q (w 0x14a33bc5c30ebd 0x16e4344cac31062 0xea41ae468f8f5a 0x16f4165879f0856) (w 0x1e641a787810df6 0x1e74347811705de 0x13f428185010f52 0x16e42c285810eaa)) (q (w 0xbfc215435d8f5a 0x162416182cb0aea 0x1eb42dc85850b02 0x1eb42dc868906ba) (w 0x3341d488d28587 0xf8217fc429084e 0x39c4de435d882a 0x2542281c0ef0a03))) (q (q (w 0x2b3a344cad314f2 0x80c24f468f89fa 0x13042494203836a 0x27dc3d546918a42) (w 0x5ca34bc7ab05d2 0x115417f417388ea 0x102c2728059095e 0x43e08783e085ff)) (q (w 0x9b6272826d0ab5 0xa0e28b82830b9d 0x15d2257c3a910cd 0x2dc2ba443b8876) (w 0x123421b8886816f 0x145c0c783e08a2f 0x173e37f83a5137a 0x138424687810f52))))))) (q (q (q (q (q (q (w 0x12fc3ce893109ce 0x187630e84828d3f 0x1a7a352c5770f45 0x129c520469f873e) (w 0x1a7c4f188a90d4f 0x1afe2aa866a8d3f 0x26f2361c4a715a5 0xf8428b86c3074a)) (q (w 0x1e0426a86fa8d87 0x13541d289ec89ab 0x13b439b879d0816 0x12d422a847309de) (w 0x2aec1da80cd084e 0x123435f879f0d86 0x13a42e744b58f52 0xf8226ac48d096a))) (q (q (w 0x1643ad44ed8a2e 0x18f41e5879d0752 0x12d426a8781091a 0x27fc00943cb8d3e) (w 0x1d541d289ed09da 0x13a40c783cb0df6 0x2b4c1dd43cb896a 0xfec12d44b594e2)) (q (w 0x14402585dc84b7 0x1e7427087a887f7 0x13b61f68a4089ab 0xfb428bc91d084d) (w 0xd72276c6bf09da 0x46a1aec4ed087e 0x2a2c37d44ed8b92 0x173e223871b02ba)))) (q (q (q (w 0xfb41f5c3eb084d 0xf842e783c68d87 0x1a7c1f683ff0d86 0xd76352835d0f3e) (w 0x1ea43d083790db9 0x12242e888390836 0x16cc1a782c313c2 0x56c24383ed086e)) (q (w 0x1a5c3cc84430e36 0xd743d586770df6 0xef453c8ace86f3 0x106c1bc879c8837) (w 0x10dc5698a710b5e 0x1e7c24386c307c2 0xde61ae87ab07da 0x16bc2ae81dd0841))) (q (q (w 0x11e41ed84370b02 0xfb41ae87ab06f2 0xfb41f583e083bb 0x170428b41dd83ba) (w 0xd743d583ed03ba 0x109a0eec37908f2 0x7761f681dd0792 0x20c2072c0e51379)) (q (w 0x10ba1aec5bf022e 0x28cc12442cf859e 0x1eac35386a486f3 0xf821e4c5910586) (w 0xa6c36743eb9466 0x15242388a4e87db 0x63e274818e8837 0x122a057c16b015d))))) (q (q (q (q (w 0x39c16b442183ba 0x37c21544378556 0xee01d842a8887 0x3ca244c4570c09) (w 0x8f429d448b81c2 0x39607580e4847b 0x43a29dc16315b1 0x43e0a281410126)) (q (w 0x18022aec58d143d 0xd4c2b145cf8b92 0x59441b862506fa 0x17462008a688ac7) (w 0x19a2300c8590c71 0x15fc2d8462587f6 0x179c1e0457f94f2 0xbfc33e87810cbe))) (q (q (w 0x67c3d488c30816 0x67e066848b0df6 0x230c17fc40b11f9 0x15fc2c285c10f52) (w 0x1e7c0b2819f097e 0x10a43cc83a90b7a 0x1eac34b842715a6 0x67e3ce848b0df6)) (q (w 0x15fe1d08397109d 0x1e422f3c4d715d5 0xb4a33bc48d09de 0x15f2353c5b70ae2) (w 0x109416d46cf89ce 0x13d40e7882d0976 0x1bfe0af8a3c8dd3 0x1c5e06780d1101d)))) (q (q (q (w 0x183c1be80f904d2 0x1b3c13c86bd0cb2 0x1772394c4e7029e 0x178a3a2c0cf01a2) (w 0xbea2f1c35306a2 0x23242ba43b38766 0x85c008848d0546 0x8ec15f42178422)) (q (w 0x87a11dc1b9093e 0x4410b823b12ae 0x4a10bc2a3091a 0x6444da423b874a) (w 0x85e10b823a8eaf 0x16427383d10d9d 0x1d424e87768477 0xbea10bc217032e))) (q (q (w 0x123410b82fb8772 0xf4603a8776842f 0x4c073821b0bd5 0xf4415183b9074a) (w 0x258410dc21709d2 0x10bc2d484bc8bd7 0x1d5a0ebc0ef03ae 0x15d40eb83a50bd6)) (q (w 0x85c27482a3091a 0xd1c15f41d78436 0x163c02f42178372 0xd1e0a787128437) (w 0x14722d4c3a50ead 0x1f8228ec2a31206 0xa8642187950542 0x166c12283e30c09)))))) (q (q (q (q (q (w 0x2a9452f837d06ee 0x15bc2c7867087c7 0xf5627583d48b37 0x1ecc3de82150f05) (w 0x13cc02e45eb8eb2 0x19c603a877700bb 0x19c633885770ed9 0x1d426d84cf0cfd)) (q (w 0x1964308819a8eb7 0x1dfc3ad857d0d7a 0x1d6433887610b06 0x18ec4b0419b8a6e) (w 0x27222c1c85b01ce 0x4340a1463b887e 0x1d603a867e8287 0x20ba2acc5bf0ab1))) (q (q (w 0x11dc326446d88da 0x86e2b7821a8b7f 0x3fa28ec9ab0a39 0x59c18540ff9576) (w 0x137e26f86608617 0x1ca21cdca5b0735 0x296c1f1464d80b2 0x1f8c267880687c7)) (q (w 0x201c26187fc8cc3 0x132626488068987 0x19c63de84e30f05 0x117a264c4c9102d) (w 0x26c222fc5c70b1a 0x66c28c467f8a32 0x17fc296472986c2 0x1c8426787268bff)))) (q (q (q (w 0x1f8c27088168eb7 0x1d7e10689948ebb 0x26ea3b0c2dd10a1 0x2b4a3b4c0d701be) (w 0xfec318476b88c6 0x59406989f48edb 0x32e13880ca81a7 0x14723b8c15114a5)) (q (w 0xe1e07080f1070e 0x17823b9c2a305ad 0x33407945e180b2 0x1e7455e87aa81e7) (w 0x1e4650184828eef 0x11543d1ca410d49 0x15f435d868108fe 0x1e740b287770d3e))) (q (q (w 0x50c1478a628eef 0xf84087809301ca 0x111c36e847506ca 0x5440b1873703ba) (w 0x122c37d8755028e 0x43e28a869681cb 0x115423a88d508fd 0x574072871a8287)) (q (w 0x1a92072c48b0df6 0x1ea434b83610b9e 0x122c37d81431186 0x1e8c3ce40e581ca) (w 0x122c37d814301ca 0x1a5c34f810f0d2e 0x171c2ea842081cb 0x776072879e821f))))) (q (q (q (q (w 0x137c02c848b0df5 0x1e7426c857d0d72 0xb0c3d587ad0792 0xa3c225879e851f) (w 0x136451f428f8f5a 0xe2a147c28f0a42 0x43e4ce810f019a 0x5a2143c293050d)) (q (w 0x1cdc38d830101b6 0x5940ab815f0df6 0x1e7c2bd86970f32 0x186c1cd41698b7a) (w 0x69c1338659104a 0x23ec342867b064a 0x230c290834907a6 0x2ac425f87a90816))) (q (q (w 0x1e8442b879d0b0e 0x16f43cf82ed0c6e 0x15ec34b87990586 0x5a60b4801503b6) (w 0x258436b83f30b05 0x2a22161c85b137a 0x2ac44ac875701de 0x5a417682c30556)) (q (w 0xef43bb416990ae 0x16f43cf848b0df6 0xb0e2bd86970f32 0x1e841d186d71379) (w 0xec416187a9051e 0x109c25381690f02 0x15ec0cf4169894e 0xd220b4c169094e)))) (q (q (q (w 0x1fda0cfc15f064e 0x16da161c15f064e 0x6b411843019192 0x13bc0d783988463) (w 0x83e216820e8717 0xee44de806708b5 0x97c13b86dd041e 0x1a3435e865906f6)) (q (w 0x15cc3aa80730f3a 0x1ea416c834f0556 0x1e6424586fb029e 0x1eac41e87371016) (w 0x73c16b89e902d2 0x73c1188714841f 0x6bc0e889bc8733 0x83c27786770406))) (q (q (w 0x15cc15589e90732 0x73c3aa82d700e6 0xf3400f807880e7 0xe2c0fd82190516) (w 0x13bc02188cd035e 0x238203cc1cf073a 0x1ea40e8c68d08f6 0x1eac144828d0f32)) (q (w 0x22540ee420382d2 0x7443cc83850ae2 0x80c0fd84f50f52 0x1ac03386fb0dba) (w 0x3340e781690f56 0x1bea035c79d00e6 0xa2c36e820301c2 0x1cc06681cf03f2))))))))) (q (q (q (q (q (q (q (q (w 0xdc035850083bb 0x1ae039879d03ba 0x64201bc0370a01 0x16743d4843701de) (w 0x73c03581ad006e 0x10942db403780e6 0xaa410f805f0a9e 0x14643b785710ae6)) (q (w 0x1cc0e78755006e 0x23341188500806f 0x1e401b84fb0396 0xde0e7875500e6) (w 0x17e16d83af0409 0x13ec0e782ab01ce 0xecc2b9805e80d7 0x17e07781cf09f6))) (q (q (w 0x1ac02f83a11379 0x18e4212887a80bf 0x1ce4fa879e80d7 0x2ec051871b02fa) (w 0x99c0fe85e50042 0x1e6c3d2825f04de 0x1aec34086bd0c1e 0x860b487ab0d1a)) (q (w 0x1e7c29081050f59 0xc1401082370aae 0x14f42a7825b043e 0x1c35c86a10eaa) (w 0x3e4025804714a6 0x1af43078737029e 0x1ac0b487ab0d1a 0xb6c06681d10dba)))) (q (q (q (w 0x166c28c88bf14d6 0x73c0b487ab0eaa 0x1e640ed886d0df6 0x17c3ce803705ca) (w 0x1ae097820a8043 0x27c1bd824b060e 0x9dc0b085e70332 0x1b7420781d100aa)) (q (w 0x1e9401082210fa6 0x1af42fb8659039e 0x1bec34686b90d42 0xb943cc81db10da) (w 0x1e7401b81690f56 0x8ac035402180be 0x27c1bd824b060e 0x5842f381990142))) (q (q (w 0x103c0e8805504ee 0x1a8435e85f70cb2 0x16da035c68d0d72 0x1e61b8847510de) (w 0x150429184030ab5 0xdec34c83e906a6 0x1e439b814f0e8a 0x12843cd87a50a7a)) (q (w 0x1a8435e8659039e 0x21b437d868d0d72 0x1eac172879903b6 0x17c3ce803702d2) (w 0x53c43140a1819a 0x14843d6807b020a 0x28411b85570f3e 0x1ae435086bd0cb2))))) (q (q (q (q (w 0x76c43686fb0d1a 0x5a43d582e50f32 0x1ee02f879d006e 0x1eb418a84510e35) (w 0x18c41f4883704f2 0x34406787450bbe 0x1af432c879b029e 0x1bec02f879d0d1a)) (q (w 0x5a43d581db10da 0x1ec133826f0f4a 0xb943cc87a1002a 0x10ba03dc7a9006e) (w 0x1e623a80790956 0x33403c807b0e6d 0x1e843d48021039e 0x1ce4ce80728043))) (q (q (w 0x1e7434686bb0d02 0x1bec172879900be 0x5a43d581db10da 0x126203cc0370f52) (w 0x9bc291837d0452 0x4cc109808a80f7 0xdec058813504ce 0x22e2fa85e30a6a)) (q (w 0x4143cf840b078d 0x18640d389190f5a 0x185c3cd87a50116 0x12c52986bb0cc6) (w 0x53c30780f900f6 0x1af432c86b306c6 0x1e840b487ab0d1a 0x1e416580ed0e6e)))) (q (q (q (w 0x1ea403580150042 0x1e6402f879d0f42 0x76c43686fb05ca 0x1e940b487ab006e) (w 0x542818072802b 0x1eac34686bb0d02 0x1e643ce87a902d2 0xdc43686fb05ca)) (q (w 0xf0200ac05f03b6 0x1ca4146849311be 0x5a43d587a10f3a 0x8437485b68043) (w 0x1acc35d83630cc6 0x13d42b783a90afa 0x544f885430dc6 0x5a43d5805f039e))) (q (q (w 0x5a41e587aa802b 0x12744f14015802a 0x540b487ab09aa 0x87a00ac1cf00be) (w 0x3cc49140219176 0x1e7c072879902ca 0x122c37d8059021e 0xdc23d86ce806f)) (q (w 0x16da01bc1690f56 0x1e7202fc42f0966 0x1a040a181a3006e 0x1bec34f857d0d76) (w 0x1e8414787a90916 0x1e040b487ab0796 0xdc35f879e806f 0x5a43d586a5002a)))))) (q (q (q (q (q (w 0xde292826c802b 0xfa035c3db0ab9 0x142400a403f87ee 0x106427985fe80e7) (w 0x1ee19f801480f3 0x1aa045c9ff0ead 0x150c1ea406b88d6 0x2c623584288143)) (q (w 0x5205dc5771005 0x15fc05d40e5910a 0x1f7c55b881507a2 0x1cb451987cc81e7) (w 0x43e16e8014820b 0x4be07780e70ead 0x52099c4630cfd 0x15dc3ec41358a52))) (q (q (w 0x5a606c84268287 0xd8423185cf15a6 0x666219801482fb 0x23e0e9808f04b9) (w 0x231a0d1c45707b1 0x62414d83930622 0x14a44c684550272 0x4e616e85c903d2)) (q (w 0xbea0c4c3870e21 0x221c2d484eb091a 0x13ac2468a750b3e 0x21f2050c0a115a2) (w 0xe9409741a788de 0x7462de87f08397 0x2ab20e9c6410b29 0xcc47341dd89ae)))) (q (q (q (w 0x188c32e892b07ce 0x7a60d0805909b2 0x25b40508b0f074d 0xbbc17486fc8407) (w 0x83e19285e8840b 0x146a109c88f12f9 0xf44386890301c2 0x1fb210cc2a305c6)) (q (w 0x86610c87930002 0x1b34114c3210b2d 0x190c10c80150bde 0x22a115c0a10b7a) (w 0x384101408b825e 0xc8411589c28407 0x1e4c2de8219002a 0x205c05087f90c86))) (q (q (w 0xd0c3e3422b8f7a 0x1f7c101870d00b2 0x1fe43de822b12da 0x16f410c80150f26) (w 0x12b2115c0a10c86 0x22e097808b0556 0x286a115c9f70455 0x2904324843507f2)) (q (w 0x2aec303831a8463 0xcd440b8321138e 0x1641a1872d08a2 0x5943fc82310fbe) (w 0xbbc174870d0f7a 0x1e4c10c80150456 0x16f432180a10fda 0xc641ee81e88433))))) (q (q (q (q (w 0x7a63e088a30a42 0xdec47f81c503c5 0x68432886231412 0x1bc20e2c27309b2) (w 0x2fe05f822b88a2 0x8aa063c0c70455 0x1c145548711063e 0x12840e289c70457)) (q (w 0x1c141718015005a 0x1be410c82050142 0x3220e2c64305de 0x2aa438880c7017e) (w 0x1be410c80a10e0a 0x57c17180150c86 0x2fe1778205038a 0x188c47f802b03c5))) (q (q (w 0x13640d0822b138e 0x28405f82730e0a 0x5432186f90432 0xae10282ef05c6) (w 0x114443f83d70de1 0x81455487110056 0x190c05086f90e0a 0xb8c00a82ef0432)) (q (w 0x2fe205865a8057 0x1e1a063cac90491 0x1b2c34088c3026e 0x1e5c0b285210b2a) (w 0x1f8a064c78b0f06 0x2ab20e2c7d71552 0x71402c80d31142 0x7a43d841e382ca)))) (q (q (q (w 0x236c01681e30f6a 0x31c06484a1026e 0xba417180150056 0xae05086430432) (w 0xa8c1e8896f0bb5 0x25b43c3819f0e32 0x1e2c3c180c9002a 0x32634d89f70f2e)) (q (w 0x28406482030df1 0x32601582190c86 0x10a421582c5150d 0x1bf209bc02b0b0a) (w 0x23a400a8aa913ee 0x1c420cfc705004a 0x384097819f0d36 0xac10c80a1026e))) (q (q (w 0x400a419f8192 0x594139843c8003 0x54432d41e380b2 0x3340d081e31446) (w 0x23a20f1c40b09b2 0x1a6c0e241e9804a 0x59432d41c58f62 0x71420581e30f6a)) (q (w 0x67c10c81e9002a 0x25b446d8137025e 0x27dc06480a10056 0x7a4045402b8056) (w 0x44c093408b8b0e 0x2aa455b87b28193 0x22c00a8789026f 0xac3f282190c86))))))) (q (q (q (q (q (q (w 0x217a0cfc5bd0142 0x1c8c0e2c31f0186 0x1fc42c284511066 0x541018703033e) (w 0x2843f282190116 0x190c2de802b0f12 0x9cc27880148117 0x78e2288722833f)) (q (w 0xba43d9870302b6 0xc7c0f141e985de 0x2aa43f881e9033e 0xb8c17480150f66) (w 0xac3f287890116 0x28432185bd0432 0xa9c15f402b9156 0x28615a80148117))) (q (q (w 0x183441286570449 0x520cfc3250c0e 0x36c51b41e39556 0x80e17c801483d3) (w 0x1e5a10cc39f0e01 0x8ae3c182258e16 0x10a2118c44907c1 0x74c1584237894a)) (q (w 0x2f41fd41d38642 0xfec07c424b81f2 0x170c34485b484b7 0x27ac3eb425d88c6) (w 0x9be2608a8484db 0x1e2213bc15b0da5 0xa1c531428f959e 0x1b6c48588268537)))) (q (q (q (w 0x1b6c4858674856b 0xb5e19e8014858b 0xae2174c2f50029 0x22ba15cc1b90676) (w 0xbd6238882307ea 0xbe63c583490f25 0x3020b8c0db02e1 0xa8625f82a10826)) (q (w 0xfb2183c44707d5 0x172433f86db0682 0x11fc3c9840d08aa 0x1d440a888c3078e) (w 0x15f435d868106c2 0xa0a18acab70f2a 0x102c36d87930b92 0x2a2c22a847d02aa))) (q (q (w 0xc5437c884102ee 0x15f435d868106e6 0xc1c3c387510542 0xf820aacab70f2a) (w 0x3b40bbc5bf034e 0x1cd4150c16d0507 0x1e5a0aac36102aa 0x14c525431588a2)) (q (w 0x219437c40538ab2 0xc6e0a6815d0e6a 0xc443c3813905f1 0x1d441d089970576) (w 0xb74078831b08f2 0x39c02086ab0546 0x1c6444980150d62 0x106029879706c2))))) (q (q (q (q (w 0x1be209cc47107c1 0x1060aa80410916 0x206a0aac2bb0029 0x11343c442bb88ee) (w 0x31407b42dd8082 0x19e43c442f980a2 0xfbc335431b8082 0x1043c485cb06c2)) (q (w 0x4243c4431b8636 0x15dc3c643258082 0x2adc3ca8325067b 0xf140668854864b) (w 0x1aec307866302b2 0x1a34485840f0d7a 0x1e5419287871086 0xb7438c8553156e))) (q (q (w 0x61436d81830df2 0x56602087890636 0x1e4c020817d0f11 0x1e419e417d82b2) (w 0x1e240ac879302fa 0x2adc3ca87510082 0x1e61d681e88083 0x1dd20acc4f315d1)) (q (w 0xcd2060c0c1031e 0x1fc3cb417d876a 0x1acc41287510b2e 0x60e01587950afa) (w 0x1e4c3a8807f0449 0xac3ca817d11d6 0x540c180410f06 0x23ac3c985ef125e)))) (q (q (q (w 0x1af439a817d0e32 0x1e0c01587950afa 0x8d4053407f8082 0x26c51581d71202) (w 0xc441908241002a 0x158c1f1860504be 0x293c3cb8a5f154a 0x115c1da83b90a86)) (q (w 0x101c22a807f0252 0x11fc3c983ff0802 0x1a0415a88eb0906 0x1aec32c88250cc6) (w 0x1e542be86bd0d66 0x3c43c787850056 0x1043c181650752 0x8f203fc33d077a))) (q (q (w 0x15ac2b480a709fa 0x29c41f5409b850e 0x60e1fd892882fb 0x3fc236807907c1) (w 0x59439a86f901b6 0x1e0c015814702ae 0x2dc3554079956e 0xf841d8858d0162)) (q (w 0x28cc1d0817d091e 0x11ac25a40b1873e 0xbfc4fa40b787b6 0x1e0c0158793120e) (w 0x23e406dc787156e 0xe9c35580d70df2 0x26c2c785ae81af 0x1d4406d82c50b82)))))) (q (q (q (q (q (w 0xfd406686c300f2 0x1e2c262801f07ee 0x10c1d480d7074a 0xf8455d84711046) (w 0x2c43c3878d016e 0x38437c40798056 0x2dc1f08abb00f2 0x5203cc02b0162)) (q (w 0xbcc00a409b854e 0x56c06182228163 0xc24095820a81af 0x251c1bb887904ce) (w 0x4643078659050a 0x36e193815b0c2a 0x5207fc3450029 0x6ac00a412b836e))) (q (q (w 0x61615e801482fb 0x520c7c81f0029 0xcc400a41ab85c6 0x7a619d8014836f) (w 0x52112c2bf0029 0x6c400a423585e2 0x8f616f80148363 0x52120c2e10029)) (q (w 0xa9400a425f8546 0xa1619b801484cf 0x520d9c1b30029 0x6ec00a41b98372) (w 0xa8e15683028377 0x520e0c2ad0381 0x141c00a42a59112 0xab64748014854f)))) (q (q (q (w 0x5215ac98d0029 0x268c00a42bd8d6a 0xb164818014857f 0x52119c2330029) (w 0x146c00a42dd8672 0xb864cb801485bf 0x52171c9870029 0x7400a42f1941e)) (q (w 0xbce3588014803b 0x5217fc5f90029 0x64c00a43039456 0xc6e50880148327) (w 0x52192c32f0029 0x2b9c00a432f8bb6 0xcde45b80148663 0x52187c30f0029))) (q (q (w 0x2400a416f82de 0xce637a80148013 0x52129c2530029 0xe2400a433b8ac2) (w 0xd0e35b8014867f 0x521a2c7670029 0x1cac00a42918522 0xe16349801486ef)) (q (w 0x521c4c74f0029 0x168400a43838706 0xb0616080148717 0x520f7c1ef0029) (w 0x147400a41d783ae 0x85e10b80148733 0x521cdc7610029 0xe1c00a439d8ee6))))) (q (q (q (q (w 0xe8e4d28014870f 0x521d6c8a70029 0x79c00a41898312 0x22e045801483cf) (w 0x3f200ac2b90029 0x49207ec2eb01c2 0x1a425d412580b2 0x11c41ca854d0ade)) (q (w 0x21dc5414069876a 0x206215cc7050e1a 0x227c50443b18896 0xdde1bb83828767) (w 0x99e13382850449 0x83a088c4390221 0x3cc3de420f862e 0x10fc1aa83e0850b))) (q (q (w 0x163423585ae86ab 0x1a040a888c28707 0x1ec21e0c57d0d76 0x1ef449d83c10afe) (w 0xf162bb87b70eb2 0x15bc25e83b514d9 0x117c08d85b505a2 0xf2623185430b8e)) (q (w 0x3e40a487dd0e39 0x16434686bd0c1e 0x3341d783b50f62 0xf243c187bd1446) (w 0x20a4c5770f6e 0xe7c1e243cb83ae 0x1af430789230f62 0xac3df81510afa)))) (q (q (q (w 0x1ecc0a48950878b 0x3343c18671078a 0x1efc07086fd1446 0x9d43da41498056) (w 0xd8c22583a50f82 0x854097857d0d66 0x118c2f584e10eb2 0x76c08487b108f2)) (q (w 0x118c214802b0f7e 0x4241e481488213 0x21ea084c4630852 0x14fa0a4c3af09f6) (w 0xcac2f6426584ca 0xf162bb872684eb 0x224c1e4c5770e0d 0xf462bb87e6879b))) (q (q (w 0x10c16343d5875e 0xb1e04d85748087 0xbca08bc1171471 0x3041f042f3825e) (w 0x19ac2aa833c8183 0xf5e2e38466867b 0x4fa1edc1b90449 0x1e0a1eec30f0102)) (q (w 0x210a1f1c0410452 0x89c2ca40c18182 0xe62113c32106fa 0xf9e1f1824101c2) (w 0xfae2be8a5911ed 0xc0c165812b0601 0x25435582a7065e 0x10bc1fe80e701de)))))))) (q (q (q (q (q (q (q (w 0x11c420b854900fe 0x23ac1f080c10f26 0xf8c12f8751088e 0xf9c37c80410f06) (w 0x1fe3c3833d0f12 0x1e2422380c1078d 0x1fc36d840d067a 0x1043c181650f0e)) (q (w 0xcf43c483e70df2 0x8ac2cb407f860e 0x1fe2c8804100fe 0x2874520858d0181) (w 0x1bfc3c6834f08aa 0x1042bb878303aa 0xcf43c4857b0afa 0x1fc36388830b22))) (q (q (w 0x4ae03483348183 0x1e342be822b897e 0x220c06087190aee 0xc5403fc07f0d8e) (w 0xc0620d82488183 0x1e5c18088eb0f25 0xcf43c4878700fe 0x2a2a18ac0410f06)) (q (w 0xc043c9859308aa 0x1be43c3807f0f2e 0xcf43c4815f062a 0x1e0a060c0c10e32) (w 0x18ba020c0c10082 0xde43cb40c1888a 0x922020c04100fe 0x1e5403fc5b905ea)))) (q (q (q (w 0xb2c12e42f58082 0xd541478a7d133a 0x1e5417a80790f12 0x39c21740418082) (w 0x205c0b2894480f3 0x9763de870d0fda 0x128445684cf0431 0xbd62268702851f)) (q (w 0xc5638284db0e01 0x10441bd85f105e9 0xc0c020819d04e6 0x1bf437b82a702de) (w 0x52c373416f8e0a 0xc8415c4303864e 0x1bc42a9836f02de 0x1bcc38285210606))) (q (q (w 0xd3c1b086fd06e2 0x16b4097842882df 0xdd40208645074a 0x1bf40eb8553069e) (w 0xf240b78a6506c2 0x21dc270821882df 0x1c020b7c55302de 0x136c0e786e3075e)) (q (w 0x10210cc705109a 0xe7c4f9870109ce 0xa3c38342198432 0x8660b7870d0432) (w 0xa3e23f85d10911 0x8f419742b98a4e 0x97c378836f0dee 0x13cc20e822e867b))))) (q (q (q (q (w 0xdec13082b887c7 0x1aec32c83630d02 0xc5c2be86bd0d66 0x10417a864702ae) (w 0x1c2400186f1067a 0x1bcc1b086fd069e 0x86428c822106e2 0x1bdc1e481d70e0a)) (q (w 0x147c09d87028443 0xb8a09dc30303aa 0x5641f1863d0592 0x1bc415382210e02) (w 0x1bf41a782870276 0x14641b4836f06c2 0x150c1b886f30dee 0x4ee0b7870d0792))) (q (q (w 0x1a416888670dc1 0x150c2798159075e 0x10402b80ca82b3 0x169202bc1c3039e) (w 0x8f40fd40cb94ca 0x10427a874702fa 0x56438080570196 0xd3c09d86d102a6)) (q (w 0x1bcc1b483610dfa 0x1c3437b851906e2 0x32e1e4821902de 0x15c1ef849d0e09) (w 0x74a02bc15304e2 0x13a428f87050342 0xa1c20f852d0ad2 0x85402080570da2)))) (q (q (q (w 0x191c38185c708c6 0x32c19081590e02 0x1c3410c83c90a86 0xdc41b486f302de) (w 0xd8437e834f0dee 0x29f423185cc80af 0x128c41a860a8197 0x164425894b01f6)) (q (w 0x4ee0b28273099a 0x21d2038c07101f9 0xe841aa80130ed2 0x19cc05880090326) (w 0xe9c0708b0e8013 0xcc2004c0090162 0x4c16b81b70222 0x2c40b8867303c6))) (q (q (w 0x37c01d810281fb 0x2206fc0b10077 0x2606f80fd074a 0x3f20acc1b30081) (w 0x16ca0b7c0df003e 0x94050837f0746 0x2c406f81e301fa 0xa940838453086a)) (q (w 0x5bc2c884790162 0x37c0f140098012 0x241c3807b0162 0xc3c54c82908013) (w 0x1de4020407b8d8a 0x2c61cf87fa8143 0x4a06fc5310ad1 0x7fc02040fd85ce)))))) (q (q (q (q (q (w 0xe542b784ec820f 0xd842e7416f88e2 0x17241c1868308e2 0x11ac34141718a86) (w 0x64e27a806980d2 0xc44190817d0671 0x1c0c03886e48367 0x9e40a3814f02a6)) (q (w 0x45439f834f0366 0x136c0c989270c72 0x150c3b281490faa 0x27c42b789f30fca) (w 0x5c43d985330fe2 0x1f52038c02b0fde 0xf8c1d483ff0cda 0xb2411284bb045e))) (q (q (w 0x198c2d286e5065e 0x1af435d87230cb2 0x1fc41888321064e 0x16ec0a782790afa) (w 0x46c39f820d069e 0x1a44938639022a 0x15bc2b9848d1076 0x1c402085430eca)) (q (w 0x5c43d9802b0fde 0x59431f40698e06 0x132c270880480e3 0xb4c0e382a68293) (w 0x64e11e825f089e 0x222c04080650145 0xb4c06e80d504aa 0xb7c032c19312f2)))) (q (q (q (w 0x97c07f82a70e52 0x97c0aa8241057e 0x37615f86d50482 0xe64153851900c9) (w 0x3743a58203058a 0xafc12083850daa 0x28a032c53704be 0x2440e3824d003a)) (q (w 0x63c17080810522 0xb4c07480e31372 0x761b8825f107e 0x514106808d03b1) (w 0x28e1b88475015e 0xdc429b825f05b6 0x21fc00e823d01da 0x59c03285f10da2))) (q (q (w 0x14dc0a3815f02ae 0x5fc16d401d86e6 0x11a41b880ed0676 0x74381814704be) (w 0x52c22686f080cb 0x7438180650de6 0x21405a80c8803b 0x612032c21101fe)) (q (w 0x2d6120825f02fa 0xb7c06a80e50025 0x9041b98537016a 0xcfa05ac01d03de) (w 0x3841208253027a 0x760a3801d016a 0x51419d80910079 0x1c4c0de846906e2))))) (q (q (q (q (w 0x53c0a3825f04ee 0xf6226801d02b6 0xdc404e833b0145 0x1c8c3b286e50e7e) (w 0x5840a3825f007a 0x740ad814f02ca 0x1134076873e807b 0x740b2814f007a)) (q (w 0x2740768712813b 0x740a7815b007a 0x56c0a586f2803b 0xf41a386f0807b) (w 0xaf42438250813b 0x25bc12c82a70b8e 0x28e040837704be 0x44c2a6858f0b6d))) (q (q (w 0x2d604081270fba 0x163410d83b507c1 0x2d4153854f0b6e 0x194051c0a3059a) (w 0x26e40f286d100ae 0x53c0a985370e1e 0x74015814706e6 0x3bc073846308f2)) (q (w 0x3b4070809d007a 0x19428c80a2807b 0x1bcc399888b04f6 0x39c077809d007a) (w 0xdcc07680e108c6 0x1c0a00ec01d028e 0xf62f8873f029e 0x74032c0e101da)))) (q (q (q (w 0x21fc3b18702803b 0x28c00e899c8147 0x1b8205ac44d0147 0x1c0c0b386d10576) (w 0x32601e8147034e 0x59437282bb0d05 0xdc40d380c902c2 0x51c05180b5007a)) (q (w 0x7600e81e7003a 0x104072812f0689 0x1d0a05ac3cb0147 0x5e43e140c98aee) (w 0x3640cd83d681ab 0x118c2fd842707c2 0x1a3c43983550026 0x65c3ab849d0eae))) (q (q (w 0x3661aa83a70026 0x22e206ec5a30025 0x38e25f893f092e 0x198c0208ad50785) (w 0xea435d86d90476 0x1d5c25c857d07d6 0x4c0cb881d0d52 0x18d2072c0d91376)) (q (w 0x9ac12181f5045a 0xd8c4e381e10932 0x1acc0d0862b0bde 0x1b3c00083eb0d7a) (w 0x1abc07284f50082 0x1a540c8875700ba 0x3644dd80dd0d5a 0x17629c801301c6))))))) (q (q (q (q (q (w 0x165a06ecab10ead 0x118436487590c22 0x10400088690d16 0x3644dd875701ba) (w 0x1dec01589b70d5a 0x4c2d1801300ba 0x1bdc07e853680bb 0x23e402ec01300ba)) (q (w 0x15dc03a40d98eae 0x21cc02e80130922 0x2414e401381b2 0x1d6015877c80bb) (w 0xe6a06cc0090685 0x171c09940dd84be 0x396005829a81c7 0xcb2074c4cd04c9))) (q (q (w 0xac24040fd8a26 0x49e00583dc8227 0x102099c2890081 0xa34020413d8516) (w 0x54e0d680408297 0x1020afc27d0081 0xa5c0204161852a 0x5e6285804082cf)) (q (w 0x1020bec4ff0081 0x13d4020417f89de 0x64627d8040831f 0x1020c9c2ed0081) (w 0xb94020419785fa 0x69e11a80408337 0x1020d6c2990081 0x9fc02041b38502)))) (q (q (q (w 0x1de03b8040836f 0x102033c0670081 0x6c4020405b80b6 0x6f617580408363) (w 0x1020e9c23d0081 0x73c02041c7838e 0x6be0d78040839f 0x1020dac1b50081)) (q (w 0x734020406f80de 0x7560fc8040839b 0x1020f0c2010081 0x76c0ec404183fa) (w 0x6fe0ed81be83b3 0x14320f1c1db0a21 0x76c03e41e583b6 0x76e0ed82a280fb))) (q (q (w 0x5520f3c475085d 0xcca0f7c25f0482 0x223416c8391038e 0x7d60cd80ed06be) (w 0x5a61aa846302d1 0x299a0fcc8b10d65 0x63c02041fb82ca 0x12743304041839e)) (q (w 0xe7c0fec75d13ca 0x7f43bf857e83ff 0xd6a0fec1ff0986 0x66c08382d302a6) (w 0x806094823683ff 0x6ce0a581b3043d 0x1a8a101c40514d1 0x76210ac1cf0336))))) (q (q (q (w 0xd4054408d811a 0x640d44035815a 0x2a60a981d48033 0x1c120d4c43f0dc1) (w 0x3bc16c41eb83d6 0x2aec0e44219839a 0x29c434141c98856 0xaac21d862e8437)) (q (w 0x10a44dd842b091e 0x1d941d083970afe 0xdbc0ec42218862 0xaac116c43705aa) (w 0x1dc0308013108a 0x186070810300da 0x7dc16c85a70b09 0x38454582ef0856))) (w 0x36cabb0056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026874044844417049),(1,548888),(2,19949194611138482535448580),(4,12953264180),(9,9798992004),(10,8449478081654073696308),(11,34155733401252737667211269),(12,10773348923201055662101),(13,62871116281942085112832142),(14,4362502177),(16,124256492290210),(21,2040039),(22,107),(23,16712081561),(26,7674638256168252833927),(27,111225787599515054718165033),(28,101167016386695),(29,12349284487),(30,1008893188150665249),(31,126457260597391),(32,8892371071809956675624),(33,109414159106183),(38,99136086609449551411879943),(41,2072769),(43,860271100101074968),(45,79723788034088),(46,106111194005528),(47,9224412490427241128086),(48,13490389145),(49,74960817064825511073480744),(50,123155436281889),(51,79723788017704),(52,72846340961487932533964896),(53,140753596367067),(54,136902620684438),(55,110510113595432),(56,240182432915918712263783161878),(57,869298643609600052),(58,136904097513672),(60,14899789971),(61,4888575746503794659020376374313012),(62,7379382251952721133609),(63,2072825),(67,11544002701),(69,103365100068916),(70,69519654846967387146805289),(71,8781505959783715446919),(75,6862963503626974257287),(76,113260906021007),(77,12013690932),(78,711654513232584737),(80,136904567095336),(81,131956897906728),(84,55617081735400891926749224),(87,8191129076934062088337),(88,136352931709028),(90,1080990910671912985),(91,15436832968),(92,1261715),(93,131956831363184),(95,34155991763769904553263129),(96,16980189383),(99,2072807),(100,126454441386014),(101,16711950527),(105,34155733401262083516080150),(106,109959283499049),(107,96725429056282854917644313),(108,1085489568939409432),(109,1072093857122443853179285348372),(110,869289297223893044),(111,77380144857962414540718253),(113,132506252050594),(114,72845455315073572302602373),(116,13577312601638340780073),(121,131954348261448),(126,277331515718263861816842534956),(127,103915459944500),(128,122055858135175),(130,131954885132316),(131,8560118003803140194344),(132,127008694075456),(135,12953526324),(136,102265185861787),(137,72544330867511510353576126),(138,130857119236286),(139,1139536614705864866),(141,1153058959735447774),(143,467994533489602041545992814728),(144,2535558721303479567159450793091080),(146,34155733401248888772567060),(147,596749666750392611810372001844),(149,15571148957),(150,16980582553),(151,16107364484),(153,106114751766568),(154,1085489568940310580),(155,616561844022212776850608267305),(156,1827034),(157,279805582297348167637781389332),(158,97318390079528),(159,72845418376549429549342860),(161,126457259958344),(164,1117019159009239113),(165,132503030833192),(169,95118829854760),(170,103366442500148),(172,125905154768936),(175,106114751782952),(176,106114751537192),(179,132504104607784),(180,126458938269830),(183,1085495069048955073),(184,1085494518823264352),(185,1085473623941308573),(186,207264452050976),(187,855771900802211990),(188,136904835670056),(189,62569032400989367489888392),(190,132506789388328),(191,128108608659496),(192,1585320400316342304),(193,8052809881137044388154088483864581),(194,101167016476724),(196,138546787024920),(199,132506789404712),(200,128108608430120),(201,16711622696),(202,11946737823),(203,136902151184424),(204,12953296948),(205,12953526312),(207,1265580219130290208),(209,1010191112170186327141122588703),(210,1603338648726970373),(211,106115287646248),(212,123708883795992),(213,16711622708),(214,132503030603816),(215,125905692565544),(216,90718635196456),(217,1085469776657268776),(218,125905155432488),(219,97318524297256),(220,125905692565556),(221,125905155432500),(222,12416393256),(223,1026915284114505769),(224,1026915284114505781),(226,34155880939179279103795225),(227,11745419304),(228,1035937878210183318),(229,16108003479),(230,11208286248),(231,15503515688),(232,138555176222816),(233,12415565864),(234,6789194543930004275240),(235,15504023604),(236,1035923583015108649),(237,9150449853403419287593),(238,34155881083305464242110472),(240,8560118009300832550952),(241,9150666052578913615913),(242,8855486620552901754921),(243,13288857750),(244,106115557072948),(245,8458329351324454040529629868269592),(246,3579091724402780667936),(247,12617719860),(248,152458630924802334858062705820768063848457),(249,1000352269719158943043914375200),(250,7121235933957905948712),(251,1035941177416278183),(252,25301065788),(253,36573843402994766131363865),(254,1134998373884960873),(255,574462515467001430259186835496),(256,138549136638076),(257,12987016787981033013279),(258,136901613322264),(259,933473888841448434629234335752),(260,2150158270771006118226982751887364),(261,3910993502291873857566),(263,15089999660526313381934),(265,4612194980714644938772),(266,127006546477096),(267,1139536611752910900),(268,104465953775656),(269,123159128359008),(270,10671595667),(271,102266259734690),(272,125359359598688),(273,96725429056282854917668884),(274,103366039732276),(275,114859759342582636816474144),(276,208915598417973),(277,15503433833),(278,69520023831383509570732073),(279,8892402627796626940069),(280,16980230301),(281,76169411045734638318485556),(285,544975691784200217),(287,71333560125763489279221905),(288,12416393268),(291,122608431923230),(292,2072782),(293,8052809881137044388154088483897365),(295,96718677692073663508422681),(301,983009018693486852242999001106),(302,6490995067492148550319140787101744),(303,1466420),(305,14610298719827592028177),(307,102815344336948),(310,126038929310911355553382460),(311,4612194981816908128309),(314,1878069767647240212),(316,4464580475937247166496),(321,104464343359645),(322,131948912115776),(323,1085469776657268881),(327,479135186863207427197262271050928605102111),(335,10330361346455935041543),(336,106115624067229),(342,16711450676),(346,12953239604),(347,11363757328497979400217),(352,1049448676958076980),(353,4612122911576070422557),(354,101167016550452),(355,137454121279540),(359,122059079704743),(366,1139514621251829812),(368,1031425481684066356),(372,136902151184436),(376,87421711704116),(377,1080970026192764980),(379,4612194980714175078429),(380,10330505473188882989061),(381,127558852821127),(383,1139543211775377460),(384,2072817),(387,1646749),(389,3578997148810605830161),(393,122105418783588687511167017),(394,8412616101108034379800),(397,12953313332),(398,36573843402994766265679897),(401,49183545467200383874201322732220628996),(402,869298640253255708),(408,84672664199220),(409,869298643609600157),(410,1687709),(411,12349374516),(420,37783101282034713646039072),(421,12101532540046194319368),(426,1843401),(427,15975119076206586167301),(428,869295895099048086),(430,1139536613699231906),(433,3416421),(435,105014904504479),(437,125909316911257),(438,83571205734424),(442,96718677764131257546350633),(444,2072777),(448,14905446628855839596585),(449,17181819099),(451,138548733771828),(452,1117018611937902644),(453,17181909044),(454,16980394162),(455,4464580475937247068192),(458,127558852821199),(460,12349259828),(462,101166211055668),(470,16712007732),(472,136354542354552),(473,34154552751087973879250964),(480,36574175475930883353206809),(482,126454307168284),(483,544992736026689568),(484,126454038732824),(485,1040384843726528537),(486,8486186889777351401501),(487,1585329197751476241),(488,126458870571104),(489,37783101282034713645842464),(490,1008916830805237856),(492,15053020595190753755202),(493,1031427680707649588),(496,1786062),(498,1622151),(500,14610298723676822274079),(502,77380144655278989489971345),(504,136905372770497),(516,1585329197751574560),(525,16980517071),(539,12349390995),(545,13288808583),(556,1585320400517718047),(558,136352931708956),(559,132506655138011),(562,1843359),(581,153),(583,15436906723),(590,132506655170726),(595,223),(596,9224448524174209990806),(599,14698070087),(600,89464237222577360865640473),(609,9298194966416557285481),(611,279807093676109723846278717476),(612,9298240003512342618217),(635,562979092895604761),(636,4612194978516494155808),(647,1080989268317249641),(651,1080987070771110088),(652,12819202210),(659,1603350193800781901),(661,1085489568940392610),(663,8855473066865884733464),(669,10330613570575056158737),(674,126457260220550),(675,15938549891767659405365),(680,933473888841448434629838372889),(682,15503990991),(687,8782540869556344792471200375939080),(689,3568289390562598732611920067987327424508715033),(700,17613609744133712665672854680073576454),(703,15503794338),(709,14966964383),(713,4464621025928227135520),(714,1711436585125814325),(728,1153052361390235799),(734,2040033),(735,932349587209052310),(743,1085494518689046718),(744,12986944720490987782175),(745,138553499181212),(748,1842008532686258180),(750,1787965337157812228),(751,1823994134176776196),(752,29319919442325929816432660),(754,1819512527466643500),(758,229252201357332),(759,3547445),(761,4464580457792821952520),(763,3547409),(766,3837359668177857486856),(768,9224457526423246438562),(769,2435105338364073656324),(772,3449113),(775,3547417),(777,2213847997219529244692),(778,3547421),(781,3252517),(782,3579028655863706599444),(783,1076464776895651990),(784,139104396026044),(786,2150158270771006149771421596925961),(787,3481897),(789,3547433),(790,4464440851152645595156),(791,14631379143),(792,1783483730447679532),(793,31435650338658765257310216),(796,1126030763625906338),(797,136354543026296),(803,36573843402994766265679903),(805,1818783),(806,20106723552424035064771149813984206852),(807,16644825208),(812,3547457),(813,31435650338658763311153177),(815,3449161),(816,9298194951023394496617),(817,3514697),(818,14942340130748496445506),(819,1035942826683719814),(820,14610298737421724516418),(821,1843406),(823,19647332235236435579551764),(831,1153054010657570978),(832,3514721),(833,123159933730912),(835,1080995317645107374),(838,206716307120201),(840,1603350194404778085),(846,1000352269977598010409617891360),(848,3481969),(851,1071978769857052838),(863,1892577),(864,8855162322339282550812),(865,1712335),(871,206716306792489),(875,1818771),(885,14905446628856040955950),(907,2150098845719631791801134525636612),(925,1080990367828877417),(930,14647012049144898576388),(937,1135013219036790836),(939,131951194325124),(941,8486403079601895841820),(943,1135012671898640540),(949,1843335),(950,2150116177182228783602249391816713),(952,36573843402976072084668436),(968,1010265461698437987236273733664),(979,1585320400047841297),(989,58337681405931764137042065),(996,9335133426783810166805),(1013,619042563678369192688057835670),(1024,7342632901535245418628),(1038,11074158726),(1040,11806425149670160703520),(1041,1695942),(1042,3416445),(1044,23690453100),(1046,1071984270166614182),(1051,11806479192865621934111),(1054,101166211129494),(1060,279803768797938281253037219872),(1065,8486529217774857560160),(1070,905332937381265540),(1072,104465953898643),(1074,1302681),(1077,1080990367828746281),(1079,138001461330070),(1081,1116972980930379896),(1084,10330469431197724491796),(1096,68723503702036),(1097,68723033743385),(1098,16779059393),(1099,20737663036),(1102,15168397490),(1105,4612194980714644938793),(1110,8486529178192438960152),(1112,27985420348),(1114,8412417925680926089244),(1118,1035953272043544681),(1120,3579091724402914983968),(1121,1585329197751541792),(1124,138000387637410),(1125,12349489311),(1131,1261090910939324424),(1134,8855464086055177527368),(1136,10330505479785952755729),(1138,13909353991666108211225),(1139,99136086609449551411879961),(1142,12101573076292473528390),(1143,8412652156295949983886),(1144,126456723087424),(1145,9150485859658302169097),(1147,12101532540045925490705),(1148,16712081637),(1154,2695449),(1158,3579028655863706583048),(1159,2150158270771006118245676664365097),(1160,10330415394599735599109),(1161,138553901154425),(1165,8412616123098266935360),(1168,8855473069064907989020),(1169,10330505466592283009046),(1171,137454927200415),(1174,8486403099393105141824),(1175,1387144422915022873),(1177,4612194960923435540512),(1179,8486403077402872586264),(1180,16712007833),(1182,10330316308810393894920),(1185,7084252354570109820981),(1188,1153053460901904534),(1190,89464347903039054343880729),(1201,136349576364152),(1211,1153054010859184288),(1213,905324690909896837),(1214,1711436585461653564),(1229,1004371442890407968),(1230,1843350),(1231,37783101282017120587423776),(1241,1080973869852729385),(1252,136354073264248),(1256,1116976830361927800),(1269,1878069771674361916),(1274,12987016787980630630425),(1275,16711688376),(1282,1585320401255530527),(1283,159),(1297,105563250229278),(1300,136352932012152),(1304,1116980128896811128),(1305,1695945),(1306,139104865599608),(1309,14899789983),(1312,15503966409),(1313,896302094599389212),(1316,140754267390145),(1317,16980361409),(1320,1818647),(1321,4464580457792821968916),(1331,4464580475937112850464),(1333,104465551376543),(1339,1076486768202145926),(1346,4612194982366663942197),(1349,1818777),(1360,194072191836261),(1362,14020966716623856967712),(1364,4612194980714980483113),(1366,34155991763769906499420168),(1367,1153054010657718447),(1370,15436030019),(1371,2040001),(1373,1695894),(1374,16712081609),(1380,1892559),(1385,1818759),(1393,1153054010657857726),(1401,111225344864159681416273961),(1402,9150634525732254580777),(1403,11806353092076257116189),(1404,1035949973911961734),(1413,1843353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a0a03bc19713ed 0x40e01580b71576 0x16120cbc4710d05 0x2a143f685c10b62) (w 0x1f9c2628ab70f66 0x72a11ac7d50056 0xfd411a87e511f2 0x2dc0cb842700ea)) (q (w 0xab203ac1030056 0x208c1db80e7103a 0xac05b80750d06 0x72203ac7ef0206) (w 0x764169410381c2 0x7bc01c82330ebe 0x26004824104be 0xf4201cc36105e5))) (q (q (w 0xf543f7417182e2 0x28cc10d87b3156e 0xc9c0ad899e832f 0x87c15481fe82b7) (w 0x41c099815f0382 0x6460c881cf03c2 0x70640083e50025 0x161a012c0250559)) (q (w 0xe7c110417982f2 0x5e60c981788393 0x72e15580e70459 0x42c08680970025) (w 0xcda04bc141028a 0xe7c3ea410b82b2 0x4363f38853099e 0x7a403981c701b9)))) (q (q (q (w 0xd840cd821880e7 0x5061c183e081bb 0xe0c1b081390b9d 0x198209cc9130a86) (w 0x9220acc4c3073e 0x11041f041e186ba 0x14c40a5856c83d3 0x1dac57c417d82fa)) (q (w 0x109c2da83f508c6 0x37c57a41ff88c6 0x37e20a85490ad6 0x44005800f0025) (w 0x3e048808c8017 0x612008c9770cd5 0xdc43f5408d8362 0x177c34e409188ea))) (q (q (w 0x3bc1ce42198e2e 0x25220e6c1d3039a 0x86e23a837101da 0x16d45698a77084d) (w 0x8b620084588443 0x882049c09307c1 0x8c2119c36508ea 0x91410542318836)) (q (w 0x1d340a887108417 0x8de0b087ba846b 0x46c2b7839507c1 0x46e22f85c708c6) (w 0x17241c1816f07c1 0x15c444a416f8a86 0x16ec0a0423d842a 0x4f405641418836))))) (q (q (q (q (w 0x5ba056c16b010a 0x13841e3416f831e 0x620abc1570816 0x186c15882b312fa) (w 0x53c113827907d2 0x17bc32c84e10642 0x1a3435988250d7a 0xdbc30f86388033)) (q (w 0xc4c13c414f841a 0x1a1c1674243871e 0x53c16c82d50b6e 0x1361d5804c84a3) (w 0x262128c57104a1 0x16fc0a2886f001e 0x3e1b880ed0122 0x16dc16d825703b1))) (q (q (w 0xd3c4a440918086 0x16441b983750bae 0x94e01e85928133 0x80202fc05f1079) (w 0xfa4121420181da 0x17bc2ee85df0446 0x33c068804f0cb2 0x15f452985f30d7a)) (q (w 0x15c402f404f82a2 0x1bf202fc8cb01da 0xf6a121c24702a2 0x60414740ff81fe) (w 0x95e29e8af2848f 0x12405e85d90f21 0x183c48880f914a6 0x1aec3408a050d7a)))) (q (q (q (w 0x281410484e30afa 0x1af430789110406 0x15f435d86810812 0x1f92024c15109c6) (w 0x134426e87e703ae 0x96654587068407 0xb72132c3190b2d 0x50631081410a96)) (q (w 0x822135c351051d 0x183c49185d10302 0x1a040a88a050d7a 0x1af402c83570d76) (w 0x235c217420982a2 0x7c2138c3a9077e 0x19c3ab405580aa 0x1ac1f0405b80b6))) (q (q (w 0xf220f8ca3300d7 0x6f408142779516 0x1c3412987008207 0x11d42d3810304a7) (w 0xea081c27708aa 0x94c01dc545037a 0x40c10d827708aa 0x15f201dc03b0e06)) (q (w 0x1cec0a1810391ca 0x86201dc03b0176 0xec1e84219819e 0x15dc521403b91e2) (w 0x224c19a892084a7 0x175c035427b8992 0xec1bc8a330af6 0x1ae19381f88077)))))) (q (q (q (q (q (w 0x183c10382710785 0x7e635d86630d7a 0x4bc12f81d30119 0x9f61d488ec840f) (w 0x1ce12f807302a9 0x27407a80c30789 0x1af430780f1089a 0x119406688f10afa)) (q (w 0xec4ce82770e76 0x27601d899d040e 0x55604e80dd15f1 0x244a0bdc08102f5) (w 0x5ea103c09d1496 0x14ec36a816100b6 0x1e42178757019a 0x224c13e83c10e26))) (q (q (w 0x1aec33186bd0c1e 0x37439d82770afa 0x5561038155013a 0x586005825105a9) (w 0x584076815507a1 0x55604e83610336 0x174407c81810c49 0x1dc40a880bd140a)) (q (w 0x5543e787ed0e92 0x1aec34086bd0c1e 0xb439d82770afa 0x66c0b080ed019a) (w 0x5a40a1809d06c2 0x1ca0aac09d01ba 0x2740aa800b034e 0x27613d852e80e7)))) (q (q (q (w 0xd8c1cf86910e49 0x224c2be8a430d66 0x109c1bc89130792 0xec1de80f31516) (w 0x1cc519833506aa 0xde45198a8b013a 0x123c163403b80e6 0xf841cf885d0b1a)) (q (w 0x28cc213803b0742 0x1c4201dc00b00e6 0x4a039ca8b0492 0x10bc16d83b90556) (w 0x1bca04ec1cf025e 0x16442eb81570436 0x1c0c37e870d0af6 0x16c054812e81e7))) (q (q (w 0x10bc36882cb027a 0xf3c089863900f2 0x1cc2c4854d076a 0x1aec34080f30e22) (w 0x1c0438686fd0afa 0xec0e78a410e06 0x1f8a02dc00b1516 0x9243f887c10206)) (q (w 0x1ce02d803b1482 0x1ce0398249102d 0x25f446e81570e81 0xd3c04e83a50b2a) (w 0xec520824f0642 0x1acc41286bd0cb2 0x175c10d805b0afa 0x1ce203cc57b0b22))))) (q (q (q (q (w 0x290403c87b10782 0x175c10d805b0076 0x91a03cc57b0b22 0x93c1228837044e) (w 0x1f7c12e874902ca 0x290403c87cf0f7a 0x1af432c802d0076 0x1aec34086b3104a)) (q (w 0x86c545805b0afa 0x1e62bd85910bae 0x1f543d980190e7d 0x175c10d80790fda) (w 0xec520857b0b22 0x1ca02dc05b005a 0x16e01d805b1592 0x4cc0a9801f03a9))) (q (q (w 0x1a9c2b9854f0042 0xd840cd8215013a 0x2c01d81cf00b6 0x16e19a87308043) (w 0x27ac3a0407383d2 0x1e400c826c80f3 0xcd439640198642 0x17bc49780730032)) (q (w 0x29042be86bd0d66 0x4240d483a5005a 0x11944ce812f047a 0xec54580210aaa) (w 0x16ac15584a88033 0x27417d84b70026 0x143c1d2848d025e 0x29040e78019097e)))) (q (q (q (w 0x6601d80a30076 0x114a010c4470c5d 0xccc11f403b913a 0x108c49b88930eb6) (w 0x159424f854906d6 0x22f429881af02fa 0x59c1808159097e 0x64295820d0b92)) (q (w 0x22d439340738016 0x109c45680211126 0x1e61808159073e 0x27600c83011225) (w 0x9e4122826b0191 0x1af432c822714ce 0x60419086b3104a 0xb42be86bb0d02))) (q (q (w 0x2a2c01e8ab50286 0xd041c940a3813a 0x172429583610336 0x2c3db872702ce) (w 0x28c1e488930aee 0xf445458019013a 0xe84009409d8c96 0x27604e8ad30dae)) (q (w 0x125402382af01f5 0x159c117851f0082 0x183c1b183c707fe 0x191c2be86bd0d66) (w 0x1c4411a87fd0f82 0x52c0c787f10e9a 0x1d141258a528083 0x28140d285d10cd2))))))) (q (q (q (q (q (q (w 0x1ce43da852702a2 0x1a0412787b10f5e 0x1aec32c860f06c6 0x15f403486bd0d66) (w 0x18e41a7804100ae 0x20b42b78115032a 0x29040e7849d096e 0x2742a1818f02de)) (q (w 0xb454580190602 0x7dc16d40418016 0x18e430085490552 0x71c464409d8016) (w 0x276005809d10de 0x45416d854903ed 0x14c40d7849f0ae6 0x4a04ec42f013a))) (q (q (w 0x3bc07380a3874a 0x8a204ec09d0153 0x93c32880c9904a 0x24b404e834f0207) (w 0x1e445e8073126e 0x641808159021a 0x1ce02084bf1516 0x4541a7810300d1)) (q (w 0x12dc0fe891b062a 0x5bc52081cf093a 0x10425f80730a86 0x10654580190602) (w 0xe64073808d0025 0x10412f81d3039a 0x1a60c7811a8083 0xe9c0418067014d)))) (q (q (q (w 0x2a2c0d9817d030e 0xda428c837106c2 0xfc2e381ff0022 0x1134213876b0cce) (w 0x104005835500d2 0xf41c740198032 0x14f42db8927069e 0x1624205827315e6)) (q (w 0x1a8438887010dfa 0x64545857d0d72 0x544511842e8083 0x239c2a883a902ca) (w 0x1a635d86630816 0x26cc2be80410286 0x28ec11a40418032 0x102c47385510752))) (q (q (w 0x10452587e30e22 0x2a2c2be86bb0cc6 0x18b2020c0191366 0x292c3de81650f92) (w 0x2a2c40b87df0e1a 0x102c2a840738032 0x8043f18711046a 0x15f40398041018e)) (q (w 0x10654580191366 0x1ce52083791225 0x1e602c855f0c59 0x1e4032883d0079) (w 0x18ac139894d0386 0x292c35e81db0f66 0x1f543f887030afa 0x1cc4d980410fda))))) (q (q (q (q (w 0x10654580190af6 0x1cf2039c0f30e01 0x86c039804900d2 0x1644016857b0bae) (w 0x3544d9857d0082 0x10ba039c0191516 0xe940f5407984fa 0x198c3598079025e)) (q (w 0x644d9857d0d76 0x179203cca8b0e02 0x3a405e85df04ca 0x1d0c17c80f7009a) (w 0xea42178a3b019a 0x102c01b805911ce 0x5b40074037805a 0x3e01b873d0e42))) (q (q (w 0x68425880330645 0x3dc05e83a50e82 0x28ec066812f05f2 0x16447383a9085e) (w 0x198c35e862b0c1e 0x1c82019c4a10d76 0x3c019873d0542 0xd8403c88930092)) (q (w 0x354020802d00e6 0x1acc41286bd0c1e 0x1ae435086bb0cc6 0x3e00c89b30afa) (w 0x9840c0826b0e91 0x594113824f0436 0x15ec3de85d704ba 0xce3868591005a)))) (q (q (q (w 0x1d2407686c102ed 0xcc1b983610412 0x1f7c38688930e5a 0x19644128681001e) (w 0x35435e86b30d76 0x2a2c00c89b30afa 0x1c4a007c041005a 0x224c38f872d0092)) (q (w 0x281c21380210792 0x2a2c00c800f1482 0xf44007c041005a 0x264032837c8067) (w 0x1042bd82730642 0x138c2be86bd0cb2 0xde00780190fda 0x1c0c21783a90475))) (q (q (w 0x3c3ea80191516 0xe940f1812a8083 0x4bc07b80c30e46 0x1640198041019a) (w 0x2a2c381857b0faa 0x138c2be86bd0c1e 0x65c00780190fda 0x8ea007c00f006e)) (q (w 0x5942a8803384e2 0x1b3c35e860f09ce 0x294449140378032 0x183c38887c102ca) (w 0x643f186cf0d7a 0x172409c40419516 0x10600783010082 0x15c4022814f03b1)))))) (q (q (q (q (q (w 0x288c51d88cb107a 0xf2401b82090e72 0x15ec0ed80d5005a 0x2c54580190d9e) (w 0x6044878a668093 0xf42e88a05106e 0x1bf402f83210de6 0x10406a802d00ae)) (q (w 0x1964273857b03b6 0x1b3c35d86810d7a 0x1360248a8b0032 0x82439c837100bd) (w 0x1b3c024804d006e 0x2a2c0ed80d5005a 0x177201bc57b0032 0x2f43078745053e))) (q (q (w 0x1af413483e9018a 0x15f40fd831d009e 0x17c39e404982ca 0x8ac18e8049069e) (w 0x224c19087210286 0x76c01b87010f62 0x2a2c06a802d0af6 0x88201bc0410032)) (q (w 0xdc2e483610b9e 0xf341294037801e 0x290421380211226 0xc045458037077a) (w 0x24443264037801e 0x1f143f4873f007a 0x1c0c36786bd0c1e 0x53c02f81d8807b)))) (q (q (q (w 0x232c41e8571008a 0x1061b880ed1476 0xc8454581db007a 0x642bd81710f66) (w 0x3c18080370fe2 0x29041e8400f8016 0x3e01b800f0faa 0x1b3c205801d02e9)) (q (w 0x2ea01bc70d06da 0xdc1e586cf00d2 0xde00c84e71516 0x154435e860f0065) (w 0x1f04019c01d0d9e 0x139c01b83010312 0x2d40a140378032 0xdc3f1870105fe))) (q (q (w 0xde005800f1516 0x4d412f82e1025d 0x408b8753021e 0x3c00c803700ba) (w 0x40c440378016 0xdc213839f0182 0xcd201bc00f0032 0x40201ec16b024e)) (q (w 0x1ec01e801301d6 0xffc20686d102d6 0xea01ec00b05e2 0xe7c010809b091e) (w 0x29041d0842710ba 0x95c2da40218016 0x15ec38685d70816 0x83a01dc6fd09ce))))) (q (q (q (q (w 0xe04533837b06a6 0x20dc2e883d90cca 0x1af432c84e7140a 0x1b3c35d86810302) (w 0x1bcc01e83c6808b 0x1bc4350803b008a 0x1b3c00e806b0d72 0x64273802d0dfa)) (q (w 0x164454580570006 0x120a001c037001e 0x102c0a687051542 0x1c3437886f305c2) (w 0x43c0cc831b0072 0x2a2c12f800301b2 0x7e2001c00f006e 0x164273802d803a))) (q (q (w 0x23c201dc0190d9e 0xee00c803b0796 0x43c09a82e10071 0x6400180010076) (w 0xe005800f04be 0x2a2c38083cb0285 0x164401080030032 0x1eca001c00f006e)) (q (w 0x15f43918199005a 0x2a2c38180590406 0x860018019001e 0x2a2c38182030065) (w 0xb60018019001e 0xad439f80cd1279 0x8401687b30636 0x15f435e860f00b2)))) (q (q (q (w 0x3c1018a8b0e06 0x1f52007c0030032 0xe001800f0392 0x2a2c12c85550351) (w 0x3c2508276801f 0xea400c823b0006 0x1afc0a1400f884e 0xe0018355001e)) (q (w 0x3e09788610025 0xa00cc1650485 0xc844a14003894e 0x5ac04980aa8043) (w 0x64c0de870e805b 0x2141b380968067 0x88a01bc00b0102 0x1f8201cc6590bde))) (q (q (w 0x20140a484c10162 0xf6125866e8077 0xf406781830e89 0x182434085d10cd2) (w 0xc8412786530cae 0xaa416a403d82ca 0x1160058367043e 0x10600584750081)) (q (w 0x1a12024c4730b15 0x340e5404d8abe 0x199c052400d8056 0x1bc031404f807e) (w 0x2c0e78191086e 0x1760b681f480af 0x66c06e8361001d 0x17e4e88aba801f)))))))) (q (q (q (q (q (q (q (w 0x1fea031c4f90fc1 0x574031839f0426 0x14c40c832b0186 0x20543f7870f0e5e) (w 0x4cc0af804480a7 0x1160cd805d01da 0x1bba02ec45100a5 0x19f411b865f11ee)) (q (w 0x1f8403188c30622 0x5441b0803b0336 0xc1c40a80450e96 0xf4c157861c8077) (w 0x15c3f0840b0692 0x41a02bc19b0ff6 0x15c0bf81b5003e 0x3c1b082d9019a))) (q (q (w 0x73c0a8819b102a 0x2064022874b0076 0x1fbc387805300ba 0x16342a489c8801f) (w 0xd843278a490b6a 0x2432007c00f0b92 0x1f8437788f3081a 0xc6419486308077)) (q (w 0x14e1bc8818808b 0x91418480b30ed9 0x4641be861d01f6 0xc7c0618af701ae) (w 0x5ac0bb405782ca 0x8643a5405d86e2 0x334014805100ba 0xec30e803901f6)))) (q (q (q (w 0x185402b872f02ca 0x1a1432c860f0bde 0x1f8440a840b13ea 0x20343e887ef0f7e) (w 0x87405187fa80c7 0x344018874b03ba 0xc6013804b01f2 0x180c02e853b0ddd)) (q (w 0x1fbc3e8812901da 0xfa437588208097 0x1a74025874b06a6 0x2f401885df0bba) (w 0x1cbc0b28063018a 0x183c2f7861500ae 0x102c4fa86850cb2 0x1fbc3df87e1102a))) (q (q (w 0x151a018c80d0fa2 0x1fec1bc881901b6 0x30c40a880d073e 0x15fc0f8404b8e1e) (w 0x1cbc00584510bae 0x3c3df80310096 0x106c51a40318e1e 0x180c05986128097)) (q (w 0x9d4180881880af 0x1f4402b405d8c0e 0x60411681a280af 0x1c5c57b406388fe) (w 0x18c34286590072 0x14402b80cf0bb2 0x17443c80fb0052 0xc7c0b287d1101a))))) (q (q (q (q (w 0x3c39787bf0186 0x1f8401887ef0e1e 0xe606486068053 0xf845188037027d) (w 0x111c0b5802d00ce 0x2b4057402d835a 0x4c422a83ff0e96 0x11c127847f0906)) (q (w 0x3d407d86510cf6 0xe4190803b0bda 0xb201bc00b02ca 0x1e9c24186ef07fe) (w 0x2a94105402d88ea 0x2094127837d04ca 0xb4342867b0cb2 0xc840b2880d0252))) (q (q (w 0x96a016c2311032 0x281401e86690262 0xe423f8181045a 0x1c5c07c403d82ca) (w 0xdf4552835300aa 0x19ec32c8825049e 0xb43a5803d0d0a 0xe401b80c5017a)) (q (w 0x203411888190642 0x1fbc3df81650fa2 0xc401487e10aa6 0x10a2014c70f001e) (w 0x17443c80cd0c9e 0xa422e80c30f7e 0x3e007870f0062 0x14a014c1250fc1)))) (q (q (q (w 0xa41cf87fb05ee 0x1c3c397815d0186 0xb640a800f0fde 0x248c066864f085d) (w 0x2ab434283a90c1e 0x1f8427280591186 0x1d2c1b282828063 0x1c3c018814702a2)) (q (w 0xb440a800f0fde 0xb63df802d1452 0xde43fd8aa91031 0x132018c815073e) (w 0xa402c89f509ca 0xc413981650fc2 0x1fbc0078815005a 0x17407d40298e1e))) (q (q (w 0xa400787e100b2 0x1c3c06187ef02ba 0xc60258028805b 0x206201bc897056d) (w 0x1fec0d0803109ee 0x1c3c397802d073e 0xa40b9802d801e 0xd841f640318016)) (q (w 0x115429585c90682 0x1d2c0a8803b0bc2 0x1fbc38787e10062 0x2c0168029001e) (w 0xc601687bf1452 0x3ec01c84511031 0x28a40b287e100b2 0x3c3f7870f0062)))))) (q (q (q (q (q (w 0x5cc3df4031805a 0x114458403b8016 0x1d14131809f0112 0x17dc412892304ca) (w 0x120c342867b0c1e 0x54402c80c5081a 0xccc4cd8aae808b 0x11437783ed0622)) (q (w 0x114440c85c906c2 0x1f8401d874b02a2 0x2c3df87d1101a 0x7ca01dc7ef1452) (w 0x34432c85df106e 0xc8401e89230d0a 0x1d2c22888190072 0x1f4440687e10082))) (q (q (w 0xdcc0ed8a2902ca 0xc406280bd0076 0x3c3f7870f005a 0x11c4571400f8052) (w 0x1c3c06188908053 0x3c22588190656 0x1134007402d8e5e 0xfc51d400f805a)) (q (w 0xc6005821e805b 0x146201dc00b1191 0x2c09a403d8016 0x11600586388083) (w 0x19fa023c00b06cd 0x2c143404b8016 0x14600580e2809b 0x782029c00b10b9)))) (q (q (q (w 0x2c0e040558016 0x2e005814080af 0x2a2a02ec02d0289 0x172007c00f0c9e) (w 0x1fc007405d81da 0x23b41d4882280c7 0x19e0c980a080cb 0x1dc0074069801e)) (q (w 0x148441488c280d7 0x145c01f88ee80df 0x58c00c86df084e 0x1f043da806f028e) (w 0x1fca00cc4790056 0xf82037c4cb09ae 0x27d433e865f00ca 0xac03780b70032))) (q (q (w 0x18c007806900d6 0x6dc01d80448033 0x238437680a7027a 0x1b0c01f83f5019a) (w 0x8c25388231576 0xe41d383e1003e 0x205c03380770f7a 0xac05b80630032)) (q (w 0xcc0504019801e 0x1bf2019c019001e 0xcc382807704de 0x1c1c38680630e22) (w 0x66007802b0032 0xe941f0812f1575 0x1b7a019c02b016e 0x1154213804f0b8a))))) (q (q (q (q (w 0x7c01180070bfa 0x51c0b18165074e 0xcc0f285810cb6 0x164015886b0816) (w 0x1ef42e28232800f 0xac0a881650e92 0xf0c4828922803f 0x208c55d83a9019a)) (q (w 0x21ac05b801f07c2 0x1e00380590056 0x1c142c38aa90409 0x1fc388803303ca) (w 0x64003870d0056 0x9bc3eb4007801e 0x1f6403b87b100ce 0x1fc3f187df0056))) (q (q (w 0x24ca00cc007001e 0x2adc3d881650642 0x18c3f187df0e02 0x1e00780070032) (w 0x66007807503a1 0x118c2e180cb0441 0x1c03f8018803f 0xac00f4007801e)) (q (w 0x1b2003c00f000e 0x1e003800f01c2 0x8200cc00f02f2 0x1f044518a33066a) (w 0xde41cf8ab70f6a 0x1c4200fc3bd050a 0xcd4392402186f2 0xc8455483b30186)))) (q (q (q (w 0x1ff40e2805a8047 0x68401b4033902e 0x8c3fc81050642 0x59451983790066) (w 0x1f92011c01f073e 0x7441aa87ed026e 0x8e1cf802306f2 0xe7c3828aa90041)) (q (w 0x6400f80230e1a 0x18200cc00f000e 0x3c003801905de 0xa41658aba800f) (w 0x2dc1f085c10b0a 0x2af4003800f0056 0x1fba003c007001e 0xc003400f8896))) (q (q (w 0x660238a6a800f 0x17a00fc5c70021 0xe941248003025a 0x42a010c007070e) (w 0x632011c00703a6 0xbc41268087014e 0x199c009807d03b2 0x28ec02e802d0086)) (q (w 0x6402383a50092 0x205a00cc00704be 0x1f040b288f9017e 0x134c0e880210e22) (w 0xac403839f0fc6 0xa6001881900ce 0x2fc0ae83250581 0xba41f88587102e))))))) (q (q (q (q (q (q (w 0x134c0e880210e22 0xac403839f0fc6 0x1c001881900ce 0xce0068056805b) (w 0x1c3a014c02d0051 0xa4001802100fe 0x1c00580288043 0x334048842e8017)) (q (w 0xc44424807108aa 0x85c01e849b044a 0x1f840b2825f071a 0x1c2c48273073e) (w 0xa4005881503ae 0x8401180030f7e 0xa4001800f000e 0xa2005c02900fe))) (q (q (w 0x722005c00b00aa 0x2a44ce400f86aa 0x1c00183888043 0x392014c0030e1e) (w 0xcd40918417012a 0x95408e811e805b 0x21cc03e82db0172 0x134047802d12c6)) (q (w 0xc442a5830b0dde 0x1f8413382250062 0x843f7802301e2 0x3fc01e839f0052) (w 0xb6003800304be 0x174441b890f0ac5 0x1a0432a834b140a 0x77c31486270cc6)))) (q (q (q (w 0x6ec4b182db0386 0x1f44406802d033a 0x1f8401184d300b2 0xe7c01481d7100a) (w 0x2c01087ef003a 0xc12f80ff007a 0x643a5402d800e 0x3c412f80ff005a)) (q (w 0xe7c01481d70046 0x1c001802106e6 0x17842bc81ec8033 0x10c182842f08aa) (w 0xdcc12f803d069a 0x1c0778027003a 0x18cc25789c8804f 0x8e401a83ff082e))) (q (q (w 0x203407780270526 0x1cbc00e80590fa2 0x9e003830b0dde 0x67c1308685048d) (w 0x33449180710c1e 0xf41a682db060a 0x741b9825f0b22 0x199c00d402d800e)) (q (w 0x230422a842f007e 0x7412f82db069e 0xe944b1401b800e 0x76401682930036) (w 0x20342c8875f004e 0x75c40284d30fa2 0x1cbc193830b0dde 0x1fbc01187e10016))))) (q (q (q (q (w 0x64094818b073e 0xa407880030042 0x97c112800706e6 0x174407e401b800e) (w 0x1a042cc834b140a 0x188c31488250cc6 0x258c16d81c303be 0x6e40dd8121007a)) (q (w 0x1f44248801b033a 0x8c269805904be 0xa40eb88050fc2 0x1cbc193801d073e) (w 0x1fbc00588150032 0x6e00380030042 0x79c02185d30775 0x2c2c880ed06e2))) (q (q (w 0x8412f81d7073e 0x6c3a5401d800e 0xc40a8019003a 0x1c06880048033) (w 0xb0c10d874b01a6 0x4ec20585d7002e 0xdcc00c855304e6 0x8c3e8800b0b22)) (q (w 0x1fbc0eb88050fc2 0xc1cf80290042 0xb844b14005800e 0x1efc087801506b2) (w 0x1c001825f000a 0x6ac12f8032800b 0x97c1708023000e 0x1600380050356)))) (q (q (q (w 0x2e00980530885 0x97a00ac0070309 0x1c1624017800e 0x6e00380408033) (w 0xcc2000c0070001 0x1c156401d800e 0x8e003838a8043 0xeb2013c0070731)) (q (w 0x1c0c44029800e 0xc6003808a805b 0x6aa019c0070481 0x1c0d84035800e) (w 0xe600381d2806f 0x2201dc00703dd 0x1c0e64009800e 0x1e0038024807b))) (q (q (w 0xc2012c0030fdd 0x444108830d037e 0x5200ec005003a 0x39c0134031806e) (w 0xe401e80310026 0x1c02b4013802e 0x1e01a800d002e 0x6fa006c12312f5)) (q (w 0x5600280150032 0x1f7a013c0030e1d 0x2a017c701005e 0xc1c1d08865003a) (w 0x122c013400b8026 0x240068014803b 0x141438680098076 0xd403f8587005e)))))) (q (q (q (q (q (w 0x4c00b801d0056 0x4c0028000801b 0x1fbc55e87ec802b 0x36000800c805f) (w 0xc01780050026 0xbc00687d4805f 0xd54006c0050026 0xc600187e0805f)) (q (w 0x36006802f0b7a 0x1c3c011c5c10045 0x1fba017c0030916 0xbc00180150046) (w 0x1e00380128047 0xbe49c802b03c9 0x143868003102a 0x1fb400083bd0026))) (q (q (w 0x14009800d0046 0x12c242801e8047 0x171c00b80330032 0x6601185bd004e) (w 0x18ec1498ac901bd 0x1442328011030e 0x4c2de85c7089a 0x6407883bd0006)) (q (w 0x460118373001a 0xc3df84630035 0x4601180110b7a 0xac2e181e50b01) (w 0x205200cc013000a 0x441de80190006 0x1f82006c023001a 0x4c0028701005e)))) (q (q (q (w 0x5c01980088023 0x1c38740098026 0x1c3a004c3790012 0x44004802b0016) (w 0x2600685530006 0x3c00280130002 0x2c00a87d48017 0x6401840098012)) (q (w 0x342a980090016 0x1400187fa8013 0xb403f801c8017 0x60008024801f) (w 0x1c008c013000a 0x674010400f801e 0x1c1c290840b098e 0x79449c87050e06))) (q (q (w 0xef42a9801d0056 0x4c006800f0012 0xa2007c011000a 0x154c007802b03ca) (w 0x4c00483bd001a 0x56c3974009800a 0x2c2c387400f889a 0xec2008c0090006)) (q (w 0xc00740158006 0x24006800b002a 0x22005c0130022 0x72004c00b0b7a) (w 0x600980050002 0x118c35f8ad302d1 0x2400080030f7e 0xe))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h28 h44 h59 h64 h74 h91 h106 h107 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u110 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2167 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2329 110)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u110 (R u101 (R u98 Z1936 98) 101) 110)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1040,Z2016,Z3422⟩,⟨Z284,Z1215,(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R (R Z614 u74 74) u108 108),Z1440,Z2687,Z3928⟩,⟨Z821,Z1638,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4017⟩⟩,⟨⟨(R u65 Z67 65),Z1076,(R Z2058 u102 102),Z3503⟩,⟨Z379,Z1232,Z2594,Z3829⟩,⟨(R u110 Z706 110),Z1513,Z2764,Z3949⟩,⟨Z898,(R u106 (R u98 Z1753 98) 106),(R u127 Z3240 127),Z4042⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u110 Z2358 110),Z3566⟩,⟨Z470,(R (R Z1340 u74 74) u122 122),Z2648,Z3868⟩,⟨Z773,Z1540,(R Z2832 u63 63),Z3973⟩,⟨Z934,(R (R Z1839 u34 34) u44 44),(R u127 Z3295 127),Z4077⟩⟩,⟨⟨Z176,Z1187,(R u107 Z2413 107),Z3656⟩,⟨(R u107 (R u91 Z548 91) 107),(R u91 Z1423 91),Z2664,Z3904⟩,⟨Z794,(R u127 (R u91 Z1586 91) 127),Z2904,Z3994⟩,⟨(R Z1014 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3322,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4154,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),Z2025,Z3434⟩,⟨Z308,Z1219,(R u110 Z2476 110),Z3778⟩,⟨(R Z643 u5 5),(R u21 Z1461 21),Z2692,Z3934⟩,⟨Z825,Z1648,(R u127 (R u121 Z3132 121) 127),Z4025⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1081 21),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3514⟩,⟨Z403,(R u121 (R u91 Z1274 91) 121),Z2624,Z3853⟩,⟨Z724,Z1518,Z2771,Z3955⟩,⟨Z906,Z1765,(R u127 Z3251 127),Z4046⟩⟩,⟨⟨Z149,(R u21 Z1140 21),(R u110 Z2365 110),Z3599⟩,⟨(R Z481 u42 42),(R u91 Z1372 91),Z2652,Z3877⟩,⟨Z778,Z1545,(R u127 Z2840 127),Z3977⟩,⟨Z968,(R u98 Z1845 98),(R u127 Z3299 127),Z4089⟩⟩,⟨⟨Z180,Z1193,(R u127 Z2418 127),Z3665⟩,⟨(R u91 Z555 91),(R u91 Z1427 91),Z2674,Z3912⟩,⟨Z804,(R u127 (R u91 Z1592 91) 127),Z2909,Z4002⟩,⟨Z1019,(R u37 Z1969 37),Z3327,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2031,Z3447⟩,⟨Z334,Z1223,Z2541,Z3784⟩,⟨(R Z668 u69 69),Z1500,Z2699,Z3938⟩,⟨(R u21 (R u1 Z836 1) 21),Z1653,Z3158,Z4029⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),Z2276,Z3521⟩,⟨(R u1 Z411 1),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2636,Z3858⟩,⟨Z743,Z1527,Z2792,Z3959⟩,⟨Z923,(R u107 Z1800 107),(R u127 (R Z3259 u123 123) 127),Z4067⟩⟩,⟨⟨Z156,(R u85 Z1158 85),(R u110 (R u106 Z2374 106) 110),Z3615⟩,⟨Z517,(R u91 Z1384 91),Z2656,Z3895⟩,⟨Z784,Z1556,Z2855,Z3982⟩,⟨Z972,(R u37 Z1874 37),Z3307,Z4097⟩⟩,⟨⟨Z184,Z1199,(R u127 (R u107 Z2425 107) 127),Z3690⟩,⟨Z565,Z1431,Z2678,Z3918⟩,⟨Z809,(R u127 (R u91 Z1598 91) 127),(R u121 Z2941 121),Z4007⟩,⟨Z1027,(R u101 Z1988 101),Z3372,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4165,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),Z2054,Z3488⟩,⟨(R Z349 u69 69),Z1227,(R (R Z2567 u34 34) u58 58),Z3821⟩,⟨(R Z694 u46 46),Z1507,(R u101 (R u85 Z2742 85) 101),Z3943⟩,⟨(R u85 (R u65 Z873 65) 85),Z1657,(R (R (R Z3182 u46 46) u61 61) u64 64),Z4035⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1110 85),(R u110 (R u101 Z2311 101) 110),Z3545⟩,⟨(R (R Z455 u74 74) u105 105),(R Z1336 u122 122),(R Z2644 u123 123),Z3862⟩,⟨Z757,Z1533,(R Z2803 u102 102),Z3966⟩,⟨Z927,(R u107 Z1811 107),(R u127 Z3291 127),Z4073⟩⟩,⟨⟨Z161,(R u85 Z1170 85),Z2391,Z3619⟩,⟨(R u91 Z544 91),(R (R u91 Z1392 91) u123 123),Z2660,Z3899⟩,⟨Z788,(R u91 Z1580 91),(R Z2884 u64 64),Z3988⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z3317,Z4107⟩⟩,⟨⟨Z189,Z1205,Z2435,Z3756⟩,⟨(R (R Z590 u28 28) u44 44),Z1436,Z2682,Z3922⟩,⟨Z816,(R Z1630 u64 64),(R (R u59 (R (R Z3024 u27 27) u43 43) 59) u63 63),Z4011⟩,⟨Z1036,(R u101 Z1998 101),Z3412,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4150,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1041,Z2017,Z3427⟩,⟨Z285,Z1216,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3763⟩,⟨(R (R Z615 u74 74) u108 108),Z1446,Z2688,Z3931⟩,⟨Z822,Z1643,(R (R Z3100 u122 122) u123 123),Z4019⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u21 Z1077 21),(R Z2059 u102 102),Z3509⟩,⟨Z400,(R u121 (R u91 Z1265 91) 121),Z2613,Z3830⟩,⟨(R u110 Z713 110),Z1514,Z2766,Z3952⟩,⟨Z899,(R u98 Z1754 98),(R u127 Z3245 127),Z4043⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),(R u110 Z2359 110),Z3568⟩,⟨Z471,(R u91 Z1368 91),Z2649,Z3874⟩,⟨Z774,Z1541,(R u127 Z2837 127),Z3974⟩,⟨Z936,(R (R Z1842 u34 34) u44 44),(R u127 Z3296 127),Z4079⟩⟩,⟨⟨Z177,Z1188,(R u127 (R u107 Z2414 107) 127),Z3658⟩,⟨(R u91 Z550 91),(R u91 Z1424 91),Z2665,Z3906⟩,⟨Z795,(R u127 Z1588 127),Z2906,Z3999⟩,⟨(R Z1015 u28 28),(R u37 Z1908 37),Z3323,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4155,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2028,Z3436⟩,⟨(R Z323 u5 5),Z1220,(R Z2486 u108 108),Z3780⟩,⟨Z645,(R u85 Z1475 85),Z2693,Z3935⟩,⟨Z826,Z1650,(R u121 Z3137 121),Z4026⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1084 21),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3515⟩,⟨Z404,(R u121 (R u91 Z1277 91) 121),Z2626,Z3854⟩,⟨Z736,Z1519,Z2776,Z3956⟩,⟨Z920,Z1775,(R u127 Z3252 127),Z4047⟩⟩,⟨⟨Z150,(R u21 Z1144 21),(R u110 (R u106 Z2367 106) 110),Z3608⟩,⟨(R Z484 u42 42),(R u91 Z1373 91),Z2653,Z3878⟩,⟨Z780,Z1547,(R u127 Z2841 127),Z3978⟩,⟨Z969,(R u98 Z1847 98),(R u127 Z3300 127),Z4091⟩⟩,⟨⟨Z181,Z1194,(R u127 (R u107 Z2420 107) 127),Z3668⟩,⟨(R u107 Z556 107),(R u91 Z1428 91),Z2675,Z3913⟩,⟨Z805,(R u127 Z1595 127),Z2910,Z4003⟩,⟨Z1020,(R u101 Z1985 101),Z3328,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4159,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u85 Z1064 85),Z2034,Z3454⟩,⟨Z335,Z1224,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3810⟩,⟨(R Z670 u69 69),Z1501,(R u37 (R u21 Z2710 21) 37),Z3940⟩,⟨(R u21 (R u1 Z842 1) 21),Z1654,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4030⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R u37 Z2291 37),Z3522⟩,⟨(R u1 Z417 1),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2639,Z3859⟩,⟨Z745,Z1529,Z2794,Z3962⟩,⟨Z924,Z1801,(R u127 (R Z3260 u123 123) 127),Z4070⟩⟩,⟨⟨Z158,(R u85 Z1166 85),(R u110 (R Z2379 u102 102) 110),Z3616⟩,⟨(R (R Z538 u27 27) u43 43),(R (R u91 Z1389 91) u123 123),Z2657,Z3896⟩,⟨Z785,Z1561,Z2859,Z3983⟩,⟨(R u91 Z979 91),(R u37 Z1875 37),Z3308,Z4099⟩⟩,⟨⟨Z185,Z1200,(R u107 Z2426 107),Z3694⟩,⟨Z576,Z1432,Z2679,Z3919⟩,⟨Z811,Z1606,(R u121 Z2943 121),Z4008⟩,⟨Z1031,(R u101 Z1995 101),Z3373,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1069 85),Z2055,Z3491⟩,⟨(R Z352 u69 69),Z1228,(R u98 Z2577 98),Z3823⟩,⟨(R Z695 u46 46),Z1510,(R u101 (R u85 Z2745 85) 101),Z3944⟩,⟨(R u85 (R u65 Z875 65) 85),Z1658,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1111 85),(R u101 Z2316 101),Z3546⟩,⟨Z460,(R (R Z1337 u74 74) u122 122),(R Z2645 u123 123),Z3863⟩,⟨Z769,Z1537,(R Z2804 u102 102),Z3967⟩,⟨Z929,(R Z1814 u97 97),(R u127 Z3292 127),Z4074⟩⟩,⟨⟨Z173,(R u85 Z1171 85),(R (R Z2403 u43 43) u63 63),Z3620⟩,⟨(R u107 Z545 107),(R (R u91 Z1393 91) u123 123),Z2661,Z3900⟩,⟨Z789,(R u127 Z1583 127),(R Z2885 u64 64),Z3989⟩,⟨Z989,(R u101 Z1895 101),Z3318,Z4108⟩⟩,⟨⟨Z190,Z1206,Z2444,Z3759⟩,⟨(R (R Z591 u28 28) u44 44),Z1437,Z2683,Z3923⟩,⟨Z817,(R (R Z1631 u28 28) u64 64),Z3052,Z4012⟩,⟨Z1037,(R u101 Z2000 101),Z3413,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),Z2019,Z3428⟩,⟨Z287,Z1217,(R u110 Z2465 110),Z3764⟩,⟨(R Z616 u108 108),Z1447,Z2690,Z3932⟩,⟨Z823,Z1646,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4020⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u21 Z1078 21),(R u107 Z2214 107),Z3510⟩,⟨Z401,(R u121 Z1268 121),(R Z2617 u49 49),Z3831⟩,⟨(R u110 Z717 110),Z1515,Z2768,Z3953⟩,⟨Z903,(R u106 (R u98 Z1758 98) 106),(R u127 Z3246 127),Z4044⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),(R u110 (R u106 Z2361 106) 110),Z3569⟩,⟨Z473,(R u91 Z1369 91),Z2650,Z3875⟩,⟨Z775,Z1543,Z2838,Z3975⟩,⟨(R Z962 u27 27),(R Z1843 u44 44),(R u127 Z3297 127),Z4085⟩⟩,⟨⟨Z178,Z1189,(R u107 Z2415 107),Z3661⟩,⟨(R u107 Z551 107),(R u91 Z1425 91),Z2666,Z3909⟩,⟨Z796,(R u127 Z1589 127),Z2907,Z4000⟩,⟨Z1017,(R u37 Z1909 37),Z3325,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),Z2029,Z3437⟩,⟨Z331,Z1221,(R u121 Z2516 121),Z3782⟩,⟨Z647,(R u85 Z1481 85),Z2696,Z3936⟩,⟨Z829,Z1651,(R u127 (R u121 Z3143 121) 127),Z4027⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1085 21),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3517⟩,⟨Z405,Z1288,Z2630,Z3855⟩,⟨Z740,Z1520,Z2777,Z3957⟩,⟨Z921,(R u107 Z1796 107),(R u127 Z3257 127),Z4048⟩⟩,⟨⟨Z151,(R u85 Z1156 85),(R u110 (R u106 Z2368 106) 110),Z3609⟩,⟨Z512,(R u91 Z1375 91),Z2654,Z3879⟩,⟨Z781,Z1550,(R u127 Z2849 127),Z3979⟩,⟨(R u91 Z970 91),(R u98 Z1848 98),Z3302,Z4092⟩⟩,⟨⟨Z182,Z1195,(R u107 Z2421 107),Z3670⟩,⟨(R u107 (R u91 Z557 91) 107),(R u91 Z1429 91),Z2676,Z3914⟩,⟨Z806,(R u91 Z1596 91),Z2911,Z4004⟩,⟨Z1022,(R u101 Z1986 101),Z3331,Z4137⟩⟩⟩,⟨⟨⟨⟨Z35,Z4162,Z35,Z35⟩,(R u85 Z1065 85),Z2045,Z3458⟩,⟨Z336,Z1225,(R (R Z2563 u49 49) u58 58),Z3811⟩,⟨Z671,Z1503,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨(R u85 (R u65 Z862 65) 85),Z1655,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),(R u110 (R u101 Z2304 101) 110),Z3524⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2641 u123 123),Z3860⟩,⟨Z747,Z1530,Z2797,Z3963⟩,⟨Z925,(R u107 Z1808 107),(R u127 (R Z3262 u123 123) 127),Z4071⟩⟩,⟨⟨Z159,(R u85 Z1167 85),Z2382,Z3617⟩,⟨(R u91 Z541 91),(R (R u91 Z1390 91) u123 123),Z2658,Z3897⟩,⟨Z786,(R (R Z1575 u27 27) u63 63),(R Z2880 u64 64),Z3984⟩,⟨(R u91 Z980 91),(R u37 Z1880 37),Z3309,Z4105⟩⟩,⟨⟨Z186,Z1201,(R u127 (R u107 Z2427 107) 127),Z3752⟩,⟨(R (R Z588 u28 28) u44 44),Z1433,Z2680,Z3920⟩,⟨Z814,(R (R Z1628 u28 28) u64 64),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4009⟩,⟨Z1033,(R u101 Z1996 101),Z3382,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1073 85),Z2056,Z3500⟩,⟨Z369,Z1229,(R u98 Z2583 98),Z3827⟩,⟨Z700,Z1511,(R u101 (R u85 Z2746 85) 101),Z3946⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R Z3206 u122 122),Z4038⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1112 85),(R u101 Z2322 101),Z3550⟩,⟨Z462,(R (R Z1338 u74 74) u122 122),(R Z2646 u123 123),Z3864⟩,⟨Z770,Z1538,Z2806,Z3969⟩,⟨Z930,Z1818,(R u127 Z3293 127),Z4075⟩⟩,⟨⟨Z174,Z1180,(R (R Z2408 u43 43) u63 63),Z3653⟩,⟨(R u91 Z546 91),(R u91 Z1421 91),Z2662,Z3901⟩,⟨Z790,(R u91 Z1584 91),Z2891,Z3991⟩,⟨(R Z1011 u28 28),(R u101 Z1896 101),Z3319,Z4109⟩⟩,⟨⟨Z191,Z1213,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3760⟩,⟨(R Z612 u74 74),Z1438,Z2684,Z3925⟩,⟨Z818,(R (R Z1632 u28 28) u64 64),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4013⟩,⟨Z1038,Z2009,Z3417,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),Z2022,Z3433⟩,⟨(R (R Z298 u69 69) u102 102),Z1218,(R u110 Z2475 110),Z3776⟩,⟨(R (R Z617 u74 74) u108 108),(R u21 Z1449 21),Z2691,Z3933⟩,⟨Z824,Z1647,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4022⟩⟩,⟨⟨Z88,(R u21 Z1080 21),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3512⟩,⟨Z402,(R u121 Z1271 121),Z2623,Z3832⟩,⟨(R Z718 u74 74),Z1516,Z2770,Z3954⟩,⟨Z904,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R u127 Z3247 127),Z4045⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R u110 (R u106 Z2362 106) 110),Z3570⟩,⟨Z476,(R u91 Z1370 91),Z2651,Z3876⟩,⟨Z777,Z1544,Z2839,Z3976⟩,⟨(R u91 Z967 91),(R (R Z1844 u34 34) u44 44),(R u127 Z3298 127),Z4087⟩⟩,⟨⟨Z179,Z1191,(R u127 Z2416 127),Z3663⟩,⟨(R u107 (R u91 Z554 91) 107),(R u91 Z1426 91),Z2667,Z3910⟩,⟨Z797,(R u91 Z1591 91),Z2908,Z4001⟩,⟨Z1018,(R u37 Z1960 37),Z3326,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),Z2030,Z3439⟩,⟨Z332,Z1222,(R Z2537 u97 97),Z3783⟩,⟨Z648,Z1496,Z2697,Z3937⟩,⟨Z830,Z1652,(R u127 (R u121 Z3144 121) 127),Z4028⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1103 85),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3519⟩,⟨(R u1 Z408 1),Z1305,Z2632,Z3856⟩,⟨Z741,Z1521,Z2790,Z3958⟩,⟨Z922,(R u107 Z1799 107),(R u127 (R Z3258 u123 123) 127),Z4065⟩⟩,⟨⟨Z155,(R u85 Z1157 85),(R u110 Z2371 110),Z3610⟩,⟨Z513,(R u91 Z1381 91),Z2655,Z3881⟩,⟨Z783,Z1553,(R u127 Z2850 127),Z3981⟩,⟨(R u91 Z971 91),(R Z1869 u108 108),Z3303,Z4095⟩⟩,⟨⟨Z183,Z1197,(R u127 Z2424 127),Z3689⟩,⟨(R u107 (R u91 Z558 91) 107),(R u91 Z1430 91),Z2677,Z3915⟩,⟨Z808,(R u127 (R u91 Z1597 91) 127),(R u121 Z2939 121),Z4006⟩,⟨Z1026,(R u101 Z1987 101),Z3339,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4163,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),Z2047,Z3467⟩,⟨Z343,Z1226,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3816⟩,⟨(R Z693 u46 46),Z1504,(R u101 (R u85 Z2736 85) 101),Z3942⟩,⟨(R u85 (R u65 Z868 65) 85),Z1656,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),(R u110 (R u101 Z2310 101) 110),Z3525⟩,⟨(R u65 Z446 65),(R (R Z1314 u28 28) u58 58),(R Z2642 u123 123),Z3861⟩,⟨Z750,Z1532,(R Z2802 u102 102),Z3964⟩,⟨Z926,(R u107 Z1809 107),(R u127 (R Z3263 u123 123) 127),Z4072⟩⟩,⟨⟨Z160,(R u85 Z1168 85),Z2386,Z3618⟩,⟨(R u107 Z542 107),(R (R u91 Z1391 91) u123 123),Z2659,Z3898⟩,⟨Z787,(R (R Z1579 u27 27) u63 63),(R Z2881 u64 64),Z3987⟩,⟨(R u91 Z982 91),(R u37 Z1885 37),Z3316,Z4106⟩⟩,⟨⟨Z187,Z1202,(R u127 Z2428 127),Z3755⟩,⟨(R (R Z589 u28 28) u44 44),Z1435,Z2681,Z3921⟩,⟨Z815,(R (R Z1629 u28 28) u64 64),(R u59 (R u57 Z3001 57) 59),Z4010⟩,⟨Z1034,(R u101 Z1997 101),Z3399,Z4143⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u85 (R Z1075 u69 69) 85),Z2057,Z3501⟩,⟨Z378,Z1230,(R Z2589 u122 122),Z3828⟩,⟨Z705,Z1512,Z2753,Z3947⟩,⟨Z896,(R u106 (R u98 Z1752 98) 106),(R u127 Z3239 127),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1128,(R u110 (R u106 Z2356 106) 110),Z3564⟩,⟨Z465,(R (R Z1339 u74 74) u122 122),Z2647,Z3866⟩,⟨Z772,Z1539,Z2813,Z3972⟩,⟨Z932,Z1825,(R u127 Z3294 127),Z4076⟩⟩,⟨⟨Z175,Z1182,(R u127 Z2411 127),Z3654⟩,⟨(R u107 Z547 107),(R u91 Z1422 91),Z2663,Z3903⟩,⟨Z793,(R u91 Z1585 91),Z2903,Z3993⟩,⟨(R Z1013 u28 28),(R u101 Z1901 101),Z3321,Z4110⟩⟩,⟨⟨(R Z270 u5 5),Z1214,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3761⟩,⟨(R (R Z613 u74 74) u108 108),Z1439,Z2686,Z3926⟩,⟨Z820,Z1635,Z3096,Z4014⟩,⟨Z1039,Z2011,Z3418,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
