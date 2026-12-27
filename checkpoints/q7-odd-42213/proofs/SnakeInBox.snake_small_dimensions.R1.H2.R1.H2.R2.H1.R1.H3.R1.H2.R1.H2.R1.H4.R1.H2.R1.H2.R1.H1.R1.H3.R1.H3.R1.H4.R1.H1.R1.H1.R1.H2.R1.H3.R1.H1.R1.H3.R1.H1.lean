import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2742599 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 126455112319016) (lf 141838207991812) (lf 141838207991812)) (lf 4228243471) (lf 16040730831) (lf 8121147447)) (node (lf 927837191354310790) (lf 846777897163571348) (lf 15101288605) (lf 141304224751857)) (node (lf 1302559) (lf 106115557187741) (lf 59930430971941) (lf 3359031)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 69826438291503) (lf 3539313))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 62125695688745) (lf 14027448465) (lf 8389615707)) (node (lf 14161207443) (lf 101717107859607) (lf 53332690001999) (lf 3252619)) (node (lf 35736342749213) (lf 69823350956091) (lf 108203214782563847118569510) (lf 3178821)) (node (lf 1035927981128999046) (lf 15369543813) (lf 1144045712428351662) (lf 3416479))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 132504104607919) (lf 1794259) (lf 1711436585663037500)) (node (lf 47832446984211) (lf 136902151184553) (lf 140202833862871) (lf 3277079)) (node (lf 123708011454621) (lf 106115691405495) (lf 66527500738601) (lf 3211609)) (node (lf 828759099802173604) (lf 14027382921) (lf 9445818464107209818288) (lf 1490998))) (node (node (lf 24740957921293) (lf 3959873587) (lf 122060220809366) (lf 140204578824383)) (node (lf 32437673631771) (lf 35738222026805) (lf 9371950412022486253726) (lf 3162411)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 139104396091621) (lf 3408231)) (node (lf 90673421238059478307602444) (lf 12249124497688531337228) (lf 2056419) (lf 125354795368476)))) (node (node (node (node (lf 9798992004) (lf 123157516910646) (lf 9798992004) (lf 9798992004)) (lf 11879702695) (lf 16040845519) (lf 7986798679)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1843405) (lf 141303956250849)) (node (lf 86441664369572614550765582) (lf 106115557138589) (lf 107598678058756990325784612) (lf 3506487)) (node (lf 10847144912193109417990) (lf 9445602264933327044768) (lf 132507192058063) (lf 3252619))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 15101206733) (lf 17114833147)) (node (lf 29139004465157) (lf 828762948696850582) (lf 69825498701855) (lf 3350935)) (node (lf 53330676293663) (lf 35738356146207) (lf 130857387704486) (lf 3227975)) (node (lf 57727112241189) (lf 1468220762757849094) (lf 13577312605488510992464) (lf 3539325))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 14698569875) (lf 1153060609606910140)) (node (lf 47832446984199) (lf 1531963) (lf 140202833862815) (lf 3178789)) (node (lf 1351717) (lf 106115691372703) (lf 13282196226605860028456) (lf 3211615)) (node (lf 828759099802157192) (lf 13289160840) (lf 1007733) (lf 1867876))) (node (node (lf 95118293082253) (lf 12148170899) (lf 8120967255) (lf 1153061709118423230)) (node (lf 120407194837147) (lf 68723570860085) (lf 1585320401457250336) (lf 3309867)) (node (lf 99517413499013) (lf 35738356162593) (lf 132507057627309) (lf 3178857)) (node (lf 12684992677) (lf 1679557) (lf 1859763) (lf 138548935098396)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 62128917192783) (lf 1693419988264583272)) (node (lf 1543675923) (lf 11437512784544503578646) (lf 16980385949) (lf 9482770506747171700960)) (node (lf 7010483411371519295630) (lf 139101174472861) (lf 125909249589412) (lf 3277119)) (node (lf 100616656707719) (lf 1459221259950268420) (lf 132507191861423) (lf 3449251))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 16175079633) (lf 17114816699)) (node (lf 12147925139) (lf 101717107974313) (lf 69825364418639) (lf 3547567)) (node (lf 53330676293649) (lf 69823216705591) (lf 62129454243941) (lf 3244363)) (node (lf 10920940892388331929608) (lf 15503909063) (lf 141303419363565) (lf 3441023))) (node (node (lf 9731907719) (lf 132504104607913) (lf 1761367) (lf 14093884496544902398014)) (node (lf 118209782145171) (lf 12819341499) (lf 140202699579599) (lf 3211559)) (node (lf 55528894308389) (lf 105015911309471) (lf 62129722662957) (lf 3490145)) (node (lf 1532077) (lf 1695949) (lf 974931) (lf 2064508))) (node (node (lf 9961593105863934074886) (lf 1482805) (lf 1827035) (lf 141304359002353)) (node (lf 1286173) (lf 68723839311925) (lf 15101206689) (lf 3178801)) (node (lf 1026915284316102788) (lf 1441187619047604256) (lf 1135037413527748780) (lf 3244399)) (node (lf 8707709976289488437388) (lf 6376005711) (lf 8121131109) (lf 123155906297886)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 62128917192721) (lf 2039992)) (node (lf 10403094675) (lf 101717107957927) (lf 16980222109) (lf 3162371)) (node (lf 8191210140627843072142) (lf 9298023808194401632412) (lf 61029942616103) (lf 3473729)) (node (lf 127005875364007) (lf 1876165) (lf 140203773255855) (lf 3187075))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 91882494649641645491191824) (lf 8855446076609906966672) (lf 1711436586065756268)) (node (lf 12147925125) (lf 136901614297257) (lf 123710025195735) (lf 3244303)) (node (lf 123705863954577) (lf 69823216672799) (lf 62129454243881) (lf 3211601)) (node (lf 101716705222823) (lf 118211393151111) (lf 141303419117745) (lf 1277980))) (node (node (lf 11342520453) (lf 1466419) (lf 52232641470487) (lf 141304358985967)) (node (lf 118209782145159) (lf 12550824091) (lf 9371954918371161194702) (lf 3408169)) (node (lf 10773132750418941878276) (lf 140200551833775) (lf 68726792429613) (lf 3424613)) (node (lf 4094042157) (lf 1679437) (lf 1007667) (lf 100066027552796))) (node (node (lf 96217938911367) (lf 11363716796102272647188) (lf 14967070931) (lf 141304358969537)) (node (lf 10478020867438799912972) (lf 68723570810925) (lf 6913040483) (lf 3424565)) (node (lf 56628003282983) (lf 141300197744825) (lf 62129856897071) (lf 3408241)) (node (lf 7449485359) (lf 7449862223) (lf 7852564533) (lf 138549069316126))))) (node (node (node (node (node (lf 1106053) (lf 136350717116456) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 14966972615) (lf 8523800679)) (node (lf 44533509398541) (lf 828761849185206420) (lf 2072795) (lf 141304224751841)) (node (lf 52231030431771) (lf 139101174472891) (lf 59930162274341) (lf 3408183)) (node (lf 56628540137479) (lf 9445602264933595545776) (lf 13503521126143398363182) (lf 3359091))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 35737416622097) (lf 132506252353743) (lf 8389615675)) (node (lf 7748434236364146507923) (lf 105015642742935) (lf 69825498701911) (lf 3260675)) (node (lf 53328528793629) (lf 35738356211759) (lf 127008828350631) (lf 3293509)) (node (lf 1035927981531652230) (lf 1630279) (lf 1974385) (lf 3441021))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 1728659) (lf 16980599021)) (node (lf 30238650327047) (lf 864792845495992488) (lf 123710025162911) (lf 3490077)) (node (lf 123708011454609) (lf 106115691405471) (lf 66528037642281) (lf 3227993)) (node (lf 792726454291169416) (lf 13960265924) (lf 1153054011731607728) (lf 1572928))) (node (node (lf 42333143965709) (lf 3691405331) (lf 118211594469526) (lf 140203773386943)) (node (lf 50029859676187) (lf 35738222026781) (lf 1843297) (lf 3195179)) (node (lf 99517145063557) (lf 1581121) (lf 132507057823949) (lf 3424615)) (node (lf 11879686309) (lf 14027432133) (lf 2056403) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 16040714383) (lf 7986798647)) (node (lf 7674638256168252850316) (lf 34638307680295) (lf 2072801) (lf 141303956250817)) (node (lf 88521357582479) (lf 139101174472885) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 100617059377319) (lf 9445602263833815416992) (lf 132507192058031) (lf 3375481))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 62126769446957) (lf 16174948557) (lf 16980599003)) (node (lf 1243008891726479364) (lf 855785096552431766) (lf 69825364451415) (lf 3416479)) (node (lf 35736342732817) (lf 69823350956079) (lf 127008761233574) (lf 3293511)) (node (lf 10920688686960707141640) (lf 14430101703) (lf 13577312605488510992432) (lf 3359103))) (node (node (lf 1122313) (lf 132504104607917) (lf 1728709) (lf 2089087)) (node (lf 10256777031044682629126) (lf 4228358203) (lf 140202699612375) (lf 3195173)) (node (lf 29140078370853) (lf 140200686117047) (lf 1941613) (lf 3318163)) (node (lf 385069) (lf 13960265864) (lf 958515) (lf 1884262))) (node (node (lf 112710479126669) (lf 12550856883) (lf 23086432342) (lf 1153061708313116862)) (node (lf 120407194820755) (lf 68723570860061) (lf 17248821471) (lf 3326251)) (node (lf 125906229502117) (lf 1441187619047702576) (lf 139104127590605) (lf 3260777)) (node (lf 11611185293) (lf 15906480325) (lf 1728691) (lf 139648446742556)))) (node (node (node (node (lf 2483134469) (lf 138550679928886) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 62128917192781) (lf 2097401)) (node (lf 1812111379) (lf 11437512780695877238806) (lf 2072781) (lf 9482770506747171569856)) (node (lf 8191075032088930599054) (lf 103915996946589) (lf 1062975421309026468) (lf 3375425)) (node (lf 127005875314855) (lf 1679557) (lf 140203773452495) (lf 3473785))) (node (node (node (lf 4764917767) (lf 131956697071716) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 15101206673) (lf 16846119099)) (node (lf 99516339626117) (lf 136901614297269) (lf 69825364418591) (lf 3383707)) (node (lf 88521357631633) (lf 69823216705567) (lf 66527500755045) (lf 3293515)) (node (lf 10920940892388331913224) (lf 14430036103) (lf 141303419363537) (lf 3473791))) (node (node (lf 11342520455) (lf 132503030800529) (lf 6376054855) (lf 14093884496544365527102)) (node (lf 100615985488007) (lf 16845873339) (lf 122609976598687) (lf 3227943)) (node (lf 55528088969221) (lf 140200551866551) (lf 68727060930637) (lf 3514795)) (node (lf 1532079) (lf 1794253) (lf 974899) (lf 2080894))) (node (node (lf 87420906365063) (lf 11363464594523139899412) (lf 1794259) (lf 141304359002337)) (node (lf 18143888236565) (lf 68723839311917) (lf 17248821409) (lf 3211569)) (node (lf 1026919682631049348) (lf 1441187618913386528) (lf 1957999) (lf 3285391)) (node (lf 1433647) (lf 7449747535) (lf 8121131061) (lf 125354929586206)))) (node (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 17181909176)) (node (lf 12013707411) (lf 101717107957911) (lf 1135030266031079580) (lf 3187075)) (node (lf 8191210140077751713934) (lf 9298023808193998979228) (lf 108203214782563847118798918) (lf 3506497)) (node (lf 127005875298439) (lf 1613957) (lf 1144046262788341966) (lf 3219847))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 6107619411) (lf 14020088513050675347516)) (node (lf 810733704834072708) (lf 106115288703145) (lf 140202833862875) (lf 3178773)) (node (lf 123708011454623) (lf 69823216607263) (lf 66527500754985) (lf 3359063)) (node (lf 101716168335497) (lf 127007486173319) (lf 1153054011731837136) (lf 1294366))) (node (node (lf 11342585993) (lf 3691421747) (lf 103367511432038389123694614) (lf 141304358985951)) (node (lf 819742003734659206) (lf 16845856923) (lf 9371954918371161194654) (lf 3424553)) (node (lf 10773348923201055662084) (lf 140200551833759) (lf 13429734148748914294828) (lf 3457381)) (node (lf 3288702989) (lf 5436448837) (lf 811091) (lf 105563585773596))) (node (node (lf 113811198697607) (lf 11363716799950764670996) (lf 16846151899) (lf 141304358904033)) (node (lf 10537361549) (lf 68723570810909) (lf 15504023779) (lf 3473717)) (node (lf 30239321546759) (lf 106115691323553) (lf 69826572574799) (lf 3441009)) (node (lf 4228243495) (lf 7449731087) (lf 8523817079) (lf 100066832859176))))) (node (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 7449468943) (lf 16040714439) (lf 8523800663)) (node (lf 97316511015049) (lf 846776247694688404) (lf 1794205) (lf 141304224751809)) (node (lf 86441664234464075638292494) (lf 103916399665309) (lf 107598678076773038304280644) (lf 3424567)) (node (lf 10846928735012546469894) (lf 9445602264933595545760) (lf 13503584176538181550126) (lf 3391859))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 123709085573265) (lf 8523833435)) (node (lf 1220629) (lf 855785096552530086) (lf 69825498701903) (lf 3293443)) (node (lf 35736342749201) (lf 35738356211743) (lf 131407143297191) (lf 3342661)) (node (lf 1384489) (lf 56630687948871) (lf 62129856946225) (lf 3473789))) (node (node (node (lf 13355901063) (lf 139654620758136) (lf 13355901063) (lf 13355901063)) (lf 106114751766697) (lf 14698602707) (lf 17249050861)) (node (lf 47830836371463) (lf 1116998273120780468) (lf 140202833862863) (lf 3359007)) (node (lf 864779649745649808) (lf 140200686117051) (lf 13282196226605860044900) (lf 3277145)) (node (lf 828755251310133384) (lf 114362498449544) (lf 1153054011597390000) (lf 1753174))) (node (node (lf 9887797121270329483268) (lf 12282405043) (lf 122060220711062) (lf 1153061709118554334)) (node (lf 87421711769747) (lf 68723839311931) (lf 6510338081) (lf 3244331)) (node (lf 125906229469349) (lf 35738356260913) (lf 132507057823917) (lf 3457383)) (node (lf 12685025453) (lf 1712333) (lf 2056371) (lf 131951865233436)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 11879702671) (lf 8781650092566125265038) (lf 7986667575)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 1843357) (lf 141303956119745)) (node (lf 122606352326807) (lf 106115557073053) (lf 129757741859012) (lf 3522875)) (node (lf 96218610196615) (lf 1613893) (lf 140203907735759) (lf 3408249))) (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 14027432081) (lf 16980598971)) (node (lf 99516339626131) (lf 855784546461073558) (lf 52232909938719) (lf 3449251)) (node (lf 53328528777233) (lf 69823350956063) (lf 130857387475110) (lf 3162443)) (node (lf 10920940892388331929636) (lf 15503843527) (lf 13577312605488242360368) (lf 3383707))) (node (node (lf 22541129293831) (lf 132503030833297) (lf 1613973) (lf 14093884496544902529118)) (node (lf 100615985488019) (lf 4228341787) (lf 122610245099679) (lf 3227941)) (node (lf 55528357437477) (lf 106115691307167) (lf 68727060930661) (lf 3375457)) (node (lf 163831125229612) (lf 13960249480) (lf 1007735) (lf 1966192))) (node (node (lf 112711552835717) (lf 12282388627) (lf 1794139) (lf 1148555359906676926)) (node (lf 981871590655615122) (lf 35738221977645) (lf 15101321377) (lf 3391789)) (node (lf 125906229436549) (lf 1441187619047702560) (lf 139104127590573) (lf 3342701)) (node (lf 15906218149) (lf 1941709) (lf 137454121795762) (lf 100066161770526)))) (node (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 53331750395921) (lf 17181909176)) (node (lf 5570207763) (lf 11437512784544503480342) (lf 1679517) (lf 9482770506746634698944)) (node (lf 8191210140627843104918) (lf 139100905971885) (lf 129757741613220) (lf 3408193)) (node (lf 127004935774343) (lf 15369609413) (lf 140203773452463) (lf 3506553))) (node (node (node (lf 4765048839) (lf 136354743648356) (lf 4765048839) (lf 4765048839)) (lf 91880723694654925561987088) (lf 16174948497) (lf 1144052860663316666)) (node (lf 10537312389) (lf 106115288719529) (lf 69825364353055) (lf 3178761)) (node (lf 106113677910173) (lf 34638307647519) (lf 57731273498665) (lf 3342667)) (node (lf 97318121824421) (lf 15503777927) (lf 132507191877809) (lf 3539327))) (node (node (lf 92918464454789) (lf 8855301943827497320616) (lf 5839052823) (lf 14093884494345342271550)) (node (lf 118208171532423) (lf 12819325083) (lf 140202699579551) (lf 3309863)) (node (lf 55528894341157) (lf 140200551866527) (lf 68727060930605) (lf 3375461)) (node (lf 12483674284) (lf 1794255) (lf 1007715) (lf 86871887822876))) (node (node (lf 96217938927759) (lf 11363716799950764785700) (lf 2056411) (lf 141304358969585)) (node (lf 10478020867438799962132) (lf 68723839311901) (lf 1153045214564843680) (lf 3375413)) (node (lf 1368103) (lf 106115691421857) (lf 69826572574823) (lf 3342703)) (node (lf 3288719399) (lf 6375989319) (lf 8389566565) (lf 126454441230366)))) (node (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 15101206735) (lf 2056315)) (node (lf 14161191059) (lf 105015777091751) (lf 1826911) (lf 3195139)) (node (lf 1318945) (lf 1564735) (lf 108203214782563847118798886) (lf 3522881)) (node (lf 819750800968704134) (lf 15369543813) (lf 1080995317645164718) (lf 3375485))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 5839151123) (lf 1711436586065756220)) (node (lf 1237015) (lf 136902151184565) (lf 123710025195679) (lf 3293461)) (node (lf 106113677893777) (lf 96111964126363120197550110) (lf 66528037642341) (lf 3490135)) (node (lf 101716168319113) (lf 127008023044231) (lf 1153054011731837104) (lf 1376296))) (node (node (lf 756683911430455428) (lf 3959857203) (lf 122609976533143) (lf 141304358985919)) (node (lf 963857191810515078) (lf 9224227824150620029082) (lf 9371954918371161129118) (lf 3457321)) (node (lf 99517413531813) (lf 140200551768223) (lf 13429788193594314162220) (lf 3539301)) (node (lf 7315267629) (lf 7315529805) (lf 811059) (lf 117658213859356))) (node (node (lf 113811198828687) (lf 101716973625493) (lf 14967070875) (lf 141304358904001)) (node (lf 12684861595) (lf 68723570745373) (lf 15436906723) (lf 3506485)) (node (lf 56628540153895) (lf 106115557105825) (lf 69826572574767) (lf 3457393)) (node (lf 3154436111) (lf 14027448519) (lf 8121147495) (lf 117659019165736))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 91277957943850287122137102) (lf 13893165199) (lf 8523800631)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 16980336797) (lf 141304224686273)) (node (lf 86441664369572614550798358) (lf 106115557138605) (lf 107598678076773038304280612) (lf 3473719)) (node (lf 10847144907794660253702) (lf 9445602264933595480224) (lf 140203907735783) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 136353804124246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605737) (lf 132505178595473) (lf 8523833403)) (node (lf 29139004465171) (lf 855785096552530070) (lf 53332689936415) (lf 3326211)) (node (lf 53328528793617) (lf 69823350956087) (lf 130857387704518) (lf 3211591)) (node (lf 26940786663461) (lf 56630687883271) (lf 62129722695729) (lf 3506557))) (node (node (lf 13356032135) (lf 132503030833321) (lf 14430134419) (lf 17249050813)) (node (lf 47832447049751) (lf 1116998273120780456) (lf 123710025097375) (lf 3522847)) (node (lf 1008894837821505680) (lf 106115691372719) (lf 13282196226605860044840) (lf 3490139)) (node (lf 828759099802173576) (lf 114362498449544) (lf 974965) (lf 1835104))) (node (node (lf 86321394720901) (lf 12550840499) (lf 999917328870719638) (lf 1153061709118554302)) (node (lf 102815008792731) (lf 33539064504349) (lf 6510223393) (lf 3260715)) (node (lf 125905424130181) (lf 35738356260897) (lf 139104396091565) (lf 3539303)) (node (lf 15906250925) (lf 15906513101) (lf 1859795) (lf 136349911810076)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 1712209) (lf 2039929)) (node (lf 1204243) (lf 11437512784544503578662) (lf 15101173917) (lf 141303419248833)) (node (lf 87421577519247) (lf 139101174472877) (lf 129757741858980) (lf 3211583)) (node (lf 127005338443943) (lf 178125984538628) (lf 140203907735727) (lf 3424633))) (node (node (node (lf 4764852231) (lf 139653010145376) (lf 4764852231) (lf 4764852231)) (lf 62126769446953) (lf 123709085556881) (lf 17114816731)) (node (lf 10537312403) (lf 106115288719541) (lf 69825364451359) (lf 3514795)) (node (lf 53330676293661) (lf 34638576148511) (lf 1071983720075411622) (lf 3195211)) (node (lf 10920940888539839889416) (lf 13893165191) (lf 13577312604388730732592) (lf 3408255))) (node (node (lf 1188959098322862084) (lf 106114751733905) (lf 14094467220) (lf 14093884496544902529086)) (node (lf 118208171532435) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3309861)) (node (lf 29139809902597) (lf 140200686117039) (lf 62129722662989) (lf 3408225)) (node (lf 1433773) (lf 181425459019852) (lf 974947) (lf 2031736))) (node (node (lf 17043571204103) (lf 837769598330101906) (lf 12765696389844703002650) (lf 141304359002361)) (node (lf 981886983952621714) (lf 35738221977629) (lf 17248821457) (lf 3457327)) (node (lf 810742502202318980) (lf 11806208975238779502624) (lf 1135039063399170220) (lf 3162479)) (node (lf 15906349229) (lf 1695823) (lf 8389599349) (lf 105563719991326)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 62127843418129) (lf 17181909176)) (node (lf 10134659219) (lf 93696104730988573316399126) (lf 2072733) (lf 9482761497348356702400)) (node (lf 8191210140627843104910) (lf 9298023808194401697948) (lf 1892455) (lf 3440961)) (node (lf 100617059360903) (lf 13758931077) (lf 131407143362735) (lf 3539321))) (node (node (node (lf 9597689991) (lf 138553766936676) (lf 9597689991) (lf 9597689991)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 2072701)) (node (lf 12147990677) (lf 136902151184567) (lf 105785658228184424664121374) (lf 3178765)) (node (lf 106113677910161) (lf 69823216672815) (lf 66528037642343) (lf 3391821)) (node (lf 101716168335525) (lf 127008023109831) (lf 141303419347153) (lf 1179664))) (node (node (lf 9731907717) (lf 8855234388183685070992) (lf 52232641470535) (lf 115457101795695841518534718)) (node (lf 118209782210711) (lf 16845889723) (lf 140202699514015) (lf 3375401)) (node (lf 55528894275589) (lf 105015642808479) (lf 68726792429645) (lf 3391845)) (node (lf 1417261) (lf 14631420108) (lf 1007699) (lf 98966515908636))) (node (node (lf 113810124972175) (lf 11363716799950764785684) (lf 1794203) (lf 141304358969569)) (node (lf 10478020867438799962124) (lf 33538661785629) (lf 1859683) (lf 3391797)) (node (lf 30239724216359) (lf 106115691389105) (lf 62129856897103) (lf 3375473)) (node (lf 4228259887) (lf 7449731143) (lf 8389566517) (lf 136350046027806)))) (node (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 16174948559) (lf 8523849851)) (node (lf 10403111059) (lf 105015777091735) (lf 69825498701915) (lf 3227907)) (node (lf 18144022470673) (lf 35738356244535) (lf 108203214755541699262988326) (lf 3547567)) (node (lf 1035923583082487942) (lf 15369609413) (lf 1144046262788145326) (lf 3391869))) (node (node (node (lf 10134610055) (lf 139653412798566) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 1761491) (lf 1711436586065690684)) (node (lf 30238650327059) (lf 136901614280873) (lf 123710025162959) (lf 3211543)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 62129454227497) (lf 3178841)) (node (lf 6789194545579406164104) (lf 1035945575865442438) (lf 1085498367919390896) (lf 1474612))) (node (node (lf 15944059559941) (lf 3557187603) (lf 122060220809414) (lf 141304358756543)) (node (lf 1269787) (lf 1548349) (lf 9371954918370892693662) (lf 3522857)) (node (lf 95119098552453) (lf 9371810785588751548590) (lf 13429788191944442740780) (lf 3359079)) (node (lf 7315234853) (lf 7315497029) (lf 111830139851395718072385586) (lf 123155772080156))) (node (node (lf 927828394321764486) (lf 846777897163571364) (lf 1843419) (lf 141304358772929)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 1876069) (lf 3522869)) (node (lf 56627600613383) (lf 106115288670369) (lf 69826438291535) (lf 3482023)) (node (lf 7449468967) (lf 14966989007) (lf 8121147479) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e090832506d9 0x1942424c265054d 0x181c19c884b8c3e 0x7a40f580fe909b) (w 0xd141a781d4909f 0x17442eb8650868b 0x1d5e3d087568baf 0x134422f48518ef2)) (q (w 0x1cee3d6873a90a7 0x215628f85dd0525 0x213242bc7ad0e01 0x1e843cf48598952) (w 0x21762f4852890b7 0xa4242fc5750c9d 0x218e32888618bb2 0x31c432c25b0521))) (q (q (w 0x21a63d687aa90cf 0xe6c227486b8f3a 0x1de2437c0b910db 0xd340ea487190b6) (w 0x13e428d43438686 0x1eac3d6878a869b 0x1fdc09d881c90e7 0x1e8438a4875905a)) (q (w 0x1eac3d6874c90ef 0x1acc3c185de8e9b 0x21e61ae81d48f07 0x1be243dc66f0c25) (w 0xecc02446f98f22 0x1ef415a87c290fb 0x64c295487f8f82 0x1f143de83b11103)))) (q (q (q (w 0x1d42441c7c10f96 0x21dc37b47518ea6 0x221e1d88462910b 0x1ef43e182c10f9d) (w 0x1ef415d87c29113 0x223631486489117 0x1942447c3b308c9 0x1eb43894891864e)) (q (w 0x22563d6879c9127 0x32a44bc8570e25 0x9140ea46bf8d7e 0x8040fe828e9133) (w 0x806380828e83fb 0x9ca44dc25b04f1 0x1dda139c27b0b96 0x22763af827b8f5a))) (q (q (w 0x1cca44fc6af0d85 0x7341e786e90e96 0x228e0c882a89143 0x229605882690501) (w 0xe0a453c0b10011 0xecc00448a984a2 0x22b60ae82869157 0x1bae0e686a90dd5)) (q (w 0x22be37b87a10f19 0x1422458c26d054d 0x181442248b38bba 0x13a43a6884c908b) (w 0x22d624a83d68e9b 0xf8c1e548b7890a 0x1e8437b43e38792 0x22ee1d984629173))))) (q (q (q (q (w 0x22f63e6853d0f91 0xaaa45fc1930a59 0xd4c0ea48c18316 0x224e44987aa9187) (w 0x22141b948c586e2 0x23263c8878e918f 0x233630888cb8e2e 0x1eb43af48cf86e2)) (q (w 0x19423aac75511a3 0x1ba40e648d38c4a 0x9ee13d87aa8dd3 0x6540e347ab8c9e) (w 0x235e1f483d691ab 0x9442e148d988e2 0x180c449885e91b7 0x237e12881c691bb))) (q (q (w 0x1e8a470c89706d9 0x1e443d148e38df2 0x239e471863c91cb 0x2e445348e984e6) (w 0x8bc4638272914f 0x187c31e48c782a2 0xf3400e828491d7 0xe4c24983e50632)) (q (w 0x110422183d70012 0x11d42f648ed8bd6 0x241eb826911df 0x23b4227839b0726) (w 0xec43e248ed914e 0x23ce21f846091e3 0x18d246cc8d9089d 0x11ee0e9847b0cb6)))) (q (q (q (w 0x1c043d6879d0c79 0x187c1938607051e 0x1efc15987c08cb7 0x23de193828e91eb) (w 0x181c19388e1051d 0x153428787c891c3 0x21dc3cf48f98a96 0x136247dc36d10ef)) (q (w 0x464088840308fa 0xbc42fb865a8223 0x23f63cc86e089b3 0x5405581cd0d76) (w 0x9dc13a812f0456 0xc9c12d88e106d6 0x240645b87b891ff 0x30447f890385de))) (q (q (w 0x19542e4845b0afa 0x1ec439e86510bae 0x1ab435786f50e26 0x1c0438287090d66) (w 0x1f4c19384a3051e 0x96c30681750746 0x1e7432046ad8592 0x1c2614787010d66)) (q (w 0x1cf61c983e50799 0xc943dd84cf07ae 0xbc42fb88f90e12 0x19bc31887d10cda) (w 0x183430981750d5a 0x13643e846ad84b6 0x1f3433a86810fa6 0x63c0db81d50d5a)))))) (q (q (q (q (q (w 0x1f04161825b0376 0x1864291852502ea 0xd8c47883ad0c26 0xe64288418f84e2) (w 0x5240a887c9036f 0x1c2630f88e68d5b 0x19d434087d30fa2 0x23fe22083d691f3)) (q (w 0xdcc482c12f1201 0x1c5447c87cd045e 0x241e13a86f70d56 0x14342f6856b11fd) (w 0x1f443e4862d0732 0x1ada47fc5f70bf2 0x89c03281cd11fa 0xdcc07b821f045a))) (q (q (w 0x1aac35787150d86 0xb743cf87a701be 0x3c4097831b0c7a 0x1ee2032c2c906c6) (w 0x1f4403280f7892a 0x110c004800b0926 0x1961ec82710bc6 0x29434a88f904e5)) (q (w 0x17b422786310c5a 0x184c271839300ca 0x240c47f86ad06c6 0x89e31985ec80cb) (w 0x176403283d70882 0x1ab447f8903120e 0x66414c87bd03aa 0x148c023818f0572)))) (q (q (q (w 0x1961d686190c26 0x1f420c7c44111dd 0x294249827311ce 0x8740d542c9889e) (w 0x7435581f10db2 0xc5c1e6879f0096 0x12541f683e50c7a 0x24249806d0fa2)) (q (w 0x241c2ec82c90886 0x1ab40e8827106c6 0x15b4286406d8726 0x17dc2fc87d10f92) (w 0x63c1eb839300da 0x5d40d2819d0532 0x1b60e786190c26 0x19b4137809b11b1))) (q (q (w 0x23843e9862f0bda 0x110445b87b9025e 0x1f0412d873d07ae 0x1b43de81bb0326) (w 0x744138861902ea 0x149402380651206 0xdb2032c3ad0a46 0x1acc3898903120a)) (q (w 0x183412d828f0e02 0x19418e829d0f82 0x23c41d6861902ea 0x74c45b88ec80cb) (w 0xa2415f819d039e 0xd8c03288f50f7e 0xeb430c8523008e 0xbec473827480cb))))) (q (q (q (q (w 0x187c036c9010bee 0x1f4c3e886ad04b6 0x19e434287bf0f82 0x22243e182bd056e) (w 0x186430983ad00ca 0x1eea032c5230c1e 0x4a43dd409b8236 0x63e0a481ac8237)) (q (w 0x6ae094832d06e1 0x1c12137c6290cc9 0xa3c14ec7b10f22 0x1e2434f42c98ca2) (w 0x15ba18bc0010dca 0xc6e286851103da 0x18f2291c7910db5 0xc6a292c6ab0f3e))) (q (q (w 0x96c13a456d8742 0x1abe2ea85068d5b 0x143235bc2650505 0x96c147456b8ad6) (w 0xd7a36dc6070d87 0xb5608c811305aa 0x28a1afc6a90d4d 0x7a40ea46a784d2)) (q (w 0x2124141828106a2 0x5440d646a984ca 0x1b6a382c53f0e03 0x18ac2f646db864e) (w 0x12a419c82c88e7b 0x203a46cc61f0c0e 0x18f2473c80b0a9a 0x22141b648ed91f6)))) (q (q (q (w 0xf5a47ec27711f3 0x170c2de83fd0ad2 0x170c0f385ba91ff 0x219e306886683cf) (w 0x240e2dd81e70ae1 0x6e610481b90339 0x18ea482c63103a9 0x17dc1b9890790ee)) (q (w 0x155431d490985e2 0xe2418683429217 0x2486c1350716 0x80234fc6a10d3e) (w 0x8241c142018d66 0x39c08a46a18422 0x89e22282268d67 0x9fa487c3df0c71))) (q (q (w 0x1ac436f491184ca 0x244e358870a8dbf 0x1ac437f4915851e 0xc5e18b81cc922f) (w 0x1ada48cc54b0c71 0x1b940e6491b8566 0x24762ee828e8dcb 0xf3a48fc5d50a09)) (q (w 0xbfc0ea47318e62 0xc4c18281d49243 0x248e43b8640860b 0x1c123bec77f0ef9) (w 0x1ac43c04705845e 0xa02358c71d0b5e 0x7a414049258046 0x23de30388f6924f))))))) (q (q (q (q (q (q (w 0x2122494c2b31221 0x1764328492b8566 0x1a6c34c8000925b 0x1a6e3bf86dc8d33) (w 0xa3236ec26b05b9 0xa4a146c2950ba6 0xafc30c429584b6 0x24c61d08510925f)) (q (w 0x238419385cb11d9 0x1a404549338c3e 0x24de2ec863c926b 0x1bdc3cf893984ee) (w 0x9b42f646ab8d56 0x39405146f78886 0xd54336479f815e 0x1e9c37e89389277))) (q (q (w 0x26408946fd8bee 0x23e647c82748227 0x17b249cc54d0c71 0x18ea16cc2db05b2) (w 0x24ea16dc55505f2 0x8b41b9493b8c62 0x24861838920927b 0x24fe326827b0b55)) (q (w 0x25061b888970519 0x23ca30ac2b30c29 0x1b7c0d649438986 0x251e1ca850c928b) (w 0x18624a4c01d0799 0x2536138894b8586 0x1f1a4a7c43f089d 0x184c3e9867700ca)))) (q (q (q (w 0x254e2e7850492a3 0x2556259832d0ca1 0x9e44abc5dd0a0d 0x1c7c3c886ff0eb2) (w 0x16f237fc7a90f46 0x16aa4acc5c307ce 0x8fc49047ab8f56 0x19324adc389070a)) (q (w 0x38c450495d8aea 0x9ec2d640e181c2 0x25863c887b092bf 0xd824b1c68d0c2d) (w 0x14aa4b2c1cf03a2 0xc06e496789f6 0x16540ea4969800a 0x83c0f2825692d7))) (q (q (w 0x1d624b6c389070a 0x25c631d896f91ca 0x24a24b9c4bf08bd 0x117a492c265124a) (w 0x118a4bac4450972 0x25e60688977888e 0x7524bdc43f08c5 0x1d7a4bec301061a)) (q (w 0x153428e863b112a 0xaa23afc5f509f2 0x167a44ac045008e 0x1604450497f880a) (w 0x227428d49818afe 0x13ec294489d8b56 0x16ac3c8877a9307 0x15343bdc51d0ec6))))) (q (q (q (q (w 0x187c2ba875e930b 0x13e42ba89848ebf 0x261e259884c930b 0x1c1c32b85d9052d) (w 0x1d943c8877f0f62 0x21442d546578ec6 0x2626120838890a3 0xe241c5834712f9)) (q (w 0x26362ea851a9317 0x1c7c2ee870b052d 0x261c32b87b50a3a 0xa5e19c80c70966) (w 0x1d8a32bc7910eb1 0x92c1a1470b92c2 0x1d923acc3850716 0x153431d47658efe))) (q (q (w 0x1d6e3bf875a92c3 0xd0c4c7c2090711 0xd0a4c8c3071242 0x264e1c2838b0492) (w 0xd0c11f80750435 0x264c18389211322 0xd1c12581d49323 0x26561c2838b0682)) (q (w 0x1e3a4cbc1990549 0x239631e878f91ca 0x266632684530a41 0x266e27c83a30a3d) (w 0xb724cec34103a9 0xd2c15240e781ce 0x6c00e828685bb 0x2686021819c933f)))) (q (q (q (w 0x19224d1c2110546 0xf429549a58ac2 0x26a62f08666934f 0x24d5c4310b85) (w 0x184070435f86be 0x26b608f80f501f2 0x26be16f831d0709 0xa924d8c2411241)) (q (w 0x20ca4c7c347131e 0xaa2419c5430a82 0xd1c49049b38336 0xa5a4dac38b0712) (w 0x1d408c42978aea 0xd861688360936f 0xc62461c3591185 0x5b414149b983a6))) (q (q (w 0x26f610a82a49377 0x99442482110551 0xdbc4498654937f 0x13e428e49c18aea) (w 0x21244df83609387 0x27161da83ca86c3 0x1182493c9270505 0x8bc4e049c78982)) (q (w 0x1c7638f871c9393 0xd824e5c4f90a3d 0x99414089bf0d52 0x1edc11887cc86c3) (w 0x27361a588488d53 0x5c24e7c9050ccd 0x2746141844f0732 0xe224e9c4310795)))))) (q (q (q (q (q (w 0xa5a4eac13b0686 0x10c15242978c1a 0x1d8e3c8876293af 0x24124a3c563128d) (w 0xc0c0ea49d9841e 0x13ec293430f861e 0x1534491836e93b7 0x1b1e38f86c686df)) (q (w 0x274a422c5ff1089 0x187c4aa49dd876a 0x19a42c7890492ab 0xbd43f149df8cd6) (w 0xcb446249e1907a 0x21e44ef48c592aa 0x26524f1c5871276 0xe2a4dac9b51362))) (q (q (w 0x19a24f2c3070496 0x279e48281d506aa 0x7ae01081eb02e1 0x226a4e6c2af1399) (w 0x14c46a489b8be6 0x2496159892491ab 0x19424f4c60310bd 0x181c44849eb8bf6)) (q (w 0x27b615c86189123 0x1bfa4aac60512a9 0x4dc4c946ff8bf2 0x261629889849327) (w 0xb223afc5310ebd 0x17d41b742c98c0e 0x272630189c886df 0x23124e0c6031381)))) (q (q (q (w 0x4dc4c848c58c0a 0x266630489989323 0x2352c6a50001 0x1a8c000469d8d3a) (w 0x1a8e37081cc8003 0x732370c6e30399 0x1bb40f041cd8dce 0x81e377820683c3)) (q (w 0xf3a167c70d059d 0x1cbc1e746e38e5a 0x1bb639983ce8dcf 0xf821e7c735079d) (w 0x1d1c23743e18e6e 0x1bbe3c285de88df 0x1b122efc7870bbd 0x1e840f046c58f5a))) (q (q (w 0xf863d083e083c3 0x81a377c7a10ddd 0x1e442ef42078efe 0x11be3a9846e8bbf) (w 0x1dba167c71f059d 0x1e64351470d8f32 0x1b8e3cc86e28d47 0x1a72365c79b0d95)) (q (w 0x1e6c370469d8f36 0x1b9e3cd86e68dc3 0x1b4a366c7890d99 0x1e2439446d38f12) (w 0x1ca63c487428e3f 0x2396c7730ed5 0x1dcc0e640018ee6 0x1af63a586bc839b))))) (q (q (q (q (w 0x1caa391c74b0e45 0x1d2c352472b8e96 0x1bb63a586ec8d4b 0x1d7a397c6031309) (w 0x152c28947338c06 0x144e22785e70c82 0x142a39ac8cd06e5 0x22cc13a450b82a2)) (q (w 0xcb4467473782a2 0xbbc17887e88e87 0x10c41cc83cc8e8f 0x22e43ab87368e97) (w 0x255c13a47378bf2 0x1ea43d189170cae 0x54429f854d0c76 0x31c14847538bee))) (q (q (w 0x17d44b0475f864a 0x1ed448982908ed7 0x31c12d8339130e 0x13141eb476f8bfe) (w 0x216c31c47738976 0x187c4c3877f8f5e 0xc6414047858a9a 0x1e1e2f28631124e)) (q (w 0x96c30888af04ed 0x1e4646182a68f13 0x1e6630888cb06d9 0xa0a3cdc8cd108d) (w 0xbd43eb47a182c6 0x17c441b47ad85e2 0x17d43c247d78bde 0x22be0c985288f0b)))) (q (q (q (w 0x141a459c1e513b1 0x9d42ea86fb0eb6 0x5442fc853f0ea6 0x9244ce48cb8a9a) (w 0x23361c58385047e 0x232a467c3470711 0xdca3a9c7530bb2 0x8c13f48cb85be)) (q (w 0x248e491837292af 0x2586117854d0bea 0x216c28385d50c71 0xc5a4c2c5f50eae) (w 0x19a24cec17902fe 0x8fc0ea49d98c52 0x5f428e49ef8492 0x234a4f8c4f90aea))) (q (q (w 0x104c1e748d3893e 0x153c2d449f38822 0x27de2f1846293eb 0x39a4fcc17d1385) (w 0x8bc1b940e784ce 0x111c06780a293f7 0x2b4072826913fb 0x2806131829093ff)) (q (w 0x280e2a1853f1069 0x117a502c2af1221 0x5f428f4a0789aa 0xce425486549413) (w 0x28361d783c49417 0x214a4f8c60713e1 0x120c1eb4a0f8756 0x283c509c4931423)))))))) (q (q (q (q (q (q (q (w 0x134c22f4a15887e 0x17641474a178756 0x286e0bd82929433 0x146a50ec54b0b51) (w 0x194250fc4f90aea 0x3544474a218666 0x288e2a68504911f 0x1a42512c61f0ed5)) (q (w 0x289e1c583810696 0x18f245dc0d51175 0x28ae1758a298c46 0x28b60fb81f90c9d) (w 0xa1c1428265058d 0x8e435186f0945f 0x28ce1d8845e9463 0x1c922aec1dd0ab9))) (q (q (w 0x28d600b838f06be 0x2762338c67104dd 0x35c47949d986b6 0xe0c18389de946f) (w 0x28e633e82af0696 0xa3a51dc5dd0a3d 0xb945144a3d83ee 0xce019851e947f)) (q (w 0x7d60fc81f51385 0xca520c75b0f25 0xf6c1c740338062 0x291618e828e9487) (w 0x1412523c5870b85 0x1bac3b64a4989f2 0xec4293455d8aba 0x293627c80329497)))) (q (q (q (w 0x18ea4e5c5fd1395 0x940044a4f923e 0x294e2fe89c294a3 0x14b251bc4d5146d) (w 0x12742324a558b0e 0x296605e8a578746 0x193a52dc4a50ca1 0xfa424d4a5d8c4e)) (q (w 0x159c4464a5f889e 0x109c0454a61862a 0x1dd42c1408b80ee 0x19b44d1846694c7) (w 0x162c0cc852894cb 0x28e412589de94cf 0xcfa51cc67d0696 0x179c293433f8e22))) (q (q (w 0x1c461d8858708ce 0x149c4d185e10cd9 0xec42c38a550e22 0x2c449389d08e23) (w 0x117a4e8c86f04d2 0x3642314a698766 0x1c741b64a6b8766 0x29be38b836c94db)) (q (w 0x194e32a85cd0ca5 0x29c61b886559126 0xf2a539c70b0ca5 0x17644484a7580a2) (w 0x29de42b88690522 0x277a53cc60b13f1 0x273a53dc67d068a 0x19f41258241068a))))) (q (q (q (q (w 0x29f64348650939f 0x18e453fc96f0a09 0x2a062fa855707b6 0x14d44fc83f70a3d) (w 0xfde0be860b09f2 0x161c4e7858712b1 0xe4c2274a838cfa 0x28ce21f8a32950b)) (q (w 0x2a1e05e83a308c9 0x1372544c3b10795 0x23ec4754a8b88e2 0x1922546c32711f7) (w 0x159c3244a8f8c5a 0x117c02280da9523 0x17842934a9388c2 0xd744ef4a958cca))) (q (q (w 0x23b617a88ec93bf 0x1bb2483c90706d9 0x14b224fc4a5093e 0x2a662c48a97875a) (w 0x193a100c2010dad 0x19d43094a9b8c0e 0x2a7e2b98652953b 0x2482446c66f1119)) (q (w 0x264c4c8895b042e 0x9040ea495b826e 0x29841a249918496 0x298609e838a9327) (w 0x2a8623385e70a55 0x2822551c3ab07ad 0x7ac07f4a098c16 0x215c1484aa5850a)))) (q (q (q (w 0x181c53b4aa78e26 0x2aa619284a914ef 0xf32555c43f10dd 0x188431c4397872e) (w 0xbcc2aa8922955b 0x11f41c98aa29247 0x28c22788f308c6 0x10fc13480b1019e)) (q (w 0x2abe067800888fb 0x11f623e8aab0011 0xf2a53bc32714ed 0x8540ce4ab180ae) (w 0xf2a559c52b0a4e 0x7c1e14ab587fe 0x1c4c1b84ab78796 0x113a55cc32714ee))) (q (q (w 0x148c0c74abb8162 0x255e4ab8280957b 0x223255fc2170b39 0x23741b84ac187da) (w 0x11d431a48dd8c3e 0x270c0d385aa88eb 0x1192561c77d0a0e 0x22562c3b301b2)) (q (w 0x187c3264ac7888e 0x2b2e2fa89389593 0x22ec23e4acd8c3e 0x1634481447d887e) (w 0x2dc1828280959f 0x12a41968a7095a3 0x2b56159861895a7 0x223256bc6810c25)))))) (q (q (q (q (q (w 0x1d9c2a5871d1196 0x185a3bdc9f90ef6 0x10042cf488d8d0a 0x27e601a83a89197) (w 0x182c1918181051d 0x2b6e0c1829295b3 0x192c29389510a51 0x2b7e178863a95bb)) (q (w 0x1224570c47f07ad 0x197416b863495c7 0x1976064818685af 0x24fa572c41509d1) (w 0x24fe30185750c3e 0xefa573c6830c2d 0x187c3d54ae98806 0x264446747ab8a9a))) (q (q (w 0x26564ca8303061e 0x269a4e7c587139d 0x158c2e249a78076 0x2bb600e893095d7) (w 0x1902577c6790c2d 0x17e4178854d14fe 0x2bc621f8a6a94ff 0x2bce30f85250f5d)) (q (w 0x265257ac2fb1096 0x15d432949958d0e 0x27941a2838495ef 0x2bee4b7864095f3) (w 0x143a42ec85d0549 0x14a257ec56502d6 0x143a032c52700ca 0x13ec2864aff89f6)))) (q (q (q (w 0x1d410480869603 0x2c16302884a9607 0x24aa4dec2171379 0x67a4ebc26513ae) (w 0x13ec0324b078086 0x2c2e2ba88011613 0x2c2a4aec60312b9 0x17d45114b0b8ae6)) (q (w 0xec41e14a2389f2 0x9ee13d85a8961b 0x2412587c57512ba 0x230c3358669137a) (w 0x2c4633c8668937b 0xaac589c209033d 0x2c5e21885c4962b 0x25ea58cc70b0c9d))) (q (q (w 0x14c42834b1b81b2 0x215c3c54b1d89f2 0x2c8627d85ec963f 0x19aa591c2f10ea5) (w 0x29042824b258b1e 0xeb42934b278c22 0x1992595c5931653 0x13143354b2d8b0e)) (q (w 0x23aa598c58d165f 0xe642274b3385ea 0x2cde3c68610966b 0x6da59cc1ed02dd) (w 0xe6428a4b3b89f6 0x25164a2875c967b 0x214a59fc3ab08c5 0x2a9c1b64853876e))))) (q (q (q (q (w 0x2d061168370954f 0x22425a1c5730a35 0x19dc3094b458c3e 0x2d260b68930968f) (w 0x184a5a5c68d0c25 0x4e427a4b4d8d12 0x2d3e21f845e8273 0xee606a83b908c9)) (q (w 0x2d46192812906e1 0xf5a5a9c43f14d1 0x118c23283ff088a 0xec02183cb07c6) (w 0x2d5e021846296ab 0x2b72077c47701dd 0x2afc3344b598bc2 0x244c47b4abf8cca))) (q (q (w 0xe642864b5b8ece 0x2d7e2518b4496bb 0x2d8612d85f704ed 0x9dc0a480a50a25) (w 0xbbc13b4b6384ea 0x2d9e1cc894e96cb 0x2a3a5b4c43f110d 0x110c59a4a8f8ac2)) (q (w 0x2db627d851096d7 0x2dbe1ff84010cd5 0x242a5b8c3b10a59 0xc9c148490b85e6) (w 0x132409c4b7384b6 0x2acc5aa852a8273 0x2f41484b558762 0x29fe2988a7e96eb)))) (q (q (q (w 0x170a5bbc4fb16a9 0x10042de4b79883e 0xe641e14b7b8b8a 0x2dfe1d5841f16fb) (w 0xdb25c0c3ad0795 0xffc1e24b83825e 0x283e21f8a0e970b 0x11825c3c31d0559)) (q (w 0x179c2864b89888a 0x144459c850c9717 0x10c41e64b398bce 0x2e3e0c981c4971b) (w 0xaa24e3c43f138d 0xf4c26e4b918326 0x2e5617a87349727 0x1ada5cbc2b10501))) (q (q (w 0x2b3a5ccc2b102ca 0x2b3e33d83d10846 0x2414182835501cd 0x93412180e783aa) (w 0x11841de8ac69737 0x8ec44c4ac788ca 0x101401e83be9133 0x22825cec3c3079a)) (q (w 0x5ba5cfc331066e 0x7fc0c24ba1804a 0x186a28fc51b0a3e 0x13ec4404ba38572) (w 0x172c2e382909103 0x44e04b8112974b 0x10a620e842907ad 0x2e9e30f82fb0c79))))))) (q (q (q (q (q (q (w 0x20e45d4c3b112cd 0x56a419c8330a76 0x1a9436680c91436 0x19025d5c6e90dca) (w 0x22e417c827503be 0x17944c74bad90b6 0x2ebe3378614931f 0x228a3d0c0b90f41)) (q (w 0x4843cc48a381b2 0x1e4c3084bb185ea 0x9943d04bb38d36 0x6644c147a18562) (w 0x2c7e58f86109307 0x14725dac4fb1495 0x128c3264a7394e6 0x110c4e84bb78c3e))) (q (q (w 0x24841a2898893a3 0x184a4c4caf913ca 0x16345bc4af98d16 0x2ee633c861296f3) (w 0x18425ddc15f0391 0xf9c2864bbd8a86 0x2efe2c38adc87cf 0x22325e0c6830c25)) (q (w 0xcb41b64bc3856e 0x2f1e3d488ea978b 0x2e0a5e4c6850c25 0x16544c14bcb85de) (w 0xbc42f988ea979b 0x12fc1d5845e979f 0x2f4e385895c97a3 0x272a4ebc2b313ad)))) (q (q (q (w 0x14cc52949cb8a66 0x282e3038a0a94a7 0x287a4f8c53913e1 0x18343af4a1f8a62) (w 0x142e2fc850a8ebf 0x20ca3c3c6290f0d 0x17dc5d348338a86 0x26d615789b4974f)) (q (w 0x23b23c4c6010f11 0x4a456948ed825e 0x262633e898895a7 0x1e6a4c9c67d1325) (w 0x17ec3a1479b8c02 0x293e2fa8a4e8e87 0x137a491c22b1245 0x29e226dc4db07aa))) (q (q (w 0x180c50f44df8a6a 0x29e63028bb6943f 0x2bd23c4c5f30f11 0x15044184af58bee) (w 0x25c4bb4bb78a76 0x29ce3018a7292ef 0x13e40a885f90a11 0x244019831697ab)) (q (w 0x9e413a81f70596 0x245c3618293035a 0x182c12d89130dbe 0x76413a4bd782fa) (w 0x1b7c48b8bd7035a 0x6b25ebc17d04b6 0x14d40fa82030402 0x7d626f817d0c16))))) (q (q (q (q (w 0x5c01980910d49 0x215c13c85090526 0x1b6436b88b90eae 0x182c27c825b0bf2) (w 0x8060be853502a2 0x245c5eb800d04f1 0xf7c1c7400d84b6 0x1424283801117af)) (q (w 0x8040d7800d0eba 0x14d42fc86e90e46 0x96c0fa84f902fa 0x55c13c41f582a2) (w 0x247648e851c8403 0x20ea5ecc1f903ee 0x232a5edc5ff0c12 0x1d2425b48cb841e))) (q (q (w 0x111423344b78dce 0x304131829288cf 0x1b9e32c85ec84c7 0x1d262ff8601100d) (w 0x1d24408860d104d 0x1abe357876a900f 0x14ba57dcafb1639 0x96c26c496b92d6)) (q (w 0x9be337826e89b3 0x32a5cbc265172d 0x32e148828f0062 0x2134439c8730c21) (w 0x257c329484d8bf6 0x25d61d8897492bf 0x189631284ab0c99 0x12ae25584b11141)))) (q (q (q (w 0x2f763d4871d06d5 0x23aa339c67313b1 0x174c49649d985e2 0x203c4f68840925b) (w 0x24b409488fc901f 0xcb425486510b92 0x1a9436a818697bf 0x30c0ff851917c3)) (q (w 0x12a453b86db0122 0xedc4bc451990ae 0x14cc00483d70f96 0x113c3e4839b0906) (w 0x10fc2498a6b166a 0x1f445f1c7c10f8a 0x1f3c30884690a32 0x19442e4884b0ca6))) (q (q (w 0x540d280a50952 0xdb438b88c90e26 0x1466094832d17be 0x172428c86f904e9) (w 0xcb4254892d0ca2 0x1466196812914de 0x1be623184031515 0x29be4118b3b1049)) (q (w 0x10fc5f18b35106d 0x14ec0d486c314de 0x5440a4861108d2 0x2cd42f381b68353) (w 0x5440d48835106f 0x19442e4884b0f7a 0x215c052832d0952 0x52438b88c90e26)))))) (q (q (q (q (q (w 0xdb438a88b904ea 0x172449681290a32 0x2f7c19684a90ca2 0x14661cc88228353) (w 0x11ac2a4872d0e89 0x11ac394873094df 0x27b43e04a8b8826 0x2f8c58587fe97c7)) (q (w 0x2c2e254832d0ca6 0x203c3408ba30f81 0x203e3078b0b0f7a 0x24e0488093020d) (w 0x1a8c0aa814b101d 0x42410286510c4e 0x12a419686530252 0x203e307846a820f))) (q (q (w 0x1ae4398841500e1 0x203c22d802f0d3e 0xfec27481070e7e 0x175c5548109040a) (w 0x4a4049873b002a 0x194c46986c50fa2 0xbe19684a91096 0x5540a585490a3d)) (q (w 0x1c63b886e50b06 0x41e0ad85450361 0x1412084c7690d92 0x424102c1510a8e) (w 0x72c2c081f903fe 0xf7420a804f00e2 0xfcc52189f30e62 0x13a43b487210d6a)))) (q (q (q (w 0x1a7c352835f0daa 0x24b43af8455018a 0x17542e488d30ca6 0x4a404986510c4e) (w 0x11ac00a832d0952 0x41a038c60f0e7e 0x72c2c081f9040a 0x52c5378032820f)) (q (w 0x41c372858302aa 0x1d1439486cb0e5a 0xf741ed846b0e82 0x13a41f98a8b0dc6) (w 0x1a6406280310056 0x172401780710e1a 0x234400a860f0baa 0x1b1442b81290126))) (q (q (w 0x1944313865311a6 0x148c3a8832d0952 0x1c5438b871b0eae 0xcb4094836d0e26) (w 0x4a447c81a917be 0x12a432885c9125a 0x54447c402b865a 0x13ec457402f9006)) (q (w 0x24e0c98b7080e3 0x20445da8835005e 0x2f8c017c8271076 0x181430185fb0c0e) (w 0x194c2b9802b0b8e 0xcb409484a9125a 0x5445b38830818b 0x14b2083c801104a))))) (q (q (q (q (w 0x4265b483b10542 0x6a641181510ff9 0x202a084c1090c31 0x6a408487fb02a2) (w 0x23e405281071612 0x181c01780c511fa 0x171c30286030bf6 0x194c49685730056)) (q (w 0xae09484a9065a 0xac017ca6d0f69 0x16fa015c129065a 0x29ca062c1ed03c6) (w 0x41e27c85750a62 0x1b3a0d4c6990d69 0x6120e5c15b0d4a 0xf3a0c2c6e50da6))) (q (q (w 0x122c3e341e386be 0x14721afc469040b 0xf6e46882930bba 0xf7622380d108c1) (w 0x221fdc15104f1 0x105646a81c700b2 0x116e0e3801d0381 0x11ae2fd85fd107d)) (q (w 0x9d413b80150395 0x19341f885a88397 0x1df43c588690af6 0xac448845058f26) (w 0x151e461866c8a8b 0xc941488897108d 0x96c58f82908a93 0x171e0be86c28b07)))) (q (q (q (w 0x1eaa2ebc61f10bd 0x239430846b58aea 0x6ca362c61f0d73 0x155445046cb9766) (w 0x1b8e33c86668dab 0xa9a386c17d0361 0x141a390c2a5160e 0x187c31c4729928a)) (q (w 0x143c5d0850c8e5b 0x10f621e86ee8e63 0x128c06381291571 0x21a4496828e8ddf) (w 0xa3e3cb878b1226 0xdaa39dc2650549 0x14c435a473f910a 0x5f451d88f68d6b))) (q (q (w 0x23443cb89130c06 0x1a7435f47418f16 0x13e0d4804e8d7f 0x1b920d4c5f10c21) (w 0xb223a2c1590d9a 0xa3c30885cb0b92 0x2d5a3afc49d0593 0x1bac3ba4769808e)) (q (w 0x1dd62bc88a08ee3 0x54458e875503e9 0x15343a982f905d2 0x187c31d41f58bee) (w 0xa4404881ca8ea7 0x60c12d85c704ee 0xbc436d890b0ed6 0x245c489861f0bee))))))))) (q (q (q (q (q (q (q (q (w 0x175c3d7885b0f6a 0x195c5614755864e 0x1e743d187a511a2 0xd944f447ab89f2) (w 0x1ddc3d9876b0b56 0x1d84468876510b6 0x1fee30f85750a9a 0x153e2a8854f1141)) (q (w 0x200e0a8854d1309 0x203e0a885f904e9 0x1daa3aac6030ea9 0x224c1b5482797ba) (w 0x9d242fc6030bae 0x15fc326488584ba 0x3343cf44a5894a 0x29723cfc44304da))) (q (q (w 0x7ec0d848938642 0x1b940bd869e8363 0x225e0be828c82f7 0x2122457c0d71285) (w 0x76445048498562 0x250e30f895c91ab 0x17bc2fd88731095 0x28ee37086d0928b)) (q (w 0x1e3442d85530c71 0xcac19086e89487 0x27a64c689e894db 0x2574537c5d50a39) (w 0x32434f4a8b8aea 0x2ae618f86e49553 0x1a6634c86bb0155 0x1aee0fd82030a39)))) (q (q (q (w 0xdac36181a704e9 0x2b0e38e8913122e 0x606580010d81 0x6ba065c6010351) (w 0x360a884f9001a 0x1ba2360c1311681 0x19ca583c6ed029a 0x84c0cf46738992)) (q (w 0x19aa585c1190082 0x18ea58fc35b0cf6 0x188c31d4b578ab2 0x2d5e1798b568c47) (w 0x1ee4248c4910fa1 0x69c4e14ba18f8e 0x2e8e21883c2834f 0x14b2130c2610dd1))) (q (q (w 0xb943114a9f953e 0x2ece0cd852a8c47 0x2f761a0834703a9 0x189c5104bdf854e) (w 0x2f962be86529443 0x2212024c0730091 0x176431c488585d2 0x26764ce851c97cf)) (q (w 0x14825f4c34b0cd1 0x3045004beb82fa 0x2fb615787c09403 0x2fbe3e3813b0f75) (w 0x16ba5f8c68f1369 0xc8c3744bf3845e 0x228419784b697eb 0x9141a244b7973e))))) (q (q (q (q (w 0x143a5cfc3850716 0x14525fbc1610aca 0xe225fcc1610aca 0x22625fdc3451132) (w 0x2ff61c583850682 0xc0c1878899119d 0x13e4283430397fa 0x2ff61788640919f)) (q (w 0x2ffe31e85d904e9 0x1efa284c4f90a11 0x71a433c32510ce 0xc144564c0184a6) (w 0x1eda456c3591186 0xc345fd4c03824a 0xc0633f8b9f0602 0xc3611e824703a9))) (q (q (w 0x15125cfc13b0fd9 0xd440ea4bfb82ca 0x2cc004435186ae 0x9d21abc7b9015a) (w 0x2e42602c2ed02aa 0x2e7c4044b9184ca 0x9445ce89aa973f 0x30262be864e980f)) (q (w 0x2206440897f00e1 0x1ace1a886b303a9 0x9ca605ca2d06d5 0x5cc0e04c0d86ce) (w 0x107c2d0417388b6 0x304619886e4981f 0xd82609c991070d 0x3056132892717be)))) (q (q (q (w 0x3002438c8710ed5 0x131c1eb4c0180b6 0x26362ba898c898f 0x24e260bc13d0701) (w 0x15f45f0491f923e 0x1b562a986d49273 0x257a60cc48f07ad 0xfcc2d54c1b881e)) (q (w 0x16643364c1d8b5e 0x277e4ef89e6983f 0x279e2b183950a29 0xefa605c32b1815) (w 0xff61e483cd07fa 0x270a610c5730a59 0x225400449c39632 0x68e10481a2912b))) (q (q (w 0x826475886b16bd 0x2032611c42b0b89 0xc02612c6090c1a 0xe940f143018282) (w 0x60c18b41e3874e 0x30a620c85ac984f 0x2bda5fac31f17e9 0x164c0384c2b865a)) (q (w 0x102420582d4985b 0x4444b342d58b2e 0x167c10a82170432 0x1a84390411185aa) (w 0x15cc03242d5854a 0x1c862c485c28d43 0xf5a617c0430a55 0x18ac4c8839516f6)))))) (q (q (q (q (q (w 0x269454785e10a1a 0x15043e449a58ac2 0x1ef42a187cc951f 0xe740b38b6c96f7) (w 0x23444348a8a9863 0x3e403189ac9867 0x30d602583c4935b 0x5ce15a818b02e5)) (q (w 0x1c822b5c3950ad5 0x16245944721883e 0x30de49682789653 0x21e2467c535119d) (w 0x299c0ea435586aa 0x22243cc5e10c5a 0x214458e4c398842 0x224106825490a3))) (q (q (w 0x2c243e5420d811a 0x2bda61dc5730aea 0x2c222e3c5c7053a 0x15dc3ba41118222) (w 0x1dd60a582748aef 0x9da61ec77d17e5 0x1c5443488b9125a 0x9da61fc36b0e26)) (q (w 0x1cfe12d83270e7e 0x2e42233c4cb08cd 0x14d45ea4b918562 0x1896302862497ab) (w 0x2b22131c60d04c5 0x17bc3964c418bf6 0x28063068a008e5b 0x15725b9c60716e5)))) (q (q (q (w 0x17bc5de455d83ba 0x8062fc8200977b 0x1ad2386c53b0e19 0x14c43fd46b58c06) (w 0x175e30185d68ff7 0xb6a5f5c60b17d5 0x180c25242db8bee 0x30162fc8c04894b)) (q (w 0x2ff256fc5f715bd 0xad41814bfd8bee 0x2eb62fb8bac8607 0x22b2147c607051d) (w 0x180c61948ad8562 0x21362f9884c9867 0x2a2a5ecc18117b1 0x14c44284a8b8c06))) (q (q (w 0x1eae29c87aa90a3 0x2eaa2e3c6070b8d 0x182c5ec4bab8c1a 0x1ed42ee891497b3) (w 0x24562ba8af714e6 0x29ce20f85910b85 0x131a621cb470fa5 0x26dc35944bd897a)) (q (w 0x14e40d644c786a2 0x16163b88584936f 0x30da3b8c0e90229 0x1b6436b88691172) (w 0x4bc3dc46d782a2 0x135c1ae8c1e986f 0x30e603b8c38983f 0x200261ac3a31869))))) (q (q (q (q (w 0x1ffe5db87ff0a66 0x20063de853b0f95 0x1f2a547ca8f0f79 0x2202622c7c90a66) (w 0x22e46064c47842e 0x30360d986d90dae 0x235a0c4c02d0311 0xf2c1e68487075a)) (q (w 0x235e29f895f081e 0x312637086d10311 0x1b5c38288d703fe 0x145c17082ed06ce) (w 0xd9e025822f0bf2 0x2fcc0c485511475 0xcac34d877d0e0a 0x312234dc6fb0642))) (q (q (w 0x1b5e17082ed03f6 0xbbc46bc4970f71 0x30fa624c8c71477 0x145c1b382730d36) (w 0x14fc11781510bf2 0x139c09787b9181a 0x21ec3e984a31892 0x14fc11781510bf2)) (q (w 0x1f1a1b3cad70f9a 0x1ef43e483671782 0x14321b3c7cf0f7e 0x139e1cc86130c8a) (w 0x139c3e7464589f6 0x1221b3c36709f6 0x66c1da80d300a2 0x139e15b86168093)))) (q (q (q (w 0x1f0434dcbc30f85 0xd9e23487cf06ce 0x812606c0770231 0x73419f420586ce) (w 0x82e10581d4839b 0xa7c1a8815f171d 0xcfe06980cd0012 0x1ba21b3cc4700e1)) (q (w 0x1f1a5c7c2e705ee 0x27b43e74c3f88d2 0x8143e0835f188f 0x312621983cc840b) (w 0x252a1fdc5f907f5 0x8ac39f494b8512 0xd7c3e74c4b85da 0x1b6a627c613189b))) (q (q (w 0x9da32ecb730cba 0x197438188b91476 0x15f462586e50da6 0x224432985c90c4e) (w 0xc9c251825b0a2e 0x2f2c3dc465d834a 0x19743da871d092e 0x1f343e183270f8e)) (q (w 0x153c61e86fa8cbb 0x1f244f983fb0a7e 0x30ec2bd8c4b0dd6 0x194c2e486270afa) (w 0xc9c12d889111a6 0x2f408887c88df7 0xdc45b983fb023a 0x1ed438e8913122e))))))) (q (q (q (q (q (q (w 0x8bc37787bb0df6 0x1a043e6865d0f7a 0x11443e18327189e 0x1efc12d860d0512) (w 0x122c3e384a30c96 0x31345e48205189a 0x81643d87d28223 0xf5a088cc4d0222)) (q (w 0x52c5d5439f873e 0x1f220a5c25b02a2 0x19760a481511676 0x12c3e4853f0365) (w 0x103c1e183cb0732 0x1c6c291875109d2 0x4bc1d683730e2e 0xf5c32e822f05de))) (q (q (w 0x120c24987bd0f72 0x122c3e389ed092e 0x1a143e18ad70f9a 0x32449c45238c26) (w 0x1c4c4348a770ca6 0xbbc09788e106da 0x125c3dc80a9014e 0xb0c12d8327034a)) (q (w 0x1a143e185230f82 0x2b5c3e686130c32 0x313424587c70946 0x1efc08885170fa6) (w 0x11a443d87ce8223 0x446088848b0f8e 0x286a039c0730111 0x1bac53145238192)))) (q (q (q (w 0x29c05486a48ddf 0x96c40746fb971e 0xe645c58b348e07 0x2a4100471b8ac2) (w 0x9cc12f8a348403 0x4e009815a9273 0x286e12882bb0705 0xc5a51ac0c70f75)) (q (w 0xe34285431782aa 0x298e25d8b2c8a17 0x16662cc834f165d 0x32596c0970175) (w 0x13d2006c6df02fa 0x8743904b2f898a 0x90e12181d49717 0x6cc0c4c1890359))) (q (q (w 0x1ee409687b6971f 0x2eae0be8c32825b 0x1cda5e5c2030399 0x24e60a8880f1272) (w 0x30ce216842107ad 0x1a62312c5750c49 0x3045544c3b802a 0x2aa60ba81c28183)) (q (w 0xf1a5c0c4211701 0x115c28d43c78732 0x4443e544578bb6 0x1f2c29b87cc8bb7) (w 0xf3401e83c2987b 0x313e06982ac9897 0x1b9435280c115b5 0x2bda352c31f17ea))))) (q (q (q (q (w 0x23444348a1f08a6 0x107c21583d688a7 0x314e0de83cc98a3 0x313a36ec3410db9) (w 0xac439d419b8336 0x24434c473b8326 0xbbc09788f88123 0x315618e82a4989f)) (q (w 0x189e31383310ca1 0x55c37082e104e9 0x17e40c38be10da2 0x280414880c9180a) (w 0x96c48989170d86 0x61e05c89ba82af 0x276a328c78f0c21 0xadc4b1478f8b12))) (q (q (w 0x26ee15b861892c7 0xf4421585a10189 0x129c27445a1839e 0x276e1cc8b00894f) (w 0x2b7a0bdc17702f5 0x169456f4be18a96 0x245c43487a90c9e 0x96c13b873f0dea)) (q (w 0x1696303861f0bee 0x16aa2bbc5771339 0x270a39fc54d0a7e 0x267630383370302) (w 0x27943ac89b113a9 0x26c615a88c08eb3 0x29224e1c4bb17d1 0x230418749d58eae)))) (q (q (q (w 0x20aa460c2b506ea 0x2adc00449e58bf6 0xeac56283dd1493 0x36a20ec4bf083a) (w 0x172c5f340db8006 0x18fc2e48640897f 0x118c23c84dc8b97 0xedc293447988ca)) (q (w 0x344004463f8b26 0x15340e54ac581b2 0x198c2cf41cb8aaa 0x1d8c0d385068cc7) (w 0x24fc3d787b10eae 0x17d427c89430aea 0xbe43ba41a78a9a 0x17ae2f58a848eeb))) (q (q (w 0x111c13680d10145 0xc9c30f8826927f 0x195c4a98610904f 0x2cda4a9c5f11192) (w 0x293c31d87570b9a 0x254e4a987a30be2 0x157e375876d0abd 0x1c4a4fac41313e9)) (q (w 0xbbc0154a7d94fa 0x231e17788c697cf 0x264262bc2f10055 0x188436a4c5984d6) (w 0x6fa36aca2b0c7a 0x8bc42f4c5b82be 0x317604b80dc90bf 0x5242ec8be10a29)))))) (q (q (q (q (q (w 0x2f86178827304ee 0x317e1d4871f0dc9 0x193a630c2f106d5 0x17bc30f85fb10e6) (w 0x140e28185ca98c7 0x69a632c3f51141 0xcc452e41a78a6a 0x2b4e2ba8ad298cf)) (q (w 0x27e628e89f90a35 0x16aa634c3390b8d 0x14c42ba861f10e2 0x15344a948718a9a) (w 0x131e06b84c692a7 0x14dc635c57518c5 0x149c10a859e98db 0x14e45d54c6f8a56))) (q (q (w 0x1d943da8a8a9757 0x1192383c7071226 0x22cc1c24a8b817a 0x3fa459c66b0712) (w 0x8c42d74c7180d2 0x9942f64c738832 0x31de09288c498eb 0xb440e7834f0631)) (q (w 0xd3e1f3831a8633 0x10c16e43e78786 0x31e613282af139a 0x27ea039c05100e5) (w 0x203a43bc5cb10ee 0x24de45c885b126e 0x2ffa49ec1311279 0x18f25ffc8b910b6)))) (q (q (q (w 0xedc3c74c7b8baa 0x5f427c872898fb 0xa560be829498ff 0x25f2640c3991671) (w 0x320459a4c83847e 0x26de11789b69903 0x23e2642c4cd1711 0x318247cc5f705e2)) (q (w 0x17643b54c87845e 0x1d6c48b87a504ea 0x17dc2a68b1d0eba 0x94011844e8eb7) (w 0x1a543094025887e 0x2f7c13581d48ebb 0x1e96244831a8ed7 0x2c76293840908bd))) (q (q (w 0x2f7e202840908c9 0x25ca559cc2f1565 0x11c41eb4973876e 0x25c04f80fe985f) (w 0x2aee2218aba9913 0x322e17a812b06e5 0x2f8225cc4b91711 0x1e5c3c6891710b6)) (q (w 0xbd42fb8a8c97c3 0x2d060928b40951b 0x21da523c67b148d 0x15a46114c8d8f5a) (w 0xf441ea849a8ad3 0x10e61ff8438991f 0x1ad2648c4831545 0x175a438c871135e))))) (q (q (q (q (w 0xb7c18e863b10d6 0x21c410e838b0712 0xe2e30f85f50a9a 0x21c63d68af31689) (w 0x137a10cc2190101 0x23ea4d7c6031632 0x25b433348fb865a 0x1fee3fd8a1e92db)) (q (w 0x26ba58cc327020d 0x244c0be86071432 0x118a26fc4df0ece 0x23cc26687679546) (w 0x26be06b843f0926 0x180c193817d1229 0x29dc38949158a72 0x2b1c06a8aae9433))) (q (q (w 0x2b1e00180ba955f 0x247648987631239 0x2b2a649c49d14ed 0x26a40324c958f56) (w 0x316662c83829353 0x1ec2577c2c115dd 0x181c32787b5123a 0x325e1c6894e923b)) (q (w 0x320c4664c99814a 0x10ac57548cd9316 0x14962e685249317 0x2bae1cf85631601) (w 0x862641c6510e59 0x1eb43cd42198816 0x12a43a647ad8bde 0x2a6e1938a9a8e9b)))) (q (q (q (w 0x2cd41cc85e70635 0x225e19288969937 0x15d4468886913d1 0x17bc2fd86c493d3) (w 0x21ce4398af68d8b 0x194a019c03315b5 0xf0a56dc4a9065a 0x327624983991546)) (q (w 0x14aa64fc3a30a35 0x167c1d884fb042a 0x218454d459b8b36 0x328606b8b6890c3) (w 0x2e4a09cc4330271 0x1344338443387a2 0x4cc263458d8b1a 0x19c61de8462898f))) (q (q (w 0xaa25c9c3270f31 0xf1a651c26d01a2 0x1de21e3c053075e 0x12a44a249d593aa) (w 0x23cc04b8008994b 0x1c5634ca796a6 0x3ae07589fc958f 0x2a8a3a9c5ef0ea5)) (q (w 0x1b024fec495090a 0x216c5274ca9864e 0x85c2cf4a4f8eae 0x14c44ea85aa8b3f) (w 0x2b145b449d58aea 0x1c2c50f4cab8736 0x17941524c2b9856 0xcc0e545e58cda)))))))) (q (q (q (q (q (q (q (w 0x234431e86410baa 0x29c489891710b6 0x1e243cb878d0f16 0x18042f785370c22) (w 0x82a0e5c2fb04b6 0x6fc105c2d103ca 0x242c2ec877485a3 0x216c3cb89170bee)) (q (w 0x10b403946418f1a 0x10b642289e480e7 0xe3a422c5f51559 0xed45d940118022) (w 0x112622488ee93cb 0x99414082a10d4d 0x260c10b82ac8d4f 0x251c1eb48ef8332))) (q (q (w 0x14ac294840512fe 0x110c2f689050c66 0x7440e984fb04ca 0x260c05886a69307) (w 0x110c2f682d905a6 0xa12169c26509f6 0x5ac28781ef0162 0x99427d819903aa)) (q (w 0x15942cf42d985a6 0x75413e86610a1e 0x23bc15682a90bda 0xb4c1328097013a) (w 0xb64294852b080a 0x7bc142409d89f6 0xf5a0f7c16b0a1e 0x17b423a856b0c56)))) (q (q (q (w 0x7545e688ef0142 0x14a4202809d03de 0x13ec16982d90a56 0x24c4004409d84ca) (w 0x2794050c00902da 0x2eca04ec09d09f6 0x111439e416d877a 0x9e059802683df)) (q (w 0x2812059c63112d5 0xb4e5ee892102d6 0xd8216cc0d91365 0xd8613289270f22) (w 0x2b1a222c39f0a19 0x14ae220844f090a 0x15ae4bf81d30c69 0x1c222cfc6770c29))) (q (q (w 0x2f3a31ac2f10bde 0x1eba330c78d10b6 0x1f1c251884b17fe 0x1a262fb86050d12) (w 0x322a353c8f50c31 0x10ac1e6422d845a 0x216c47547098726 0x17545a1866c8e7b)) (q (w 0x77431d47918c3a 0x2b220eec2f306d6 0xf5a31dcb050406 0x183c21648ef8912) (w 0x166633f8598885b 0x26c2331c2170cc5 0x18bc4e1496b868e 0x189e30386269307))))) (q (q (q (q (w 0xb4a4d8c60718cd 0x1a1c4d242d3868e 0x148e3068522934b 0x1dd222bc5d108ad) (w 0xedc58e45d18bee 0x2ce2f080b28eeb 0x1d620b9c1cf02e5 0x17dc5ff47598d1e)) (q (w 0x270e30189e89367 0x24da4f4cc430f9d 0x14d463f49378bea 0xce3058032940b) (w 0x26b2006c5350019 0x22e449c411f823e 0x55e30681569273 0x291a352c6090d49))) (q (q (w 0x18bc53149ad8862 0x2de41eb4a638cf6 0x273c5234b1d8fa6 0x1d4c0ef86ac948f) (w 0x1e5c48b85ef05f2 0x26e25a1c78d10b6 0x28645e249b9839e 0xabc5ee82a49433)) (q (w 0x28f651e81ac9767 0xf5c18d83bb0f1d 0x2aec1f684410012 0x1ca18dc4fb089e) (w 0xfc4620407380d6 0x2fdc0ea43bb87e6 0x14821f8c5e904d6 0x23f21f9c1fb0406)))) (q (q (q (w 0x2cbc1eb4bc584b6 0x2cbe23f84890852 0x1efa26fc57509bd 0xe844a74ad595aa) (w 0x244c4688854979b 0x2eea42ac7970f16 0x59c0e44bbb80b2 0x1a9656c86a4979f)) (q (w 0x7944b6898f04ad 0x95e1a58389070a 0x25b633a85871351 0x17cc35686fb1135) (w 0x26a613282a8931f 0xf2a431c33910c5 0x65c10d4ad9875e 0x14cc27c8b26832f))) (q (q (w 0x52457d4b278be2 0x1534140828305be 0x2f7444c8c5a95f7 0x128c31d4bf78682) (w 0x2ffe1198c8a8c77 0x310e3c6885b1599 0x147253ac3b514e9 0x27ca2bcc57902f2)) (q (w 0x90a422c54d108a 0x1641cb4243849a 0x1ed438e8ca8849b 0x27ce00d894e872f) (w 0x2bb62f38aed1671 0x2e0a1cbc39716bd 0x24143364c5b864e 0x19fc4c14c678b3a)))))) (q (q (q (q (q (w 0x304e3438c1298ff 0xfc64b583f1054d 0x95a4b5c059179d 0x95e33f8301119a) (w 0x14ec3a08a870519 0x1e5c489832702fa 0x244c36f8a3c8603 0x24843df474182ee)) (q (w 0x170c2c48824919b 0xfd428d4a3d8a66 0x291e2188a4687eb 0x782543c431180d) (w 0xc2c3df406180c2 0x11fc21183d683c3 0x2c7a185c48909ea 0x30c34c44238b0e))) (q (q (w 0x2c7e5538015017e 0x2ac50083231571 0x56c36786cd0d7a 0x1c2c50440ab802a) (w 0x1b3e33880088d7b 0x1efa4c6c98d12b9 0x317c50447878f0e 0x2f3e05780089573)) (q (w 0x2d44364c07816a 0x1bfe37f863890db 0x16f42e28217181d 0x2be43e6421786ee) (w 0x12245e883d686ef 0x23ca2dec43f08fe 0x21b40044bd1819e 0x303e21f888f17a2)))) (q (q (q (w 0x16040c08bd9040d 0x309a0fec33703fa 0x1804432829303f6 0x132c5c4420784b6) (w 0x2f661d783c29713 0x1efa1f3c4fb07cd 0xabc3df47a18f42 0x97e12f843c984f)) (q (w 0x11e023803b0789 0x15c221ec0450789 0x2c5c4b5824d1776 0x1a3c24582b504a2) (w 0x316416a424d8862 0x1946328875285ab 0x1ee25ddc3ed0ae1 0xbec3284c5985f6))) (q (q (w 0x92c2b44c5f8be6 0x2e8e1d68ba28497 0x170c1bd837f1629 0x101427a813b12d2) (w 0xc218868f15d2 0xe6c5708ba3049a 0x13d2126c431156e 0x1224126437b88e2)) (q (w 0xf5a126c7cd0b7a 0x1a3c1a589831662 0xec01c82aa86ff 0x240c2c487fe9307) (w 0x187c2f786b8962b 0x2a3c1d6878e9953 0x145c16a478f9002 0x1efc62082af0dde))))) (q (q (q (q (w 0xb7c17e82fb10d2 0xc7419d82cb0f16 0x1e3c4a286111952 0x1f443dc84b30bde) (w 0x1a3c24584e317de 0x1e3e1f785ff091a 0xe141578c590f7d 0x1e3442d863d05be)) (q (w 0x17bc4a28611063a 0x2df458a4ca98c3e 0x2c5465487d0962b 0x1e3c27a849d0806) (w 0x10c4347848b0fa6 0x1f223c7c5ff091a 0x1f2c1c68399164e 0x2c5c3908b9d0a96))) (q (q (w 0xf5c3c782511356 0xdfc2ff84310d1e 0x15c60e7857086ff 0x65a1bfc47f06fd) (w 0x24841be859100f6 0x2744488800906ea 0x1efc0a482af17e2 0x1ee3fe8bd50a12)) (q (w 0x232430888db1629 0x1efc17d863d0f46 0xc2c4da84090806 0x12343ee84310d1e) (w 0x20ac30f842d0bde 0x2e720cbc48b1052 0x26ac3908a3d0a32 0xc2e218868f04a2)))) (q (q (q (w 0x2c5429d83ad1049 0x10c4347830b0ffa 0x1743a589028617 0xdd621883af080a) (w 0x208c54c807b1049 0xe341cc805d0076 0x122c1ba83c30796 0x320a01dc4310d1e)) (q (w 0xec1288b170a96 0xc2c308878d0eae 0x122c41485ef0d1e 0x65c0a1882b085a) (w 0xec1a58b308077 0x1a3c1bf847f07ae 0xf5a01dc24d0f9a 0xec20e8ac50972))) (q (q (w 0x28e43df403b849a 0xee244803a80f7 0x22820cbc2b51151 0x3052126c3330676) (w 0x29ac00488a701a2 0x11a43e2843f1556 0x1f1c32587bf055e 0x273c589430b8076)) (q (w 0x170a199c3831436 0x27340868147086a 0xabc33e89891472 0x85417f89910612) (w 0x1f4a086c7d31242 0x994157810d05ba 0x31e419982dc821b 0x4343e9834b0cfa))))))) (q (q (q (q (q (q (w 0xabc01d87cd0616 0x51a086c7bf04ca 0xd244ca85c5086a 0x159c24b83411322) (w 0x1f1210ac68717ba 0xd7c10a829f0ece 0x178c1a089910ad2 0x2f742b386490c56)) (q (w 0xc3c3e6803b0d0e 0x5444674215868e 0x1702157c7bd0f92 0x102431686431322) (w 0xeac14d845f0bda 0x10fc509841f167e 0x269427e82d50d0e 0x1f343438215032e))) (q (q (w 0xb561af87c48537 0xb5216ec35f1041 0x27c076429b8536 0x11dc5b48497135e) (w 0x9c408886dd0f8a 0x3b454881d481db 0x92c1eb40ed8d0e 0x178431588791652)) (q (w 0x1a1c086829b01da 0x10d403f40ed8f9a 0x170c156810b007e 0x66439085e90436) (w 0x6a203fca670b16 0x1f243e582af1482 0x42e3ff846b0be6 0x1644509421b821a)))) (q (q (q (w 0x10d410d854b0b82 0x8540cb824100fe 0x51a03fc7cd0d0e 0x1fc16a89af092e) (w 0x3b40e98c130076 0x1fe3e689a5042a 0x66408888f10a59 0x42c076c2710b16)) (q (w 0x5fc0d6410b861e 0xf7c12e89390aba 0x1b7c48b8737101e 0x5440d487970f1a) (w 0x11ac3de87c90f96 0x18dc076810b0ffe 0x1fc18781f305be 0x2842076c10d0f9a))) (q (q (w 0x1a1c076898b14e6 0x1f3403f830f0482 0x116c596871a81db 0xc0c460818b02e6) (w 0xc3c12080ed056a 0x434138807f0622 0xcf203fc7cd0d0e 0x6da076c6e10e1e)) (q (w 0x43627d810b82c2 0x2d2413e831b1601 0x186427d8b3b0732 0xef4559867082e7) (w 0x184c2d88b5c82ff 0x27920cbc4fb00ca 0xfb4580419989f6 0x6de27d856d0742))))) (q (q (q (q (w 0x196437b81990012 0x184c34a84fb00ca 0x65e1b184e3032e 0x65a0ccc56f0e61) (w 0x2c820cbc7c10c8a 0x5b4528826d088e 0x133c3b841d389f6 0x26ec0cb87c283e7)) (q (w 0x940b741978f82 0x2745808b6d03da 0x8541d08ac4842b 0x7bc25c86948437) (w 0x184c30c8299073e 0x14a410d82151376 0x13ec29383b715ba 0x27dc32c897e83df))) (q (q (w 0x143c39881d3039e 0x74e309809d09f6 0x66463781cf12fd 0xfac3e38683168e) (w 0x7bc3098bdf03a6 0x27427d82150436 0x5ba0ccc7c1032e 0x73e58081ed036e)) (q (w 0x20820e9cb6d013a 0x74a0f7c1110d06 0x27430981ef0732 0x6663e081970332) (w 0x74e31984731641 0x9d412c844b0bd9 0x11d4286850f0292 0x1ea448b81d10aca)))) (q (q (q (w 0xbc42fb882f11d6 0xeb41eb41ef8fa2 0x16c4135852703a6 0x7bc39881d50ac6) (w 0x2b5c3098b4d102e 0x26ec0cc8bbf14ce 0x1f0404e87bf09f6 0x65e3e089ed032e)) (q (w 0x6660f281e90381 0x19c20e9c1511309 0x9c435341e581aa 0x185c34687c283d3) (w 0x85615b87c283df 0x2c8c3de41ef83de 0x1f040f487bf03de 0xbcc37541ef97c6))) (q (q (w 0x65c0f787c88437 0x9060a0825683df 0x95e3f08b230fb5 0x7bc14ccbc10fa1) (w 0xd644cb41ef8f9a 0xabe49b87ae8537 0x1f4216acac50d9d 0x8543e28b230222)) (q (w 0x2f8c3de42ff8f92 0x1f340cb82ff0607 0xbfe3e082b30f7e 0xdc438286d70365) (w 0x54438a86d913f6 0x235a185c22f0a7e 0x2a446b430f814e 0x2c8c51d87d08637)))))) (q (q (q (q (q (w 0x326439b83338f92 0x1efc17f85170616 0x65c3e4853f0566 0x1f043de87cd042a) (w 0xc3c34c430b97c6 0x1f2459187d10636 0x2f8c3de87cd032e 0xc2c09782b30f7e)) (q (w 0x6ca185c7c1042a 0x1cdc36c8705005a 0x1f2429f81510666 0x29464b830b045e) (w 0x2f8c3de87cd032e 0x85415987bf05fe 0x231c3dc402d8f82 0x1f440168497186e))) (q (q (w 0x1ef43e482151646 0x1efc3e68be3032e 0xb630c87c10566 0x17d43ab885b0d5d) (w 0x3bc07f42ff8a9a 0xc3e2f388868617 0xb60f7802d0f8d 0x32ac08485b31619)) (q (w 0xf5a084c02d0c26 0x1f1a0f7c48f0902 0xcce016831b969a 0x16fa02ac0550385) (w 0xbc4157433d8ae2 0x1f243e2821514f2 0xedc29642af8f7a 0x2ca445b43758b12)))) (q (q (q (w 0x18621bec86d0bce 0xe7e3e0837f842a 0x1f14084c1090f81 0x1e7c1be8008877b) (w 0x2e9c3db87b90092 0x245c38a87a9127a 0x186415c87bd1172 0x1f4462b87bb05e2)) (q (w 0x1efc1cf86130d02 0x1f04016833303d2 0x179c35082ae8093 0x4241998197089e) (w 0xbc40248273014a 0xe7c30986810fa2 0x186415c87bd0cba 0x7a43df87c1005a))) (q (q (w 0x28c23b8a5e8213 0x2422180cd0f3e 0x9640cd81090736 0x124139880f014a) (w 0xbc434487bb063a 0x1f243de865d18ae 0x186415c83bd0fa2 0x138c0cb81e90f7e)) (q (w 0x184c34087c10666 0x19d43e9839f005a 0x1cfa016c02d0c26 0x1440044049845e) (w 0x216c48f405780ae 0x28e2a685f50eae 0x164c26b8b590cd9 0x65e1788b608213))))) (q (q (q (q (w 0x2aa0cdca9d0f99 0x8ac1b4822502ae 0xc7408440ab9226 0x121424a8c6107ae) (w 0x145c0978c370156 0x219c3dd8275034a 0x9c4489819b0e3a 0x96c2fb891704ee)) (q (w 0xb457787c305e2 0x16c55482928157 0x8cc37287b70182 0xdcc191831f043a) (w 0x1f2460280ab06da 0x1c740cd860d1676 0x9d400a81491226 0x96c2fb891704ee))) (q (q (w 0xb457787c305e2 0x276c3e440ab8fa6 0x1f4c0cd854b0a9a 0x1efc05587a917fa) (w 0x192c57787c3125e 0x30610487d28157 0xbc42fb802d0336 0x183c44482bf0f7e)) (q (w 0xdd445b4109834a 0x136447681750f72 0x2a743e9861f064e 0xb42fb81090f8a) (w 0x1efc0d2860f1112 0x1f42084c5a3057e 0x426084815795ae 0x23f400a80a70d7d)))) (q (q (q (w 0x172444841e9989e 0x21a447981e9093a 0x2a9c38980bd0062 0x1ee461b8b8311c2) (w 0x1f1412d802b092e 0x28ec01683270c0e 0x1efc088887b0fa6 0x7a626a8aae8063)) (q (w 0x9ce21f88531201 0x152452f80bd1711 0x23b447e85cd014a 0x17dc271825b064a) (w 0x4bc078843f05e2 0x1edc10e8054855f 0x1ea438e8bff06e6 0x25443e4854d17fa))) (q (q (w 0x7a422f8c31004a 0x4bc15787bb09aa 0x184c34a864b04e6 0x138c01687c5087e) (w 0xb0401887d105e2 0xafc3df81090f9a 0x1560d2860f1112 0x1f4402a80ab0eb9)) (q (w 0xb0427181090062 0xafc0d2860f1112 0x14a42b98a9a8063 0x196c3ce817510d2) (w 0x2dca02ac61f11d6 0x13dc489878308b2 0x15443887a90f3a 0x17dc12d848d11d6)))))))))) (q (q (q (q (q (w 0x1efc178861f0c0e 0x25cc5428ae080ab 0x29402a87c5087e 0x1f4c17883270b4a) (w 0x1a0c33b87cd0fa2 0xc43e38b4d0c26 0x183c44482bf0f7e 0xc630c81a5005a)) (q (w 0x2f4329829d16e5 0xc9c22f8463093a 0x2f40ba8aa080ab 0x2b32055cb730db6) (w 0x2d2c3e3410992de 0x1f4c17a882683d3 0x1f242468b470f72 0x2d343e6822f005a))) (q (q (w 0xb0a139c0310f7a 0x1f44139861902e6 0x1f0c01682891782 0xc8c2c242738062) (w 0x9cc3e342af864e 0x96c56141e983d2 0x17dc1788607178e 0x195c285894e84e7)) (q (w 0x2b3437f87a3014a 0x5442a685f50c3e 0xc7e5e487c28573 0x2ddc3e4853f0571) (w 0xc43de802d0512 0x1f4c1bb831f0fa2 0xaf43df86130cf2 0x141a15cc7c30c32)))) (q (q (q (w 0x15cc03284f70212 0x15340e987af14f2 0x2cea032c5f70a7e 0x1943e48399039e) (w 0x1efc32e82b90f8a 0x19e43e98619057a 0x168c18f87d10c26 0xc43de87c306ee)) (q (w 0xd8c4a6406583d2 0xc4032802d0512 0x4240b987be8213 0x138c3ae41098c6e) (w 0x18dc032836303d2 0xa140a48728839f 0x14b42f484f702ea 0xae61d68b2b0b26))) (q (q (w 0xc144b08c1f0235 0x2cac15c85e105be 0x2dc24a848507ae 0x15342fa853f045e) (w 0x7a40e78b230f7e 0x1ef403287c90b46 0xbd44b041cf8062 0x73c3dc8c370573)) (q (w 0x19401887bd0f92 0x140c17f41cf83d2 0xc7e42d854d149e 0x2d7a084c109039d) (w 0x2a743e9861f0efe 0x1f14016806503d2 0x73e2fa81090f9a 0x162454c81b90b7d))))) (q (q (q (q (w 0x10d424a8a7507ae 0xb414484850c32 0x1ee41cb87b70f9a 0x1ef4193861f11da) (w 0xc40f480650a96 0x2a743e94333805a 0x17d40e7833306d3 0x73e08487cd0f8a)) (q (w 0x5ca199caeb07ad 0xc9c13987bf0c6e 0x1f2427d8bbf0fa6 0x1ef408487cd039e) (w 0x4260328031005a 0x1f4a0b9c9a71389 0xb418e832712da 0x1a520e7c06503d2))) (q (q (w 0xec430985e7140e 0xc4016828916aa 0x1941b181e909c6 0xdf63dd81090c6e) (w 0xb41b180311295 0x21145f9439780ca 0x221dec54d0a7e 0x6dc0bf86e704d2)) (q (w 0x1f2427d8b090c26 0x248c3e986eb077a 0x1df45d28859147e 0x5dc42b886910b6) (w 0x250438987150e32 0x1ef4117843f06e2 0x42431b80310512 0x194094802d064a)))) (q (q (q (w 0x5fe1be839703d2 0xb4144830f16a9 0xc40bf81b7817a 0xa320bfc7cd0212) (w 0x2d5c3778177036e 0x181c30f864f14b6 0x73c2d1802d0a2e 0x21a442b80310f7a)) (q (w 0x1c5442d8a3f0e26 0x4240bf80650bea 0xcf44d041b783d2 0x109c59f87690372) (w 0x12141eb858906ea 0x1ee43db80b7150a 0x187c0db88ed0d82 0x2a7430c843f0fa6))) (q (q (w 0xb401882890f7a 0x42403281e90c6e 0x17d427f817f039e 0x1efc13987bc836f) (w 0x1940bf81cf036e 0x5fa0dbc02d0062 0x6dc3e941b9953a 0x89c19941b78372)) (q (w 0x2bf42c581d504ce 0x13ec5848c7d0f7e 0xc43de87c904e6 0x42403281e9005a) (w 0xda40db817f039e 0x10982fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509978373943148108789027979674042372),(6,1072164277162103378765041541161),(8,178125984538633),(9,10773348923201055662093),(18,14429757573),(19,59244043621148172366184581),(21,4685909879624235917343),(22,16711999542),(23,1724914395572043808),(24,16711999657),(25,886458763716739102561779728391),(29,1013416031312355440),(35,114362363994247),(36,111225787599531549271793705),(39,81073589989720068),(42,532377692803725957057456037941),(43,9799082121),(48,1032474635974962230622274428945),(50,16711999552),(54,7600621575395523051556),(56,1071983720276615337),(57,7563885733583007129735),(61,9408924967160811806772),(63,9372085506265330950256),(69,72845418376549429549342860),(72,126113435359428612),(73,1071983719337091241),(77,8191210137328704143390),(78,127008962437301),(80,1031448571629682822),(81,15385147569556574478404),(85,6288118972533483657456815167692853),(89,9408970008105223291046),(96,628911323168917658908053962807),(98,1085498366040055973),(101,1693419987324936247),(109,819742003734659205),(112,23576857594774246954082331),(115,9408654724793481027741),(117,8080642276071874658451),(118,19345137664825822487609374),(119,102265185853586),(123,1679388),(131,38387564200851427920691238),(132,16711999613),(133,125909249401001),(134,127008962355369),(136,139103724535895),(137,8191075032088595030158),(141,86867928686625),(143,703173518581394952883991117841),(150,85771571437601),(156,1153061707440185489),(165,51509349549918677013035279974718914564),(171,16712081532),(182,1040455773166428295),(185,127008761315463),(189,17531453724441157293981700),(194,17531416839961858464342022),(195,1031425481885761669),(196,49187399129987718660769329979488239625),(199,10921215642752396894246),(203,11363757335096324431892),(204,851281496253997222),(205,17114800240),(209,1035927981732978822),(211,314474553264290111771061764137),(212,1693419988264484965),(213,11806488217657465503775),(216,89464347858003058472853512),(229,309521583996816472917420605469),(230,38083487868852574695555102),(233,126035128867289459990110249),(238,940931148534693700615275003949),(240,139101174472756),(241,31133160660864922755940356),(242,1040449725516734599),(243,1153054011731607725),(244,16711999584),(245,125355601207437),(247,15101182109),(249,77077101530108795473338518),(250,37783101291044110716018729),(254,70622499146272975151635090492348579887),(256,11363649242107862032389),(258,16980582526),(259,51510039263260711473697133034555457540),(260,314474553190431069083676409911),(261,12819341489),(262,4868293345967529398097962876371080),(266,136901614297152),(267,633902075796053849197799530681),(268,131402243891334),(269,15089999637986056552494),(278,11806479192864413949969),(288,77077876451004021852266653),(289,132503634845841),(293,1153054009516892333),(294,38386715538020300621185055),(299,564558692109422070631152033820),(303,1032478869355459468289835966483),(304,1819484489450373164),(305,1396163716931960851),(311,1148557009912447198),(317,14130714927699797540944),(326,1396149973036613654),(327,13909417040410885677094),(330,93696104915636158239940630),(331,2576175538829575279709225532833823),(332,16711950460),(333,9408879910273146044591),(334,3137847),(343,274853519207739438184538759212),(348,37783101282017119312281629),(356,314473344338429959794820833318),(359,130870721258093759498174490),(360,57733181584613656612864136),(361,1031430430359216309),(362,8523364151434700537988),(363,1157563659545428159),(364,8523364137141049639047),(365,14020088513050473570349),(366,1139533865389334624),(383,126035128889807458127020068),(384,7647018130938571280943393435738153),(385,16710549544),(386,103915996954781),(389,465521675725584822268471689356),(390,132503634845865),(395,250081419315593285390900969476),(396,9408974489714014150812),(397,16712081504),(399,15385147569556574478396),(415,69822513563232643100893320),(417,106115691282591),(418,140200686117036),(422,108203214782563847118823494),(423,9298240002969432629444),(424,105015642783903),(426,140200551743647),(427,99515802632220),(431,16979533911),(432,7084378487253365866644),(435,76775645023141754001875113),(436,16712081534),(439,309519165702284252952962400288),(443,16711688304),(445,1153045214363517088),(447,16711606336),(453,5192774759006483017719016221106277),(463,16710631478),(476,999917328669073543),(477,14093884498194371059791),(483,1031438677770051719),(487,224306412503116),(493,8377402724799867251619418779992086),(494,122060220588179),(496,15385070990219155111948),(497,13758939272),(499,9298240004069145493700),(504,596756317060025227570069184662),(505,108203214755541697383882799),(506,886400735498763035597200941135),(507,13208332683068297371689),(509,11363649242107862130708),(510,1035945575193837702),(522,8523224521153615020178),(529,77077913371531361771774111),(532,15101280465),(537,1144037465621373086),(540,8855446084306689687696),(542,936856484767137927),(546,1062975421309206734),(548,124259512238227),(553,124826276857168574034927678),(555,108202919607636519708975187),(563,1148538315932745878),(567,15827855906080488570906),(572,76775054655261157344133270),(573,1157563659545469103),(574,14429888671),(584,15100780668),(591,1824027674583752780),(594,14093884496543895789647),(595,12986944721041146249247),(597,38386900045993434027507756),(603,1947346557761733558664032065798188),(606,123710025072799),(607,208915598770227),(611,67103315912816914783772817),(621,1144037465621446814),(623,38387564200851425773150249),(627,140754200043703),(642,933445177517486532621052477519),(644,107598678058758090038738980),(649,940903648091924295048869347388),(655,59488916131983744046680402108340305926),(657,11437373169107428777991),(658,1878069772077137980),(661,120409678053511),(674,846777347407683748),(675,9408965508355497320620),(679,34156176249234388490338350),(687,37480722248663321169739820),(692,1153054009516753069),(693,76776087835077566113988807),(699,32702415033070578003113040758655086730851008004100),(700,886400735609443500039457857577),(705,299617157098853691636656283670),(706,38085258954455229361668140),(710,1148557009375387855),(716,1148541613930717359),(717,9372026984762030350542),(719,1148554809278128309),(720,9372031483412244439205),(734,1843415),(739,314470925933343354736255344681),(741,208915598770236),(744,11363757328498919055401),(747,14093884498193834369086),(749,139100301344855),(751,127243944051482240049889330),(754,77077802650515278864507046),(757,13758783636),(778,140754199961781),(785,14020088509751603241019),(786,14093884491596093415511),(787,1720444882952609847),(794,11400659863432776392757),(797,115457101809206639528173615),(799,1148544913740849359),(800,113945870693639722681868329),(802,139104932913381),(808,314474553374993101358751350844),(809,1720444884026638398),(810,1445725306757038142),(811,3449189),(813,314474553190286939051522408486),(814,126997150113829),(816,13909417057457275412533),(817,1080995317175402687),(825,1148557008301383839),(845,139104932520000),(846,216055242866692),(847,218254266122244),(849,213858904293420),(850,51509674140275880401838574466934915076),(851,16710549556),(852,131951059410985),(853,15385147571202888736788),(854,11363716799950899028004),(856,11843318661460032880688),(857,549700692219197856098387468438),(858,38388006967746293205024816),(859,828762948898160788),(860,37783433413511580723511356),(861,108203214755541699262930991),(862,115758484614792717451845673),(865,11437512784544503603238),(866,572025880273813564),(867,3547423),(869,299617157098853683939135225864),(870,3252517),(873,3252519),(874,7707625169460474330088829058662429),(877,11437553318590417379366),(879,3547433),(880,216057927548972),(881,9408965514403885097150),(882,217707194990636),(884,222105241501740),(885,224854020571180),(886,222657145061452),(887,33854018585804027250196524),(891,137454121574547),(892,76775054691294902970728598),(893,2250741493063529701382),(894,1927609364018274324),(896,89464348029142593159110694),(897,11363649245956488470569),(899,93998668456996079970009126),(900,16174915720),(901,3137895),(902,89464975227449398050234376),(904,9408924972110560551080),(909,139104396026004),(910,3547457),(911,3252551),(912,1153054011261837488),(913,3318085),(917,3318087),(918,1711437685778751596),(919,38388006967746293204910118),(921,38388006967746293205008422),(922,299617157098853693286259228704),(925,1040435979809628329),(926,1878070871991418940),(928,1072091741169988442425332670500),(929,314473344264642967556124311583),(930,17531343052985563626119172),(931,1134992872366907445),(932,117659958976631),(933,132506520920200),(934,38388006895676051696123935),(936,3514721),(937,14020097521899533074492),(938,38388006967746290789048373),(939,3416421),(940,72846082535910472374550687),(941,37783101291044111051563044),(942,9372081033455855206592),(943,552159645380695914853813379110),(945,3449191),(946,3481959),(949,7121271975400315388054),(951,38388007003766291043885087),(953,140202833862860),(954,1040455773166649551),(957,12806838612010885612508980955986943638000853054752421562335264),(958,3481969),(961,124826092412252981700476978),(962,38388006967745192753815583),(963,77078282130749906077515828),(964,4464580473187998277652),(968,7261734054629726861080875672330310),(972,299617157098853693286393544736),(973,299616552193046385068060434461),(976,100616656429108),(978,9298240002969432760516),(981,7727890247903576009709022910128169),(982,3651220003732954158389372244975645),(1003,138553766912117),(1021,38388006967746293205090369),(1024,126455112474729),(1025,126035128889807458126962729),(1027,136353804632183),(1049,8855405520568055570473),(1051,15369273492),(1059,11806208974138932191261),(1060,855784546662424726),(1061,14093884498194169839678),(1062,314474553374930038865783070751),(1063,6383316631413488566420),(1064,287236245327382478658266857508),(1066,933442456770242035414397665302),(1067,3383607),(1068,14093884498192760234015),(1069,3416445),(1070,8781690615065623322790),(1071,314474553079777614144354091049),(1072,7748648029807043737515856499236886),(1073,945879886451055134942964211734),(1074,11437512784544503603222),(1076,3383679),(1077,3137917),(1079,14094344325),(1081,2576165636820861038088427181686846),(1082,9150310206077084893214),(1083,37783101313542317979017248),(1085,17114833145),(1086,7932847631706153353351),(1087,101709120978984),(1088,76775645023141753464930473),(1089,1017869596650553384),(1090,11363757363134139375652),(1091,127008023134358),(1092,101712879157288),(1093,101716972797992),(1094,139104932602040),(1095,122060220391559),(1096,14093884496543291547703),(1097,14093884494345342033979),(1098,7342632904285098229892),(1099,93695551342177160307925014),(1100,106115355779241),(1101,11363739315200122454036),(1102,2393604140929220610521119093997616),(1103,3514653),(1104,3320765255823988736044),(1105,7932928714643804070023),(1106,103366442524819),(1107,12147925126),(1109,118210855846020),(1110,77076068480927015890034836),(1111,123709488029855),(1112,855785096552300691),(1113,633902378396380563593334554784),(1114,14631420061),(1115,1687709),(1116,3416373),(1117,118211594150023),(1118,131956697145449),(1119,1071983718196240553),(1121,140200551833772),(1122,38388006850631808615448607),(1124,3449209),(1125,1144046262788169905),(1126,106115557081140),(1127,107598678076772488547999780),(1128,3383655),(1129,14093884494344469831742),(1130,27203708975711765798461486),(1131,2072604),(1132,38388006895662307465281567),(1134,314474553079777614144353992736),(1135,8892199939422498898056),(1137,3121461),(1138,1697925787183644732),(1139,8855464076159572877366),(1140,37783433390961692521037844),(1141,1711437685778710588),(1142,37783433390982034291671069),(1143,15101280462),(1145,14899929238),(1146,136901613240372),(1147,11437553318590417354790),(1148,37781330218939061262123040),(1149,38388006981236198614499359),(1150,287221736446443471758726266900),(1151,77380144857956366622785709),(1153,77380550699847784177729740),(1154,140204578291884),(1155,309521886338974364513270726688),(1156,37783433354935644281241632),(1157,114852565098911132782436397),(1158,9445602261634255151261),(1159,14020088513050675093573),(1160,846777897297813668),(1161,3547447),(1162,38387564200847577683779625),(1163,3547445),(1164,1711498158918287476),(1165,1121496924677243028),(1166,314473646274736963220564008998),(1169,4612208498110932295712),(1170,1121499673590669445),(1171,828761849185280148),(1172,1121499673590669476),(1173,1121500773102297238),(1174,1720444882952634419),(1176,125909249327237),(1177,38388006751549868504039456),(1178,62870636653085369849487502),(1179,15385147562956551528489),(1181,1148548761762881695),(1183,968374535534575763),(1184,19647332212727234408218646),(1185,14093884498193834369118),(1186,4686036011203080994878),(1187,132506520928461),(1188,114362363977861),(1191,14430011540),(1193,37783396483986938697121852),(1194,14093884498192089227295),(1195,846777897163571333),(1196,1153054011731583152),(1197,9445602261634590695569),(1198,14093884496544566927454),(1199,314470926191642825358326612016),(1201,136904298733751),(1202,1144019871287582878),(1203,127008962560166),(1204,117658348609669),(1205,1031425481550143621),(1208,13171538285660035973180),(1209,1040455223410835663),(1210,127008694296791),(1211,118210788761747),(1212,118210789040275),(1213,14430027926),(1214,106115557081245),(1216,38387490413869084560539692),(1217,855785096552194183),(1218,15385147566807795408932),(1219,14093884498192089145375),(1220,9408924951217289207968),(1221,1153054011127603376),(1222,7748766872050815147554488925798470),(1223,762607636235218156049880293382),(1225,9408979020801700782261),(1228,7748766872050962707996279720042534),(1229,108206203191132585085149222),(1230,314473646274736963223181254703),(1231,846777897163235461),(1233,105014636109975),(1234,1139543212245393596),(1235,127008760733831),(1236,828762948898177174),(1237,1153054011731746992),(1238,1148550411634614448),(1239,139102650818719),(1240,1720444884026351671),(1241,1878069768117198884),(1243,89464680079549715785760804),(1244,1135012671898640540),(1246,77380661294714143680905388),(1247,828762948898250902),(1248,2576145825245948775514051426254880),(1249,124826276857169123924820030),(1251,140202833797270),(1252,2576145825245948775514051426197536),(1253,13208413748962578186278),(1254,1148524020133961878),(1257,132506252263560),(1258,314471832996706020120186093616),(1259,1121500773102297223),(1260,14020097521899197177909),(1262,1085494518889906311),(1263,9445881516150320627871),(1264,9298194926832661831741),(1265,77380661380308377741394079),(1266,127008761110663),(1267,132506520756388),(1268,15100526712),(1269,14093884496545103724606),(1270,16711606441),(1271,106115355779217),(1272,108203546837467422882455593),(1273,118210654445701),(1274,111225344864159682825822285),(1276,7261909810680282510471119617310798),(1277,11806425149670160670752),(1278,14430036125),(1279,968373436358566035),(1280,1396163717401862163),(1281,1117018059497611305),(1282,287234733911821991750637264932),(1284,108202698242201285109932073),(1285,14093884489946423025695),(1286,936862535100989575),(1287,17114521807),(1288,16980230348),(1289,2072782),(1290,17114833111),(1291,118211594543263),(1292,314465182133594509408584589334),(1294,13577871053491706593360),(1295,13208440776058035019846),(1296,14093884494344268242975),(1297,107599010140684363347304516),(1298,14020097521898996146236),(1299,41875712499085481434906002851697655968),(1300,1711436585662644283),(1301,1711436585662636061),(1302,14093884496544902029359),(1303,74960485212607560323203220),(1304,33852284393686771224117264),(1305,15503966423),(1306,86867257516055),(1307,140202162446495),(1313,13909408048608418078797),(1314,11437841578103627202598),(1315,1148550411634614465),(1316,114362498039942),(1317,130857387704535),(1318,108203214755541699463929863),(1321,13208413752811003355174),(1322,1148550411634393254),(1323,118207567093831),(1324,118203875909655),(1325,115457101795695840645996606),(1326,14093884494345342009403),(1327,9298167939327006572692),(1328,77378373745326615895974033),(1329,1148550411634614491),(1330,5172633490890096238072543470485671),(1332,122060220809351),(1333,118211594346631),(1334,1819524072808636460),(1335,108203399286036679835312166),(1336,38387453479834795660148768),(1339,15237582613718174720022),(1341,1148550411030372524),(1342,11843381719552337100862),(1343,309519165776233378626132254773),(1344,37783433336941040001228877),(1345,1148550411634450625),(1346,14094540948),(1347,633898146381262183639578845353),(1348,127008023117960),(1349,122060220710935),(1350,38388006751547119590703133),(1351,125355600846953),(1353,8191322758107861598354),(1354,9445881514501657575622),(1355,130857387548838),(1356,132506654990502),(1357,14093884496544365289527),(1358,17114800369),(1359,115460939060763134205345854),(1361,119861197504711),(1362,4624854909797813294788254985568404),(1365,14429888645),(1366,1711436585663037531),(1368,114362498031749),(1370,122609439654024),(1371,13960265861),(1372,3991974965117418987556907012616739429971992582),(1373,13154820243),(1374,15532901661179784798246),(1375,77380661420845722727334094),(1376,1148557009912176828),(1378,118209782145156),(1379,98966516703367),(1380,14093884498194169970782),(1381,1711436586065731685),(1382,1711437685778686053),(1383,9408974517204422500559),(1384,828761849185288349),(1385,38387564200849226951163935),(1386,16711606324),(1387,16980582641),(1388,114363101937799),(1389,14093884489946423107615),(1391,14020088513050138124341),(1393,1843406),(1394,12986944728737593425937),(1395,139104932864184),(1396,1035950524204638342),(1398,8449559153044570308745),(1400,14429905031),(1401,1724948484660822076),(1402,38388006990259340922232861),(1403,14093884491596093440062),(1404,16712081601),(1405,3732411555168788437776356701167717),(1407,129757876101284),(1409,52896666541324006669254792),(1410,14093884498192559169598),(1411,250091091644622525645348741157),(1413,569519520464782982939780833430),(1414,127008023118020),(1415,314473646385435442613838397520),(1416,9408965514402811355326),(1420,314470925933374897526504087590),(1421,118210789040263),(1422,9445818453109945794686),(1423,160624078421806672051872830817179434975253),(1425,4612194980714980483113),(1426,9445881516150320775343),(1428,132506655146191),(1430,810733704968315012),(1431,140754602959008),(1432,9445881516150522241214),(1433,14020097521899197177885),(1434,15369650324),(1435,1873563973359403112),(1436,8449559153044570308740),(1437,15504023716),(1438,15839568036),(1439,118211594543254),(1440,11806208975237504294929),(1441,113945944534689999508381741),(1442,14093884498192558989367),(1443,17114800353),(1444,125909249466501),(1445,16711950529),(1446,16712081633),(1447,14899929286),(1448,11806353092075787255839),(1449,14899929223),(1451,114852565098911131977130029),(1453,13245334237813953413158),(1456,11363757332347545362452),(1457,7708078289670069414977436868059186),(1458,93091568047714663261249556),(1459,15369691284),(1460,15503909014),(1461,15369142419),(1463,1153061706366836926),(1464,130857387614374),(1465,11437553318590417379350),(1466,11437661434119002185778),(1468,1153061708514320560),(1469,131952670613609),(1470,15369633990),(1471,132506520838351),(1472,127007485730952),(1473,11806353092076257116189),(1474,1004416529646256264),(1475,824256599484973119),(1477,1153054011261837361),(1478,132506252247176),(1479,6004321182859828938082193601011748),(1480,1040432131384615062),(1481,2576165636820860997534587172610080),(1482,2535600817613557656686691864543261),(1483,846777347407683732),(1484,1031424932129874068),(1485,77077913146324987896111249),(1486,1076486769141743812),(1487,7121262956101197283358),(1488,8322285596),(1489,1085494518890488004),(1491,1711437685778194461),(1492,127008962699430),(1493,124826276857168573564903465),(1494,1878069767647412269),(1495,1148557009911996597),(1496,2535600817613557656686692804059165),(1497,7121267470701444825254),(1498,130857387729111),(1499,1035953266741813289),(1500,17114800321),(1501,138554371768492),(1502,13872514559911377379369),(1504,16980582625),(1505,139104932602039),(1506,287221736446443472858439221268),(1508,16980582593),(1509,38085258778803848509489182),(1510,125908510998661),(1511,86321663099012),(1512,122060220391571),(1513,13245334269153927553118),(1514,13134545706772720951337),(1515,178128199131140),(1516,114363102429319),(1517,136354877857879),(1518,106115691372716),(1520,933476007856036355417794060308),(1521,16711491638),(1522,14093884491595489198127),(1523,4685909879623765975069),(1524,9445881521098123124919),(1525,108202919607636518030991401),(1526,106115288703030),(1527,106113677393950),(1529,111225344855152482161532969),(1530,1819489987813892140),(1531,477902588161269455430951698565),(1532,1085493417432424617),(1533,1031427681043259561),(1534,1711436585125814325),(1535,11806479219254303629329),(1536,1085468676608802961),(1537,79169199546399),(1539,10537312390),(1540,115457101795695841719599151),(1541,945882908765622199109221318703),(1542,67103020796430335752716433),(1543,122060220391581),(1544,14610393298168948572204),(1547,58337681405931764137042065),(1548,123709689544861),(1549,517497323985521333182413652016),(1550,13577312604388730724400),(1551,1148555357825917087),(1552,127006881923183),(1553,1153054011597365424),(1554,126456051982423),(1555,106115288719412),(1556,111225344864159682556985361),(1557,314470925933374897526839713823),(1558,9408879935013768323241),(1559,14966964428),(1560,127008962322565),(1561,14631444625),(1562,114362363207689),(1563,85768417058849),(1564,7637672709877039988872),(1565,166648580784930822),(1566,131956831363177),(1567,15033376855),(1568,14093884498194371297374),(1569,1697926886896574565),(1570,126459139006569),(1571,12282306680),(1572,123708212650120),(1573,13960249479),(1574,16980574295),(1576,16175022289),(1577,936856487049109669),(1578,828762948696850495),(1579,4686035998006323879967),(1580,85770296074293),(1581,96718751479049958212427805),(1582,963857191810539654),(1583,314474553374993096960435986461),(1585,4686036011203483729982),(1586,28715308972093318854197292),(1587,631421964071223004235155488940),(1588,314470925933343350887830331423),(1589,38388007003780587983790142),(1590,4686036011203685048382),(1592,56825896815999337094086801),(1593,111225344855152483302187025),(1594,1126024165750923445),(1595,38388006850631808615440401),(1596,1148524020133961863),(1597,1711436585662963772),(1599,1148541614736023735),(1600,1031423281989845124),(1601,38388007003783337568206952),(1602,120410952949910),(1603,96718677764131257546350633),(1604,6936696433976968110220),(1605,11806479192864883712017),(1606,445705566861896854064769343520),(1607,138553499181212),(1608,139102650990791),(1609,15238014977424344145942),(1610,20771662180299868307491892001707434025),(1613,1135039062862299284),(1614,1139536614437609680),(1615,108206203191135883687157858),(1616,127008022913183),(1617,968375087236694163),(1618,38388007003775639711367199),(1619,122060220309636),(1621,127008023027895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742599,get4 s2742599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2408486450fa1 0x141c2098b0682ff 0x153c2e485d50b5e 0x1df446988910c4e) (w 0x15f42bd88690eae 0x29c438987150e32 0xc9c303822f06e2 0x128c51987c4836f)) (q (w 0x14fc61b81b7093a 0x7a43de87cd092e 0x5fc016803100ca 0x184c33787d315ae) (w 0x45a016c1090fa2 0x31c2018c07506ba 0x39401880e7060a 0x1a40734065815a))) (q (q (w 0xf2203ac03101fe 0x1efa056c3b5134e 0x2b0461740b7816e 0xe4c1f28b0c81cb) (w 0x45e1278a608213 0x28920bfc2bf0f7d 0x6e64a181b790d6 0x73e17a85f711d5)) (q (w 0x13a20f4c4f914fd 0x314c4f34227824e 0x2142139c42b072a 0xafe115855102aa) (w 0x1efa187c17d136d 0xaf43df43098612 0xcce2988a22857b 0x19942e0861d1231)))) (q (q (q (w 0xd764ab87be867b 0x113a1bac4d71819 0x222c3df437d8bc6 0xe5e0678464872b) (w 0x1e2c489886910c1 0xef630383270f2e 0x1efa1efc4d513bd 0x17dc35543eb95f6)) (q (w 0x109e49587be883b 0x2e9a134c2690f7d 0x1efa216c94310d6 0x176447e444b924a) (w 0x17dc17788ed025e 0xc4e18987be88b3 0x1efa0b4c1690f7d 0x9fc3df415d82ba))) (q (q (w 0xa0e14187be84ff 0x1efa140c2810f7d 0xc1c3df42b38566 0xa1614287be860f) (w 0x2ea143c2870f7d 0x2c43df40bb84e2 0x2e605c87be8163 0x1efa13ec27d0f7d)) (q (w 0x58c3df42bb8576 0xac615887be82c7 0x1efa132c2650f7d 0x5943df426784ce) (w 0x5ae0b587be82cb 0xb12161c2710585 0x9c40b742c584e2 0xc5618a87be82df))))) (q (q (q (q (w 0x1efa22dc9110f7d 0xc143df446b9252 0x11ce48d87be860b 0x1efa23ac9cd0f7d) (w 0x249c3df4477933e 0x12e64df87be8903 0x1efa26cc9ff0f7d 0x21bc3df4503945e)) (q (w 0x143e56887be8a17 0x1efa28cc95b0f7d 0x2a943df452793ae 0x153e4c487be8a93) (w 0x1efa2a8c9930f7d 0x9c459c447d88fa 0x158e55587be8abb 0x1efa2b2cb990f7d))) (q (q (w 0x2e6c3df456d8d6e 0x15c65cb87be8adf 0x1efa2bdc8a70f7d 0x21243df45458a8a) (w 0x162e5f687be8afb 0x1efa1abc3570f7d 0x39c3df45919722 0x16965fd87be81cf)) (q (w 0x1efa2d8c8ad0f7d 0x1cec3df45c19692 0x176e13885da8b8b 0x1efa30bc7590f7d) (w 0x18543df4627975e 0x44613881108c2b 0x1efa315c2711659 0x2aec3df462d98ea)))) (q (q (q (w 0x190e45287be8c67 0x3232322cc790f7d 0x2743df464984e2 0x167e2cf87be813b) (w 0x1efa169c2d30f7d 0x9c3df436186c2 0x28605087be804f 0x2b1a295c2710a55)) (q (w 0x61c3df465984e2 0x19c613887ac830f 0x1efa33acbb30f7d 0x9c457646839352) (w 0x9c61388c808d13 0x1efa032c0650f7d 0x15d44fc407580ea 0x12bc126469989f2))) (q (q (w 0x28b446a424d896a 0x14142d58aad0596 0x1df43c6885b0ca2 0x1e2c4348c630f26) (w 0x17bc2fd86111486 0x299429642cb8c3e 0x164c45f85e10bce 0x12be1db84d10c7e)) (q (w 0x1f243e688bd12a5 0x141617a8876896b 0x210a31fcb470f9d 0x1c5214cc2990916) (w 0x1712350c9fb083a 0x179c59a45b18b62 0xf3401e857b0142 0x29ba01ec6330786)))))) (q (q (q (q (q (w 0xb9410d40a18b9a 0x1d401883048437 0x1d62a685ca8063 0xf14355c03912f5) (w 0x1ade0be89328d5f 0x1afe308841d0f19 0x1b0662286c50fa1 0xcfc004819908ed)) (q (w 0x171406680d306a2 0x6660c982b10b22 0x187c42581dd0955 0x28ac00c874483bb) (w 0x153442d89850146 0x18bc26586648147 0x1b3e1af87d0867f 0x41a36bc59b1769))) (q (q (w 0x1a8236cc4a90672 0xc9c26f46dd814a 0x1b9e091874c89bf 0x175a37fcc510799) (w 0x2d6c05041b7836e 0x1c16193891d0bb2 0x15d420c823112bd 0x4ec30b42318a72)) (q (w 0x1c3e1f2849a8c2f 0x2502394c2fb0839 0x2832063c17d018e 0x11a43e247318842) (w 0x1f0a39dc7c70e6f 0x2be454e8be30182 0x1f3c3dc85f705f6 0x10c43e287c70fa2)))) (q (q (q (w 0x17431584650e76 0x11c42418b350036 0x10d420f83d70882 0xf241e183e50862) (w 0x18ac1f840c18732 0x2fe415a8bdd12d6 0x2c721f2c2510732 0x19f453d898b08e2)) (q (w 0x245c3d48ba70fa6 0x9441f287c116c2 0xe645fc82fb014a 0x172c471889a87cb) (w 0x156c0ad8103039a 0x18c02f84e9093e 0x1b3437982370106 0x1bac37286e10eda))) (q (q (w 0x7dc0ed82cd0dd2 0xdcc22c80f901ea 0x20041f287c3186e 0x1e3444f86110a76) (w 0x1ca437e87150e9e 0x13fc17d87cb0bfa 0x17e05285f30b46 0x1f44031cb7f1425)) (q (w 0x2d9c1d887b900be 0x17e06084690f8a 0x1f1a041c48b05b9 0x1a3c54340f980be) (w 0x2cd400d805c8207 0x40c27a86890286 0x1d2c218839915d2 0x1a2459a405d8d1e))))) (q (q (q (q (w 0x40e1cc80590036 0xdb408f831d0135 0x1edc645812b0446 0x227c38a880100b6) (w 0x2f8437e841d0c22 0x17fc17d805d0f86 0xfbc5d18403080e 0x1f143e887b9014a)) (q (w 0x2dac04c809707ae 0x11fc24481030012 0xe6404180f90e96 0x17602f85f30182) (w 0x174041c5bd0f8d 0x184c3e7405d80be 0x8c1e685150b6e 0x8e5b383990036))) (q (q (w 0x2d9c011862b08c1 0x9cc0b74023887e 0x279c54e86190b42 0x279c1e6801d0f9e) (w 0x8c238849b0e1e 0xe642de83b100c6 0x1f3a011c05d0182 0x1a042dd405d80ba)) (q (w 0x10145a68c8f0ac2 0xb41fe83bf0782 0xe64060802300ba 0x251c3a5849a8047) (w 0x1c6c13885e700a6 0xc32c852b166a 0xf1a001c3990046 0xf5c2ae8009083e)))) (q (q (q (w 0x2f62011c3990886 0x2cd202ec3d7083e 0x121402e8023179e 0x8e1cc8003092a) (w 0x121401181030dfd 0x22001c3990006 0x8e1cc80030c66 0x17602e842b1895)) (q (w 0x17e2e085e70a15 0x17c1cc805d0045 0x1cec3e740238006 0x24534847f00bb) (w 0xc238863300be 0x18e01184410732 0x18642db827d0a29 0x2462580630c26))) (q (q (w 0x110459a863300be 0xe1cc80030046 0x85a011c2690bd9 0x2bc5b5405f86f2) (w 0x146028873080c7 0xaaa04cc2f10d41 0xf204dc2d3184e 0x30623f84290732)) (q (w 0x2d9c2b180b10011 0x40e33d8b3081f3 0x22a08fc1690509 0x2882045c56f00ce) (w 0x17cc5b241db8952 0x124c50b8a1083ef 0x2554196802e842f 0x9d40ef85aa805f))))))) (q (q (q (q (q (q (w 0x6120efc2ed0456 0xcac5f24035806a 0x175439389f8830b 0x180c52e864f0dc2) (w 0x1600280da8447 0x27ea06dcbd3143d 0x1f0c3e687d105e2 0x110c27e862c8457)) (q (w 0x15ec00485650f0e 0x9942e282a50322 0x1e8400442718f42 0x22f2139c8a301a2) (w 0xa92166cc3d013a 0xe40ae854505a2 0x99413882a91186 0xcac25542718322))) (q (q (w 0x175c4a18a431126 0x242c3c588690aea 0xb4630f878d10b6 0xb7604e8acd0f91) (w 0x1e3442d82d10f96 0x17ec2d182cd0c22 0xb362f787c30fa6 0x155c0ee8365171d)) (q (w 0x5243de86d30e5a 0xb9414285710dca 0x1c74132828905be 0x1e2c43487970dbe) (w 0x18443c6885b16ae 0x1b1430f85ef0bf6 0x2743e48517016e 0xbd436242ed8f86)))) (q (q (q (w 0xbb63e182ed0f72 0xbd41bcc48d0f71 0xbb431d8c0b0f8e 0x1e5c3c5871d10d2) (w 0x17bc3e185fb0c22 0x190c20a42ed8c3e 0x31dc017821d05be 0x1eec60087b7024a)) (q (w 0x2a3c15881930332 0x1f343e1809d05da 0x87c1b281dc805f 0x1e3442d87970e3a) (w 0x666172878b10d2 0x440bc821b0e49 0x243c0cc81b3035a 0x15c40a487bd0a12))) (q (q (w 0xbd43dc80b7050a 0x1b7c30f826505be 0x1e3442d87570f2e 0x1f2462286110d82) (w 0x17bc3e185fb0006 0xbc3e687cb0fa2 0x1f4c3e882cd0fa2 0xc622402f86be)) (q (w 0xac413985908333 0x66404e8a8f035b 0x9940d641b384ca 0x120c5518978835b) (w 0x253c542839b0012 0x15ec01787c5087e 0x77601787c515e2 0xffc1cd89f30789))))) (q (q (q (q (w 0x2a8c59f845f158a 0x10fc24984831426 0x2f0c3e7835f0f8a 0x12cc47987c48437) (w 0x1f3c5478945093a 0xc7415b82b5053e 0xd243dd834b0fa6 0x251210fc21b0fa2)) (q (w 0x1f14259803b0a7a 0xd243dd831d0b7a 0x1f441a587d30f92 0x328c20a42738436) (w 0x2fda166cc450326 0xbb6651800900b2 0x64c231899b0f95 0x29ac17681750546))) (q (q (w 0x11a43e2843f059a 0x87c3e483411132 0x12a442587b10ec6 0xd243dd82730f8e) (w 0x17ec10d87d1063a 0x251210fc34b0fa6 0x1f1c254821f151e 0x1f4c18e87cf04e6)) (q (w 0x1f441a487bb0696 0x1f3a10fc4e70436 0x22f44a2427388d2 0x1f3c13987c70d1e) (w 0xc0a166c7d30fa2 0x1f2c3e682ed834e 0x12cc166802d0d16 0x1f443e982890c0a)))) (q (q (q (w 0x12a417642cd8f92 0x1f2c3e387cd0c06 0xbb6016868d0d16 0x1f142de8ca50f8d) (w 0xb3417687cf188a 0x86c3e8821f063a 0xd2c3e983490f76 0xf0a1b2c7c90512)) (q (w 0x1a441518b710b66 0x16f44438cab0762 0x1f1421f82ed06ca 0xc743e4821f059a) (w 0x1eec1a587d30512 0x87e10d87d10692 0x2204166cbbd0f79 0x1ec446480030f9a))) (q (q (w 0x1f3c2fd84a91096 0x2b8a176c7d3005a 0x12cc3e2843f12e6 0x1f4c4408b7b128a) (w 0xea1b2c02d0f9e 0xbb43e383650b46 0x31aa176c02d0f9e 0x1f3c00187cd187a)) (q (w 0x87c17687cb12c6 0xd243dd821b0fa2 0xd2c3e9831d068e 0x2cf420c8a1c86cb) (w 0x30f434881170f6e 0x212c3d9877d0c1e 0x180c3e887c70952 0x1f2c3e987cd0aea)))))) (q (q (q (q (q (w 0x45e15a8161188e 0x4f609e8619144d 0x4f415b8bbd0f9d 0x1ef411887b713de) (w 0x2bd43dc87cd022e 0x12a442587b11192 0x1f2c30187d10f8e 0x1ee44be80030fa6)) (q (w 0xd943e384a915ea 0xb4c17687cb0c06 0xd041a3831d043e 0x1eec1a587d317ba) (w 0x45e10d87d10692 0x10fc24e829f08c1 0x2dc3e289450502 0x1ee4132802f0332))) (q (q (w 0x18f416f82f505e2 0x45c3e185ef063a 0x4f63e6861f0c96 0x4f20b0c5170331) (w 0x584308878d10b6 0x1f342fd85ef0a2e 0x140c0c787bc827b 0x2dc51681ff035a)) (q (w 0xbc3dc86ef0f8a 0xb9417986df10d2 0x1e2c33082df05ea 0x184436283f90f2e) (w 0x17bc307894518c6 0x17ec30f864b0f86 0x6cc3e2418f8f96 0x1cf438a41ad805e)))) (q (q (q (w 0xbc42f781f906d6 0x140457f87c88367 0xb3a0fcc1490a96 0x2b7c48387a901e6) (w 0x97444281f703f2 0x27aa079c2f10bde 0x3cc37783f915e6 0xbc43e5861f0bde)) (q (w 0x12343e340f38c6a 0x21a44f584e503ef 0x7e456f89070f3a 0x7e6178861f0bde) (w 0xfe44f589b30f5d 0x1ee40fc88850dde 0x1f2c30f85ef01e6 0x3ce31a81b305e2))) (q (q (w 0x23ea0d9c3790f8d 0x6cc17885ef0242 0x75c1a887bb18ae 0x1f340c781ad01e6) (w 0xc7408b87c30c96 0x2bcc32740f3827a 0x63c0d682f101e6 0x17bc18e87cd027a)) (q (w 0x187c32581170f86 0xd9c5bd40f38bf6 0xb7209ec8bd187a 0x1e3433087cb10b6) (w 0x4f463186110aea 0x192c2fd80f30b46 0x45c3e185ef063a 0x141c2e7861081e7))))) (q (q (q (q (w 0x1c5438b87571192 0x63e08d81f6827b 0x524117813d06e2 0xc142b885030f7a) (w 0x1f2430787c3016e 0x1e642e68906827b 0x17bc17a8121035b 0x6b62f781ac8367)) (q (w 0x6b40d9818f0f71 0xd6c3dd831d05e2 0x3cc3e981170f86 0x1ee41ac85ef027a) (w 0x1eec3e4854d0366 0x1f0c07987d306b6 0x23ca0d6c31d022e 0x30b46188663158a))) (q (q (w 0xc7464387bd00e2 0x2742d180f30fa6 0x18f2038c1170f86 0x216c46486110b9a) (w 0x17bc03887150e2e 0x45c3e1809d05e2 0x42c3de4071835a 0x18443cb871d190e)) (q (w 0x13ec03887c50bfe 0x17bc18e81ad013a 0x1f4c46181170f86 0x11a40fb407181e6) (w 0x15ea0d6c7b90217 0x1594158831304e2 0x2ff409e41b38b4a 0x1e3442d87c90a9a)))) (q (q (q (w 0x4f63e185ef0c22 0x4f20ebc2250069 0x16943de413d8bfa 0x2dc182850283ef) (w 0x1e620b5c16b0366 0x4f40b582f1031e 0xd641ad860f063a 0x17f407987d31186)) (q (w 0x1f0c2f780710f96 0x2ec43dc413d822e 0x1c43e585fd027a 0x45c3e185ef063a) (w 0x3cc3e9835b0f76 0x30f40868b7a80e3 0x230c2d18071117a 0x1cea038c0f30fa6))) (q (q (w 0xc3452a89ad0762 0x6640018a8f0326 0x1f3407987d306a6 0x17bc5d8410d80e2) (w 0x864262833c827b 0x24d404680370102 0x10dc33d8069006f 0x49410e87c70f6e)) (q (w 0x1e641b5811d0236 0x1e3442d87970e3a 0x4f43dc85ef0c22 0x19ec01b40818f76) (w 0x1ee40348437027e 0xa7c4fe897a806f 0x1f1c234850f0f8a 0x1e3442d87b7006e)))))))) (q (q (q (q (q (q (q (w 0x4f43dc85ef0c22 0x20417882650f76 0x1f3408687cb0bfa 0xd6c1ac88c300e2) (w 0x1f0c18e80f30fa6 0xac42874037822e 0x23613287b906b2 0x2d043db8243006d)) (q (w 0x204178808d0f7a 0x18443cb871d027a 0x17bc18e87cb0bfa 0xd4c1ac81170f86) (w 0x1f4c1ad87bb1186 0x43403887cd01e6 0xa1421a80c4806f 0x1ef45a087b7016e))) (q (q (w 0x1ee404682df0e3a 0x184409e80810f2e 0x45c3e185ef063a 0x230c1ad87bb06b2) (w 0x3cc3e98587021a 0xdc13280710f9a 0xf5c21581e6811b 0x12bc4d184670cbe)) (q (w 0x24c5b883b10e22 0x17fc3e285871186 0x3cc3e9808d0127 0x23601b80710f9a) (w 0x23417880930101 0x1c43e6810d006e 0x1f4c1ad83591186 0x45c3e1831d01e6)))) (q (q (q (w 0x1edc3548c28806f 0x166c52540818f9a 0x1f4206408d8eea 0x24e13d864e80fb) (w 0x109c00480cd18b9 0x31441e240c58a4e 0x4360e487bc81e7 0xa0209fc309050d)) (q (w 0x5943de416b8bd2 0x10cc21c83c482cb 0x5f414b41b388ba 0x22cc58841c98a72) (w 0x1c2c5f541e78cf2 0x7e62ba85391286 0x172a10cc4b1096d 0x7143de421b85f6))) (q (q (w 0x87e46f87bc838b 0x1b2a112c4931921 0x5404841898312 0x201c0168824802b) (w 0x2c0a048c2890c16 0x240738067003a 0xd5c06684730902 0xacc2938427054a)) (q (w 0x22d2073c35b04ca 0xd6c0f9823186ea 0x97626b88b68487 0x2dbc142801d0111) (w 0x22dc045869701fa 0xd7c12e8031021e 0x1f141ab800900ce 0x90c06b80d3019a))))) (q (q (q (q (w 0x30dc1ad80e70f9e 0x4bc098811b0f6e 0xd8c08e826509c6 0x1f241d085128117) (w 0x4e433d87cd063e 0x109410640e790b6 0x2b8c0b4801d0042 0x1e3409c80e70cf6)) (q (w 0x1f3c2f788010c22 0x1edc05c87a10b3e 0x12343dc82f50256 0x3343e280090c12) (w 0x4741b180d701a6 0x1f1c33987d10f96 0x2c2c15640218116 0x13241ad80210afa))) (q (q (w 0x22c3e3811d04ca 0x39e09083788043 0x22c3e380210f76 0x1a4644830a8043) (w 0x151a045c1d10626 0x10bc1eb862f0976 0x21c044820f084a 0x3f421b825481fb)) (q (w 0x122043c0870112 0x5341b586231796 0xbfc38e885b0efa 0x8bc3cb878d0f26) (w 0x17fc166854d05ea 0x1f143e687b90bde 0x1f3c3e488bd0fa2 0x40404e864b0512)))) (q (q (q (w 0xb433984c90846 0x841ad85c50f7a 0x3f606b848d0113 0x21c03587730a8d) (w 0xfc021808b0166 0x15cc6018039008a 0x2dc3c9877d0092 0x2e843dd85ff059a)) (q (w 0x1f3c3e487c50f9a 0xb408e836301ba 0x3f42718021013a 0x1dca01fc7bd01e2) (w 0x1784332806b891e 0x37402180450a5e 0x8401f85870cf6 0xa6c287403f81fa))) (q (q (w 0x84132803f0562 0xc144278286807f 0x10e14f83591186 0xc1464481eb050d) (w 0x16c404e82650536 0xeb460c4045812e 0x1ac336862f0166 0x152418983050b2a)) (q (w 0x16c402180450542 0x99401f8097013e 0xfe010809d023a 0x1ee4021c1210f75) (w 0xfe07e803f008b 0x19ec23b84ef0419 0x99414d89bd060a 0x19b2035c0670b62)))))) (q (q (q (q (q (w 0x7bc07785930c62 0xf5a033c06701fe 0x19b431780b3076e 0xa8403383050b2a) (w 0x123c01b808b00d6 0x245d083570f6e 0x4741b181250f9e 0x13042718021005a)) (q (w 0x11402180d901a2 0x3f43dd80fd007e 0x10e08d87c6807f 0xb402e406781ae) (w 0x8601f80670042 0xfe09781290fa9 0x22202ecc370f8d 0x11402e8021138e))) (q (q (w 0x1eda035c48d00cf 0x7cc3e381310462 0x10c1ad8043023a 0x86010806700d6) (w 0x1f1a017c02f0f89 0x12e428740678262 0x1234021826501ae 0x1ac1b1802e80d7)) (q (w 0x18643e7406b8042 0xba035c06b010f 0x841b18089915e 0x21c035804500ba) (w 0x17404487ce80d7 0x1ac159802106c6 0xc1408f86b2810f 0x10410983570012)))) (q (q (q (w 0x136407884c30232 0x22606b8265055a 0xfa40f88085004d 0x241eb816907da) (w 0x1dc074831300d2 0x46408a84c70082 0x35c13282ad09b2 0x133426988b4804f)) (q (w 0x22403387b7004e 0x1f3c017811d006e 0xd8c010806b0566 0x7743e84027810e) (w 0x841b187cf004e 0x112010c06b0566 0x1ef2010c021031e 0x16f4417402793da))) (q (q (w 0x1063068090805f 0x1eda034c4d30771 0x1804432406780ce 0x1ce099807280d7) (w 0x69a03bc5f71109 0xc64d40858c06 0x2261328674810f 0x2672045c5390af1)) (q (w 0x182c42a40918b02 0x27e2fd8c82812f 0x1942059c5fb18bd 0x3c433840dd8bf6) (w 0x3be2fc82be81d3 0x263207ec5cd0f21 0x4cc01840ff8c06 0x43e30388628063))))) (q (q (q (q (w 0x266208ac5fb10e5 0x53c0a5411f8142 0x4c62fb8be0824b 0x1a620a5c60303f9) (w 0x17d41f5414f8a62 0x63e12287bc82d3 0x1ef20d3c2470f79 0x5743de415f82be)) (q (w 0x74611d87bc82bb 0x1ef20eec24f0f79 0xb043de41eb84a2 0x7c615a87bc83df) (w 0x1ef20f9c2bb0f79 0x6d43de41fd84a6 0x83611e87bc836b 0x1ef202dc05b0f79))) (q (q (w 0x58c3de405380a6 0x83e15887bc82c7 0x1ef20c5c18b0f79 0x6543de418d831a) (w 0x64e0c987bc832b 0x1ef20b3c1670f79 0x6ec3de405980b2 0x6f60de87bc8377)) (q (w 0x1ef20c8c1910f79 0x7043de417f82fe 0x6fe0df87bc8383 0x1ef20e3c1c70f79) (w 0x6940d041c38386 0x6760d2819c8343 0x5c20cfc1a5033d 0x6940b74171834a)))) (q (q (q (w 0x84e0d282c682df 0x136a0d2c1a50585 0x180c16841b38366 0x28e2fa80a28463) (w 0x143428881ed02dd 0x7b60c5897c82df 0x35c1a482ab0702 0x7c41c4423b83e2)) (q (w 0x90e0bf8618847b 0x740de8ca30011 0x91624e88f2837b 0xe0a10fc1f1043d) (w 0xb43e5424783e6 0x69c10681d4849f 0x94620884a6841b 0x2ff42a9854d0721))) (q (q (w 0x245c5fa87a90e46 0x96c0cb892311fa 0x4fa129c5f705e2 0x2f4122413f816e) (w 0x95640187c8848b 0x12742ea8c9f08c9 0x1ac08a864f017a 0x23443cb89130672)) (q (w 0x17cc308878b10d2 0xaaa08ac5750bf6 0x292212ec19101b2 0x13ec2cd840102e6) (w 0x8f20b9c3b1176a 0x24dc59b423d8696 0x9c62a085f105e2 0x1504401878d1779))))))) (q (q (q (q (q (q (w 0x16e42da833e84f7 0xa5e1928798850b 0x329a14dc3251789 0x17cc35f40b5816a) (w 0x1774522866c853f 0x23445f58a090ae6 0xa860be860b10ae 0x38609080e101e9)) (q (w 0x3d61da81950a59 0xaae0d4831f0f19 0xac627d81671261 0x9c215ac3b30d55) (w 0x1eac56642b78bfa 0xafe2ba86030577 0x127423183a303f1 0xb0621f8b5301aa))) (q (q (w 0x270a161c1ef0c31 0xb1e4348af714ae 0xb3644a8b1b0011 0x9605c802508e5) (w 0xab200fc01f13e5 0x67a167c2a70376 0x34465182a70422 0x68c0e2421184da)) (q (w 0x69c08641a3821a 0x7160b2856c834f 0x226a168c5410e01 0x259a169c019002e) (w 0x82c0e042dd8326 0x1aec63242ed854a 0x2604327834d1592 0xc1630f860309f2)))) (q (q (q (w 0x17dc2ac81550a0d 0x17dc17c855912e2 0x6bc0268a308617 0x263c053817b0e02) (w 0xfec3a082f705ce 0x80436f870302a2 0x222026c25b122e 0x22618388cd0316)) (q (w 0x320bdc0590799 0x363cb878b11a2 0x9761a581f104b9 0xc1e0298191043d) (w 0xc3613680bb0bd5 0xc4e27a847f0851 0x40c33584bb11dd 0x12f420484e0867b))) (q (q (w 0x122427a837b1206 0xd060b18282867f 0x83c0c880d90d05 0xd2601087c0868f) (w 0x9021a9c48b0fa1 0x8cc614424183e2 0x69e0ae81a686af 0x6fe151820b037d)) (q (w 0x71a105c1dd182d 0x77402d820b03da 0x180440641dd83e2 0x133c0a341ed8bfa) (w 0x170c4d583d7086a 0xc642c78b2512b2 0x19f45bc854f119a 0xab2151c30903c2))))) (q (q (q (q (w 0x83447f4319819a 0x132449d89e3152a 0x83633d8a630b0e 0x11942f183a30541) (w 0xa8614a80bd08c2 0x17f4010822f1729 0x1f043e887c30f72 0x1f0a1adc5430f96)) (q (w 0x27ea1b2c7cb112e 0x1c7432082f30042 0x841b842f38f2e 0xba45144367990e) (w 0x1eec09c87b686eb 0x2402983c48273 0x18cc45b870f1156 0xdee1eb83930ac6))) (q (q (w 0x28421c1c7290f71 0x1f7a1c8c4930b1a 0xd1463343a181d2 0x22da1dbc18f03a2) (w 0x72c3dc43b9941e 0x8a1dfc7cb0397 0x3e4455862f09fa 0x2392011c56306f6)) (q (w 0x17f433686110c3a 0x1f443e5803705e2 0xefc3e0437b8be6 0x28543e683b90fa2) (w 0xa7c052837c877f 0xf063078697157e 0x43602c81670219 0x272c2b981750bc9)))) (q (q (q (w 0x86c3ce88d1069a 0xedc08687c90a9a 0x1ee417d83c103e2 0x22dc1cd80710bfa) (w 0x30f43e687d10f96 0xe8c23083bf158a 0x2854507843f08be 0x283c50a80230b7a)) (q (w 0x10fc534845f0b7a 0x1d1c3cd40239466 0x204c40f87f90fd2 0xfc14b410d8be6) (w 0x1f6c3ec87d505e2 0x1e6c3fa41678be6 0x234431e80fd101a 0x1e343c5831d10b6))) (q (q (w 0x17cc01f86110f32 0x81a14bc2fb03da 0x244c42d8bad1456 0x2a405387970f1a) (w 0x206412d87890352 0xbec14b88051036 0x59e0f685f302ce 0x202440b83a10fe1)) (q (w 0x19b2086c10d02ce 0x18bc1ef83550b66 0xf340d18c5102be 0xb14455839b00b2) (w 0xe8c4fe810d019e 0x23cc534845f017a 0xe4421f860f0006 0x160c3e040cf8046)))))) (q (q (q (q (q (w 0x2a8c3178669063a 0x23cc2b4845f017a 0x33c0f5867d14f6 0x17cc011843f03da) (w 0x112452f40cf9466 0x15ec4fe8269021b 0x29a422f84fd1156 0xe4421f80030ac6)) (q (w 0x33e5198023019e 0x33c0afc1990045 0x16cc33440cf9466 0x59e1c8803706f6) (w 0x1f0a0ccc67d0479 0x18bc3e8819902ce 0x10d46288285028e 0x27f41cd8059079a))) (q (q (w 0x29a422f83dd0012 0x8c1c8843f146e 0x28cc0af8a33019e 0x57e2bd8360828f) (w 0x34400480b90681 0x994107834702be 0x8c067814700f6 0xa843e540238b7a)) (q (w 0x1f043cb878b1226 0x684419807b8c22 0x17cc21f81ed14d2 0x1f42067ca330046) (w 0x2f3412a4147942a 0x184414f878d014a 0x1f2c3dc85fd05f6 0x27f42f98c3d0f9a)))) (q (q (q (w 0x28cc479845f158a 0x51c0678023087e 0x7b42f9807a819f 0x28cc0018bb70046) (w 0x1f2203dc0cf0046 0x57e3e587c3056e 0x18bc00f87091545 0x1f440af867d17d2)) (q (w 0x29a422f83dd0012 0x10fc03d8a330006 0x8e06783910046 0x10fc22f82250fa1) (w 0x9a427e810c80f7 0x22ac07c89fd0af6 0x28cc2b18a6908be 0x8c03d8637087e))) (q (q (w 0x22c400440238b7a 0x124c3e8407b958a 0x134426583d7019f 0x132c45a410d8046) (w 0x3820afc02309a2 0xca43a7889f04a2 0xbc422c841d0dfa 0x3840528a8481c3)) (q (w 0x1f343e187b91246 0xf6421f810d02be 0x8c26884cb07ae 0xec41f340e18be6) (w 0x1eea0b3cc3d117a 0x38601184d501c2 0x1f0418e830d059d 0x1ee42fe80e9027a))))) (q (q (q (q (w 0x11744fe8c450f96 0xc38483c30762 0x1f0c1c9842b02f6 0x135407080cf0f76) (w 0x8c26884cb07ae 0x3a638783cc81c3 0xaac0528b350f91 0x3a209ec6010f12)) (q (w 0x9741a5807b00b2 0xbec09e887f0f82 0x130421f815f0f72 0xe4c3e6863706c6) (w 0x132c1eb80e1021a 0xe4c0b3802309a2 0x8c26884cb07ae 0x308a074c10d0c6e))) (q (q (w 0x7ac12580031776 0x43431b80e90cfa 0x134426583d701c2 0x149439a40e18046) (w 0x1f34115822f0e2a 0x1f0c17884930be6 0x132c1eb80e1019e 0x1f2a074c02309a2)) (q (w 0xc58687c9056e 0xf5c1c980cf0856 0x43601184d10996 0x4343e6854301d1) (w 0xe0a074c0e10f86 0x1e345b38495014a 0x17cc13d86110f92 0x132c1eb80cf01c2)))) (q (q (q (w 0x1b2086c02309a2 0x17342fe87cb0cba 0x3843e6810d0ba6 0x134426583d7019e) (w 0xbec07b406d8046 0x17f4308878d126e 0x2a0c00187cb0f92 0x3a407085f300da)) (q (w 0x134426583d7019e 0x2a0c3e6406d8046 0x1b429d85430f96 0x132c1eb80e101d2) (w 0x1fba036c02309a2 0xfe01f87db0246 0x1b43dd812301ed 0x134426583d709aa))) (q (q (w 0x1c3c357406d8046 0x18cc05b857b1156 0x158c2498393150a 0xf5c260843f00da) (w 0x1f1c01184d10996 0xf5a011c0230982 0x35c3dd406d88da 0x63c0e881270ed6)) (q (w 0x45c10583810f6e 0x1f0c08e887f0f82 0x9645c3892c81c3 0x204443d881481d3) (w 0x43602d87b681ef 0xc943058b1f11f1 0x17dc178825b0536 0x75413582a6824f))))))))) (q (q (q (q (q (q (q (q (w 0x4a4093413d86a2 0xb40038210824f 0x57e53e836c800f 0x1f343dd832d10bd) (w 0x57e196815e82cf 0x24e30185750125 0x4120bdc1350475 0x13dc44e40df81be)) (q (w 0x7428a85110a96 0xe7455b83cd0746 0x4162548c68803b 0x35c0c781d10279) (w 0xf5a09ec1f102f6 0xbe437241098212 0xeac079417b85d2 0x22dc02c839b07aa))) (q (q (w 0x10fc50b88b681e7 0x6861c681e88333 0x20d1c25b07f5 0x612d80a70152) (w 0x60c4898917032e 0x23ac32d81210f52 0x96c1778327151a 0xe12090c5f70c16)) (q (w 0x2fc34f41ed8686 0x6540e340bf8186 0x244c5ba84788187 0x21640ba87b51532) (w 0xce430383b111b2 0x4d40c781ec840f 0x2f34004418f921a 0x13545e88b53016a)))) (q (q (q (w 0x2d6271805d0236 0x18f45a783a301f9 0x1eec18e87a909aa 0xa6c47e8761122e) (w 0xb43e5841d032e 0x3f612d82f10bee 0x85a08dc1ef1119 0x46c3e141ed887e)) (q (w 0x184c16186948237 0x46e2de811b03df 0x327455183ff169d 0x82e24984831426) (w 0x152108c24f0f9d 0x1f4c2ba843f044a 0x7bc3e7811b0422 0xb840eb40558f9e))) (q (q (w 0xac5698c2b020e 0x1fb407784a9065a 0x15d410581ed1016 0x20240168027101a) (w 0x7bc3e7802701ee 0x1563e7811b00aa 0x152077c05b1891 0x186202ac7cd0b7a)) (q (w 0x2ff207bc7cf1112 0x1c543d483730b4e 0x3f40cb841d122e 0x253c0d087c881fb) (w 0x1f4407e80a516ce 0x1d1c0168c370f96 0x2d1c3e3887b0772 0xc0c3e7805501ee))))) (q (q (q (q (w 0x69202ac7cd0f9e 0x3f630c86130d0a 0x215c5d582450529 0x7b43dd411b8c0e) (w 0x1f3c07e87d083af 0x1ee207ec0550512 0xb043ce8c07174e 0x7d43e48b670236)) (q (w 0xb43e581050f76 0x1543e687cf0fa6 0x1a340d240fd81fa 0x3f43e386190c26) (w 0xe7c14480550f9e 0x82c34a40fd8f9e 0x4161b184e30c26 0x1eec59181ed0fa1))) (q (q (w 0x4141278ad30f92 0x1f3c02a87cd045e 0x3f604187d301fa 0x1b72082cbb90f85) (w 0x1f441788b67016a 0x4143e686130cde 0x1f245918146816b 0x20c08287cd016a)) (q (w 0x1563e7805501fa 0xb5c23d819f0559 0x6c05d830d0dee 0x32141eb8a5f0e12) (w 0x35c50b819911e6 0xc27e861315ae 0x18640d28a6b005a 0x2d621f85a306ee)))) (q (q (q (w 0x2dcc35681830029 0x96c09081970cb6 0x114405a80270f82 0x245c489802d0f96) (w 0xbc42fb863d0f52 0x315c3dd84e30c3e 0xddc3e18ad70fa2 0x15404187d30b46)) (q (w 0x1543e78a9d0f9e 0xe9425880da802b 0x64c29440558c3e 0x1ac41b940b589f6) (w 0xc597833e81fb 0x25f208dc68f0862 0x486486818f03a2 0x71a0a3c67f165d))) (q (q (w 0x2a5a0c7c3cb1196 0x4ac54641a58b26 0x9d437d82788257 0x7d600a87c483df) (w 0x20f2105c4a30fa5 0x8463e7802d0bb6 0x222430d86850f85 0x195462d42178f9e)) (q (w 0xbbc3e98575064e 0x17245e94217842e 0x49422a81ef17d6 0xcc4149852304c6) (w 0x171c38386f5066e 0x30943e985751756 0x5f429c825b005a 0x49410b87d0824b)))))) (q (q (q (q (q (w 0x7d43e7820b0422 0x1f42092c7cd0f82 0x4943e7820b90f6 0x84634d87d0824b) (w 0x77c45042178f9e 0x17642e483a50826 0x257407f85ad0642 0x14e44e085750c4a)) (q (w 0x1f4c25181850f96 0x234443488b90efa 0x27ec38987150e32 0x9c177802d045e) (w 0x82c3e782170f9a 0x4bc10841858f9e 0x7d43e78125030a 0x616251842c824b))) (q (q (w 0x1f34082824f0fa6 0x4341e641df8f9e 0x86a086c40f0832 0x13a43d484a10daa) (w 0x65c3a78323122e 0xbec2fb872908b2 0xfb42f38444832f 0x21c59a83d107a6)) (q (w 0xe640868197014a 0x1a945c1410d8c6e 0x94c38e8913014e 0x1d6c10d80190f52) (w 0x4343e4854d03d2 0x248c3e087cb04b6 0x1f3c17d85f7005a 0x239a086c1df0f9a)))) (q (q (q (w 0x20dc29c81e31412 0x18842a9802d0f96 0x26cc31e81490baa 0x1c4c38a88d110b6) (w 0x27ec05280a70152 0xbec2fb86a10c92 0x4940ef810d0f9a 0x1f3a086c7cf03ea)) (q (w 0x1f340c287d3020a 0x1f3c086812f049e 0x1f3a086c12503ea 0x18842bb419786fe) (w 0x216c31e8a2b0baa 0x1c54304853911a2 0x2a42a987cb0e26 0x19244fd8923014e))) (q (q (w 0x17dc01680270d42 0x1f3c0cb87cd05f6 0x65e086812503ea 0x8fc2ce89050dc5) (w 0x1eec1c484d70492 0x19e41a581e7025a 0x8540c287d30f86 0x4bc09187cd049e)) (q (w 0x4940868197023a 0x1ee43e7802d03ea 0x2e7c1c5410d8f8e 0x12ac07f411d8966) (w 0x15542a988d110d2 0x8bc4fd89090e26 0x217c19583210c3e 0x48e14c810c81ff))))) (q (q (q (q (w 0x4343e78b4b0f85 0x1f043aa89e8824b 0x1f3c086802d0f96 0x9c3e681250246) (w 0x44c004412d8f9e 0x312c00e8407010e 0x13ac2798ae30912 0x184c0b384290786)) (q (w 0x8bc31b847f0732 0x1f4c3e485750a72 0x93c3048b2305f6 0x4343e781f50c7e) (w 0x760968123024a 0x101c00d81130175 0x2df41e6808707ae 0x10a427584f30912))) (q (q (w 0x6e23f83990c26 0x1f3a00ec01d0f99 0xe8c07f40bb9696 0x10a41e180450fd6) (w 0x11fc1cc801b0cee 0x18dc00a87dd0c26 0x2ec12b87db05e2 0x4b429c8123021a)) (q (w 0xb400e87e30fca 0x1441eb401b8f9e 0x125c3e8401d8906 0x2205dc01b008b) (w 0x22da07fc05900a6 0x3fc1e483fd075e 0x18e016839900c6 0x1cc1eb842115b1)))) (q (q (q (w 0x1cc0d083fc80e7 0x6c016801500b6 0x3f2039c7cf0176 0x19c3db84190466) (w 0x14c43dd848500e6 0xbc403187c90a9a 0x543e380f7049e 0x18e05d87cf0036)) (q (w 0x93c03181270f81 0x3c43e7802701ee 0x18e3e380bb0036 0x128c039c1050fa5) (w 0x1c1c22a829481ef 0x5f408287d303f2 0xe7c12785390c12 0x2ec3e287cf01ee))) (q (q (w 0x3de03180150f8e 0x301c04c805100cd 0x22dc24a8087014a 0x2c8c31b87c90732) (w 0x2ec00d806301ee 0x6e00d848d0f9a 0x1464048ae70fa1 0x96c13b8c3b0d59)) (q (w 0x1eec62b87d080c7 0x26600187c8810f 0x2ee3e78ad70035 0x3de3e781570035) (w 0x3f62d183770f85 0x4163e7831b0035 0x3f63e780fd0035 0x2ec3e882f10411))))))) (q (q (q (q (q (q (w 0x1f1c04c83030bf2 0x1f3c3e980fd0036 0x41205dc0150f8a 0x2f5a05dc0bb09c6) (w 0x195c5ea88cf002e 0x1c8c47588e90f46 0xc2c3d78b0514da 0x54427c8535126e)) (q (w 0x2642fb861f05e2 0x1f1400d84a301ee 0x1f2c07e80bb002a 0xc6c3e987cf005a) (w 0x1f3c54e801b0f9e 0x6c460440158036 0x17cc1ba401b8442 0x2ee3c6885b002a))) (q (q (w 0xd628d80350a39 0xb6207bc18b0549 0x7040de816d0bd2 0x64c0f581f1043e) (w 0xbe42ac875281fb 0x7ec6314105802a 0x1b7c51682d103fe 0x18443c588690f2e)) (q (w 0x187c00a85f30bf6 0x1bcc20c8234821b 0x157c37085a90b56 0x134c26681088227) (w 0x25e40b941099466 0x5d424e8a9e8247 0x244c19386db0156 0x2ae3c588690f2e)))) (q (q (q (w 0x462092c6f70011 0x2ed436b840b09a6 0x194c2ea83f48233 0x49e1938a9b0446) (w 0x147c096c57f0751 0x1b44374872b006a 0x8c01741578dc2 0x5e4050864c805f)) (q (w 0x122425e40a18b02 0x5b609d81678626 0x2ca04fc53d013d 0x2ce00a854d0a7a) (w 0x21a416d824d12b9 0x1e343c58a4310b6 0x17cc29b8c6d0c22 0x5e630f80150bf6))) (q (q (w 0x6160018acf15c5 0x62e27d83990f49 0x202a091c3b10245 0x15045db87f31942) (w 0x212c03b80ec832f 0x1f8424e8151021a 0x17ec06b819911e6 0x1e2c4348797122e)) (q (w 0x1bb20d0c015032e 0x1ba42ab88d314b6 0x4340e9807701da 0x6843f981b182a2) (w 0x245c3c6861f0bf6 0x65c3c588690f2e 0x6c440541a1802a 0x1e3430f85fb0342))))) (q (q (q (q (w 0x1e2c4348797122e 0x5ba0cbc015032e 0x5be59d84fb1292 0x6862e885d905b5) (w 0xc0848c450d89 0x1f4c31b87cd010e 0x16f43e380150046 0x4246228610810f)) (q (w 0x1f4c2fd85f30006 0x23240d8c0150046 0x1f4c3dc8ba70f46 0x18a0dec0150046) (w 0x23440198783012a 0x13e43c48913122e 0x1f2c62287970f16 0x26400181090362))) (q (q (w 0x3c409e87c104b6 0x1f342fd85f3037a 0x5401187d30c3e 0x81a04ac0870f86) (w 0x1f4c07e87c104b6 0x1eec3e380150046 0x3f462286b881fb 0x1f4c30f85fb0be6)) (q (w 0x1f3400180150046 0x25404387c30b7a 0x10ac20f806c810f 0x152c2ab85bf060a) (w 0x1c7c4fc86390ae6 0x2344434817b094a 0x1e2c04884f910b6 0x1f043e58c450f1a)))) (q (q (q (w 0x17cc09e81090362 0x8c3e9861f0bf6 0xba417c80150f8a 0x1f0c0f582fb0f72) (w 0x1b6001809905e2 0x1bc05780df127d 0x55c00487b7149a 0x1b1c468830703ba)) (q (w 0x1f04070831d0676 0x21344a287970f16 0x1f2c62284f90c22 0x1f0c2fd85f301fa) (w 0x12a407980030132 0x8c3e987c70f76 0x1f1c03680150f8a 0xbc417482f905be))) (q (q (w 0x16f404382fb0f72 0x2e4a036c7cd0f8a 0x26bc08487c1188a 0x1f4c2fd85f30006) (w 0x1eec02e80150046 0x5401187d30056 0x16f43e884970f8e 0xae3e287cd00da)) (q (w 0x1a7c00081551821 0x29c01986ad0296 0x244c48b88d10152 0x1e2c3c984f90f12) (w 0x6c43e58c450f2e 0x17cc04c80030212 0x1f1401187d30bf6 0x1ee4080825b002a)))))) (q (q (q (q (q (w 0x1f0c03f87c10f9a 0x8c03687d10056 0x17a000c0150f8a 0xe1c39083430ace) (w 0x121c09a812107ae 0x8c00084990622 0x1a1c0f580150f8a 0x1b43e8802b0f86)) (q (w 0x1c8450940018f9a 0x1ab40ed831680bf 0x245c43481810306 0x1e2c14780a9014e) (w 0x311430887890f2e 0x264001805f0f96 0x12a42fd85f30f72 0x5401187d30672))) (q (q (w 0x1f0400087bb092e 0x1f0c0f5807f0d0e 0x1f4400a80230056 0x1f3403685bd0f8e) (w 0x4b44e540018f8a 0x3fc0e1817514a6 0x524393869f011e 0x52c0f786e10dca)) (q (w 0x245c46880330402 0x1e2c3c984f91226 0x6c43e58c450f2e 0x8c3e985f30212) (w 0x1f240f580150f8a 0x269417b82e704b6 0x1fc3e082df0f9a 0x43dc82ef0f86)))) (q (q (q (w 0x1f14011806d0fa2 0x2fc372402b802a 0x245c0c0806b0402 0x18443cb828f1226) (w 0xce402f87cb188a 0x96c01587bb0952 0x1a1c4d287c10f92 0xbdc3e181eb00fe)) (q (w 0x17cc3dc82e705de 0x5401187d30bf6 0x1b42de87c70fa2 0x416f87c50f9a) (w 0x603687d1092e 0x1844015c1091879 0x17cc5d387a31192 0x1f1401187d30bf6))) (q (q (w 0x17e00085a3002a 0x134c03483970011 0x120c509839b1546 0x1e22036c43f089e) (w 0x1f0403680a50056 0x17c3e880cf135e 0x42d180150f8a 0xac00a405f8f72)) (q (w 0xae00085a30f8a 0x23440a783ef1425 0x17ec2f986110f16 0x152c1f0406f802a) (w 0x4c59e841305a6 0x1bc3e4811302b6 0x1a8c37086c90e4e 0x4243e585750296))))) (q (q (q (q (w 0x23443be889b0292 0x1e2c3c98913122e 0xac30887970f1a 0x1b43e080a504b6) (w 0x17ec2f980cf135e 0x543e280230fa6 0xd4c3e387d10002 0xbec17382ef05ee)) (q (w 0x1f12009c7b900be 0x13ec046402b8b7a 0x2cc0bc87c90f96 0x1eec21f80010b46) (w 0x5401187d30026 0x6ca02fc7c50f72 0x2cfc1e2845f1866 0x284c02c839b1546))) (q (q (w 0x7c4535807b0906 0x1f0c00085a3022e 0x33c3e8843f17ce 0x1eec01587c700be) (w 0x5401187d30026 0x184202cc7c50f72 0x215c5b3878b117a 0x2f4002806b0c56)) (q (w 0x1f0419c85fb0be6 0x1eec00a80230fa6 0x1f2c61e8114800b 0x1643e0800516d2) (w 0x4c3dd80010b46 0x543e280230fa6 0x1663e281990027 0x1b5c19c88bd0b05)))) (q (q (q (w 0x221c4b987c1017a 0x2a2407f844712f2 0x17cc4ba83b10852 0x5401187d30bf6) (w 0x1643dd80010b46 0x5e4248405f8f8a 0x8c3e9805f0f96 0x4c00080150f8a)) (q (w 0x315202fc0590f76 0x21a456d865310fe 0x22f42b986110f16 0x64c4b385e90a5a) (w 0x17ec2f987c11106 0x1f1c25480010b46 0x1f4c02c87bb00be 0xec428b80150046))) (q (q (w 0xa74361406b8f8a 0x2ea42b981751416 0xce400a85fb176a 0x5d46108a0a80df) (w 0x18443c5828f10d2 0x1ac19c806f117a 0x168c2fd85f30762 0x17c3e384a90002)) (q (w 0x8c3e980590f76 0x11202fc0150f8a 0x1f4c02f87cb02f2 0x400a87c50046) (w 0x602c87bb0026 0x22009c26d0631 0x3fc5c689dd0736 0x64c01b8012808b)))))))) (q (q (q (q (q (q (w 0x2e0438483d68027 0x4ac3db847f00b6 0x1f4402280130f82 0x4e00a80010222) (w 0xde202ccbef0235 0x40402c87c30026 0x1f1c00084510222 0x64c54c8ae28027)) (q (w 0x4c3dd876f0f82 0x4443e880150f8e 0x400a84690002 0x7f424a81448027) (w 0x26b456783d7165e 0x298c33d820d148e 0x1f4c61f805f8006 0x400a81110026))) (q (q (w 0xec4ec87c28027 0x17cc308878d10b6 0x1ae00a86cf0bfe 0x1f0c17881cf00c5) (w 0x96c4c3803300b2 0x187c12f806b0f82 0x13e4367835f0b46 0x1e5c48b89130132)) (q (w 0x21a4468878d10b6 0x1f1c0b086110f16 0x542ff85f308a2 0xcc0c287d28067) (w 0x400a87c706be 0x423480130f96 0x15ac0924013802a 0xb74158847f13ca)))) (q (q (q (w 0x2172019c4fb016a 0xb2c178857310fe 0x1f2445e854d01ba 0xd7c2f9864b0066) (w 0x436780710512 0x64c00987cd002a 0x1f4c0d28ae28067 0xd2019c1930066)) (q (w 0x143405d84f70d76 0x152c2a687c90732 0x187c2ba82db0596 0xa2436787cd18da) (w 0x23443c6885b0f96 0xcc61e86110f16 0x42ff85f30026 0xbc418f4035802a))) (q (q (w 0xf345b580fe80b3 0x11fc0988429014a 0x1f3402c87c90732 0x18443c686cf0026) (w 0x5400085ff0be6 0x2e74276866a80b3 0xbec18f87c90732 0x51c12084290f72)) (q (w 0x1643e1867f18fe 0x1f34367807108a2 0xcc61e86110f1a 0x42ff85f30026) (w 0xce01a87d3002a 0x54000835f0315 0x18e17d8378806b 0xd43e488bd0556))))) (q (q (q (q (w 0x1b3c00987cd0bfe 0x86201ac001002a 0x18945a1814b1486 0x1b3c636861f1286) (w 0x1e5c489879304b6 0x18443c5886911a2 0x1ae00a85ff0be6 0x1f0c0a381410395)) (q (w 0x1ac3e986cf00b2 0xd43e58015187a 0x1f343e380330f82 0x423480010026) (w 0x316449b4001802a 0x1504308878d091a 0x17fc00085f30132 0x5404187c50d9e))) (q (q (w 0xe640b740138f8e 0x9ec3e4847f0852 0x1b3c00080130f9a 0x5404187c50bfe) (w 0x30d41f940338f8e 0x31b411880ed0036 0x150c2f9861f02f2 0x1e2c43488d10dbe)) (q (w 0x245c3c6885b0342 0x2ec23f84290f2e 0x2ef413d87c90732 0x1b3c2ff80130f9a) (w 0x5404180010f8a 0x6e01987cb0f8e 0x17cc0e68c7b0115 0x216c0d0878b11a2)))) (q (q (q (w 0x1f2c05d89170f1a 0xbc4643801b0066 0x2ef43cb871d0f86 0x436785ff0f9a) (w 0x4c00a80830f8a 0xd7c3e1822b01ce 0x2ef43cb87c70e3a 0x1b3c00987cd0bfe)) (q (w 0x5400080830f8a 0xbec2f9863c8067 0x1f4c0a381410f72 0x216c3e380330036) (w 0x1f342ff8bbd0f1a 0x20c3e286cf0026 0x2d8a01ac0150002 0xd202cc0150be6))) (q (q (w 0x1ee417d80590bb2 0x1f4c01981470282 0x216c3cb89170036 0x1f241cc8bbd0f1a) (w 0x400987cd04f6 0x20c3e285ff0d9e 0x16200dc7c7002a 0xe6400d825b00c6)) (q (w 0x1e343e4891710b6 0x1f345de827b0f2e 0x1f142ff86cf0026 0x5400087c70106) (w 0xeec11382388027 0x1d4436f86ef0312 0x1b4435186f10f2a 0x216c082810d0dc2)))))) (q (q (w 0x1e5c48b80770f1a 0x4c2548c4102a2 0x1504308878b10d2 0x542fd80010be6) (w 0x5d406880e88037 0x5c0d7800907f6 0x2f541c780110016 0x65c2ab84a90036)) (q (w 0x10fc13881d314d6 0x1e2c43487570dbe 0x1bac3928013174e 0x1e5c48b8077021a) (w 0x1e3442d810502a2 0x17cc3e485410c22 0x8c3e985fb0002 0x5c289002a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,1974501),(2,72543482096571449659809845),(3,9187446923794593243177),(5,8412683672145143660597),(6,113945538607230190979817513),(9,786485),(10,983093),(14,1139522869065293959),(15,14429528197),(16,100609676443681),(17,17114521721),(18,1121514516997251124),(19,16711606312),(21,1843286),(22,2040039),(23,118205956694112),(24,631416521285304317371212767284),(27,105015642398841),(29,1013416031312355440),(30,125908041629748),(31,864778000343506977),(32,14362271799),(33,123155906043937),(34,1085494518889988136),(35,114362363994247),(36,111225787599531549271793705),(38,589389166474103328806637365904826488397853),(39,81073589989720068),(40,9187307311102673289270),(41,9195020328),(42,38388006967746293205229647),(43,9799082121),(45,9731907624),(46,123155771826209),(47,9408974517204623826984),(48,1032474635974962230622274428945),(50,631416521322206814367086944308),(51,123154966519841),(52,118211392823431),(54,1139528916916232340),(55,571997517085690586701435936799),(57,16711139392),(58,1711436585461653564),(62,71939277558301698171461791),(63,9372085506265330950256),(64,111230030490280091118739497),(66,38388006967746293205286953),(68,869298644212678696),(72,38387896246749454301323311),(73,314473646385435442613838282814),(75,113945095885355379520225302),(76,1974372),(77,8449478081103512387636),(78,127008962437172),(79,38388007003782237855252581),(80,7748766872050815107021541919285289),(81,69288544861295081010196374270941397021),(85,933476613020251206353456390197),(86,127008761217159),(88,10000425012),(91,10537312308),(92,10000310324),(96,15369773108),(97,8523224521151400173608),(98,75263528333258758328188980),(99,2089303610390289922561633939619871),(101,1693419987324936247),(103,1679484),(109,38387896287281850947977286),(114,9408979025201760682172),(117,8080642276071874658451),(119,123708212650024),(122,130857386958888),(123,7010591510958326538280),(124,125908510883892),(127,9799016488),(129,1148550411231813822),(131,38387564200851427920691238),(133,10537082967),(135,115463853326531619520241686),(139,12953575607),(140,5152326320370296930123531448213654),(142,23386178469684169463282470294964488780612375339062),(143,945894393560854487196821544998),(145,9372026980363983839415),(147,4259929638372667833710016636481907523613737004),(156,1153061707439128592),(159,869295894159401012),(163,140202833617056),(174,95118829191208),(175,314473646569839811512787795999),(177,90718635196456),(178,125905154768936),(179,140752589160607),(180,455615737116792050061920739380),(181,1022420481855356980),(182,140752589430943),(184,1026915284114505769),(185,9372026980363983839378),(188,4686036006804967039007),(191,136901613223976),(194,140204645949665),(195,1031425481684066356),(198,96218475716648),(199,628946084324585538524833447976),(200,100616522227752),(201,127005875298344),(202,127004801294376),(204,14429708445),(205,17114800240),(206,819750800901324841),(207,1035923583015108649),(209,11363649243207575085076),(211,8892159400976323084328),(212,1693419988264484965),(213,11806488217657465503775),(214,8120885276),(218,97317987590184),(219,38388006967746293205024828),(220,38388006967746293205286972),(221,101716033871912),(223,472950223541218124266982146088),(226,8449437548705657290792),(227,828759099600601128),(228,314474553079777626238512078879),(232,106114751782952),(235,16980303902),(240,139101174472756),(242,1040449725516734599),(245,132504104607784),(246,16980304031),(249,106115287646248),(251,1031427681042202664),(258,16980582526),(263,101717106917416),(265,1116998273120780329),(278,11806479192864413949969),(289,16710533160),(291,77378373754336014173110312),(295,2039910),(304,1819484489450373164),(305,1396163716931960851),(306,12282388532),(307,12550823988),(308,12013690932),(311,1148557009912447198),(313,16643792983),(318,101715899752500),(319,846777896962129972),(320,846777896961998900),(321,828760198978109492),(323,846777896022474804),(326,1396149973036613654),(327,13909417040410885677094),(330,93696104915636158239940630),(332,15100510328),(334,3137847),(337,77077913200374782172201012),(343,274853519207739438184538759212),(345,136901614297140),(346,14429528199),(348,37783101282017119312281629),(349,21104030026474908230729115608531378217),(350,136902151184436),(351,314474553190503138225136902185),(355,1022603457747123634779745738814),(356,314473344338429959794820833318),(358,7932928714643803881604),(362,8523364151434700537988),(374,57128534202866953104949288),(377,113948010570021857602674729),(383,126035128889807458127020068),(384,7647018130938571280943393435738153),(385,16710549544),(388,106115556941876),(391,89464680079549716725309476),(394,139100905906228),(409,13134644792563942072388),(414,9445881516151394803902),(418,140200686117036),(419,968374534258720808),(420,35737752207393),(423,9298240002969432629444),(425,1843324),(426,140200551743647),(427,111225344864159682557124625),(429,41875347296849817537852971886221623337),(430,846777896961876020),(431,16979533911),(432,7084378487251285475380),(434,93700237387129035210088470),(435,792336938111085706143752126505),(436,16712081534),(439,309519165702284252952962400288),(443,16711688304),(446,16845930644),(458,101709120962600),(476,17114521757),(478,13909417049207180025878),(487,224306412503116),(493,8377402724799867251619418779992086),(494,122060220588179),(497,13758939272),(507,13208332683068297371689),(531,1121500773102043188),(532,15101280465),(542,936856484767137927),(549,1121499673590276148),(553,124826276857168574034927678),(555,108202919607636519708975187),(557,846777897297674292),(565,1121499673590530100),(567,15827855906080488570906),(569,1121496923536261172),(570,1148524020133707828),(574,14429708340),(576,828760199582089268),(591,1824027674583752780),(602,8855464044823222714428),(606,123710025072799),(607,208915598770227),(623,38387564200851425974476841),(642,37783101313542316703875101),(647,828760199649271860),(652,9445602261633114185780),(659,1121500773101920308),(680,9408979020801700782132),(689,14429495348),(701,10000318516),(706,38085258954455229361668140),(709,106115287662644),(716,1148541613930717359),(734,1843415),(747,14093884498193834369086),(751,127243944051482240049889330),(778,140754199961652),(779,8892344059559383654452),(785,14020088509751603241019),(787,1148557009911996468),(793,13154541620),(799,17114603640),(801,103366442246196),(802,1148524020133584948),(846,216055242866692),(849,213858904293420),(850,51509674140275880401838574466934915076),(851,16710549556),(852,131951059410985),(858,38388006967746293205024816),(859,314474552710671593135073992736),(862,115758484614792717451845673),(865,11437512784544503603238),(871,8322490455),(875,9372026980363983839438),(876,314470925933374899175100301343),(879,3547433),(880,216057927548972),(883,38388006895676051696115741),(884,222105241501740),(885,224854020571180),(886,222657145061452),(891,137454121574547),(892,76775054691294902970728598),(898,38387453524891682856165414),(902,89464975227449398050234376),(910,3547457),(919,38388006967746293204910118),(921,38388006967746293205008422),(922,299617157098853693286259228704),(923,14362288225),(925,15034138745),(929,314473344264642967556124311583),(932,117659958976631),(936,3514721),(939,3416421),(942,9372081033455855206592),(943,552159645380695914853813379110),(945,3449191),(946,3481959),(957,12806838612010885612508980955986943638000853054752421562335264),(958,3481969),(962,38388006967745192753815583),(963,77078282130749906077515828),(973,299616552193046385068060434461),(1003,138553766912117),(1021,38388006967746293205090369),(1027,136353804632183),(1059,11806208974138932191261),(1064,287236245327382478658266857508),(1067,3383607),(1068,14093884498192760234015),(1069,3416445),(1076,3383679),(1082,9150310206077084893214),(1086,7932847631706153353351),(1091,127008023134358),(1094,139104932602040),(1095,122060220391559),(1109,118210855846020),(1115,1687709),(1117,118211594150023),(1118,131956697145449),(1121,140200551833772),(1122,38388006850631808615448607),(1126,106115557081140),(1128,3383655),(1129,14093884494344469831742),(1131,2072604),(1134,314474553079777614144353992736),(1139,8855464076159572877366),(1142,37783433390982034291671069),(1146,136901613240372),(1147,11437553318590417354790),(1155,309521886338974364513270726688),(1161,3547447),(1162,38387564200847577683779625),(1163,3547445),(1174,1720444882952634419),(1186,4686036011203080994878),(1198,14093884496544566927454),(1199,314470926191642825358326612016),(1201,136904298733751),(1202,1144019871287582878),(1204,117658348609669),(1211,118210788761747),(1212,118210789040275),(1217,855785096552194183),(1219,14093884498192089145375),(1239,139102650818719),(1240,1720444884026351671),(1244,1135012671898640540),(1252,2576145825245948775514051426197536),(1257,132506252263560),(1258,314471832996706020120186093616),(1264,9298194926832661831741),(1272,108203546837467422882455593),(1274,111225344864159682825822285),(1277,11806425149670160670752),(1280,1396163717401862163),(1281,1117018059497611305),(1282,287234733911821991750637264932),(1289,2072782),(1290,17114833111),(1292,314465182133594509408584589334),(1295,13208440776058035019846),(1298,14020097521898996146236),(1301,1711436585662636061),(1305,15503966423),(1306,86867257516055),(1315,1148550411634614465),(1324,118203875909655),(1327,9298167939327006572692),(1333,118211594346631),(1339,15237582613718174720022),(1344,37783433336941040001228877),(1346,14094540948),(1348,127008023117960),(1349,122060220710935),(1353,8191322758107861598354),(1354,9445881514501657575622),(1356,132506654990502),(1357,14093884496544365289527),(1358,17114800369),(1361,119861197504711),(1368,114362498031749),(1370,122609439654024),(1372,3991974965117418987556907012616739429971992582),(1374,15532901661179784798246),(1381,1711436586065731685),(1386,16711606324),(1387,16980582641),(1393,1843406),(1394,12986944728737593425937),(1403,14093884491596093440062),(1415,314473646385435442613838397520),(1420,314470925933374897526504087590),(1428,132506655146191),(1433,14020097521899197177885),(1434,15369650324),(1439,118211594543254),(1442,14093884498192558989367),(1446,16712081633),(1447,14899929286),(1448,11806353092075787255839),(1459,15369691284),(1460,15503909014),(1474,1004416529646256264),(1477,1153054011261837361),(1491,1711437685778194461),(1492,127008962699430),(1493,124826276857168573564903465),(1498,130857387729111),(1501,138554371768492),(1502,13872514559911377379369),(1504,16980582625),(1508,16980582593),(1514,13134545706772720951337),(1517,136354877857879),(1523,4685909879623765975069),(1525,108202919607636518030991401),(1527,106113677393950),(1529,111225344855152482161532969),(1535,11806479219254303629329),(1539,10537312390),(1543,122060220391581),(1549,517497323985521333182413652016),(1550,13577312604388730724400),(1551,1148555357825917087),(1561,14631444625),(1563,85768417058849),(1564,7637672709877039988872),(1569,1697926886896574565),(1570,126459139006569),(1574,16980574295),(1593,111225344855152483302187025),(1602,120410952949910),(1607,138553499181212),(1609,15238014977424344145942),(1610,20771662180299868307491892001707434025),(1621,127008023027895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4642c81990f75 0x1ee400580178f82 0x1e3442d8013174e 0x1504308878b10d2) (w 0x17ec00085f30f92 0x543e280230fa6 0x1eec5f388d68017 0x4c03f89af0f86)) (q (w 0x6e00a80230fa6 0x125c055804d0f71 0x1f0400687cb0762 0x150430887970036) (w 0x1f4c2fd80010be6 0x2c3e880150046 0x1f3400187c50f92 0x2c23480128017))) (q (q (w 0x168c091400b802a 0x3600a800b0046 0x5e424e8c0f0f75 0x187c00687cb12ba) (w 0x310c3e4878b10d2 0x1e3442d8ba70f72 0x150c2f985fb0c22 0x8c3e980010016)) (q (w 0x2e9c3dc8017002a 0x21a43c6885b0026 0x1f4c2fd86110f16 0x2c2a185f30046) (w 0x2e1200bc001002a 0xb5424184dd003e 0x32ac51989af12f2 0x4c27183b1087e)))) (q (q (q (w 0x5c3e880150046 0x120c61983c28037 0x15d41c683a30102 0x6c3e58bd5143e) (w 0x1d5c2d180130f92 0x1df43c588d10f1a 0x1f4c2fd86110f26 0x2c2a185f30046)) (q (w 0x5c3e88001002a 0x30cc55880088037 0x120c00e8aa312ee 0x2042498b670732) (w 0x6c00687cb0aea 0x1e4c3be85a30026 0x8c3e985fb0c22 0x5400585430be6))) (q (q (w 0x1f1400b87d10002 0x125c0368004801b 0x2c2d1849316d2 0x343e280170fa2) (w 0x1e5c48b81a3014a 0x8c3e985fb0c22 0x2c2a185f30f8a 0x343e08001002a)) (q (w 0x35418e8118800b 0x2040ce86c3026e 0x15cc2cb81750f86 0x2ea436b80ab0f76) (w 0x143e4806f176a 0x244c2d180130762 0x18443c9877d0f2e 0x1f1401187d30bf6))))) (q (q (q (q (w 0x5400585430be6 0x1600687c10002 0x15d45d58a590a41 0x143e5817d052a) (w 0x244c468800d0f82 0x17ec30887970f16 0x17cc3e280230fa6 0x400a800b0a86)) (q (w 0x600a801308d2 0xf2002c0fb1871 0x427d8399069e 0x1b5c05b8c8e8017) (w 0x3600085bd16ce 0x3e41d980530791 0xb1a009c0010732 0xc9c3c583bd017a))) (q (q (w 0x4c3e240158aea 0x5e3e8835f0027 0x83c132816505d9 0x257a00dc00103ee) (w 0x10642ba83390952 0x1aa43db87cb0f76 0x742a1817300d2 0x1f343e380b11426)) (q (w 0x16f45b3839901f2 0x13fc3e98099019e 0x7600080230fa2 0xe6407c84fb0159) (w 0x42a1853b1072 0x5e00e8016803f 0x10fc3e08a6b01f1 0x1f1400b801d8002)))) (q (q (q (w 0x90a00bc7d106be 0xad41e440338002 0x41cc80f90766 0x13600382cc806b) (w 0x1a9a00bc0170f9d 0xb43e584a3122a 0xaf444640598002 0xc3e680590f86)) (q (w 0x2f043e387c50066 0x401a87d1002e 0x5e3e88017040a 0x1f1c02cc0010181) (w 0x4c3e7846900c7 0xbd409786b68027 0x3600687ca80d7 0xa4a005c00b0f95))) (q (q (w 0x12741d185dd1516 0x15d45d58beb0a3a 0x23443cb891302fa 0x343038bbd0f16) (w 0x1f1400187cd003e 0x3632580170c6e 0x150c0be8575023d 0x2ef43c5886911a2)) (q (w 0xc3e6800b0c0e 0x18dc00987cf001a 0x8c39d400b802e 0x1f3c00587d3001b) (w 0x324027400b80b2 0x1ee41d1822d012e 0x12c007848d078a 0x1c74117830f0e1a)))))) (q (q (q (q (q (w 0x1e5c48982630dbe 0x1f140be8601177a 0x982007c7d30046 0x4e146829102ee) (w 0x4c19783350dd5 0xa0a009c3cf0dda 0x4fa00fc2690162 0x7a025c00103e6)) (q (w 0x64400d401f8002 0x1f0410781c50af6 0x743e2401b8002 0x2c3e0401d8016) (w 0x260c21e809a809f 0x162c0c38009008e 0x18cc214848d06b6 0xdc1cc847f0f9a))) (q (q (w 0x13fc23487c70132 0x6c00b85ef0c6e 0x13c0008265013a 0x2e3e7801d0016) (w 0x1f1200dc4a902bd 0xcc005401d806a 0x14542a58504806b 0x128c48a87cc808f)) (q (w 0xc01a801d00c6 0xe005802d0f96 0x11a00ec3690015 0x2dc13e87b9186e) (w 0x1f341a785e7166a 0x18dc1cc8619007a 0xd4000800b002e 0xe0318003003a)))) (q (q (q (w 0x1f0200bc85707b5 0xaf43e140038006 0xc000800b0c32 0x7630c800a8007) (w 0x415982650099 0x2c159801c806b 0xc02001c0010006 0xc9c29d817d0ebe)) (q (w 0x7645583ca8017 0xa0a01ec00104fd 0x414040478002 0x13e00082bc809b) (w 0x2da02cc001050d 0x405840638002 0x1be00080b880db 0x562038c00104d1))) (q (q (w 0x413240778002 0x1fe000826680f7 0xc52041c00103c1 0x41ca40878002) (w 0x236000845a8117 0x109a047c00108d5 0x447a40958002 0x2660008472812f)) (q (w 0x233204dc0010895 0x423a409d8002 0x29e0008480814b 0x143a054c0010f0d) (w 0x429340ab8002 0x2be000835c815b 0x11f2058c0010aa1 0x42b140b38002))))) (q (q (q (q (w 0x2de000857a816b 0x189a05cc0010b15 0x430a40bb8002 0x3060008642817f) (w 0xd82064c0010c89 0x40b440cf8002 0x37e0008ad481bb 0xc2070c0010565)) (q (w 0x428c40318002 0x3a6000830881cf 0x185a032c00100c9 0x405140ed8002) (w 0x3ce000817e8147 0x31207cc00103e5 0x40b540c58002 0x3f6000816281f7))) (q (q (w 0x83a010c0010041 0x40ae41018002 0x4260008246820b 0x69a086c0010545) (w 0x41a341118002 0x22600080888227 0xd22012c0010049 0x41ad41158002)) (q (w 0x46602983ca8003 0x1ba208dc0f901d9 0x67a08fc2290442 0x2b9411b41219372) (w 0x234c2bf86ed0de6 0x60409386e90dc2 0xb8c46888690ea2 0x1e2c3ca828f03b2)))) (q (q (q (w 0x32c3a184a90f36 0x84c3dc83270be2 0x1f3c3e48c450f76 0x145c24b803f0f82) (w 0x71a091c0030c06 0xb7c0ba80c101fe 0x1e6c10e800b051e 0x17c43a180cb0952)) (q (w 0x31143dd87b9064e 0x48c3e087cf0f92 0x180c28b8497007e 0x2042005c7c30006) (w 0x2a2201fc5fb0c0e 0x284c20f8a990376 0x48e109800b0f96 0x1c7445b8b8b0355))) (q (q (w 0x23b43da8c450f72 0x1a4c30f8859128a 0x17c425481230fa2 0x1f3c3e487bb064e) (w 0xc32587c10f86 0x4962fa8b328247 0x18c45b80fb1651 0x6c62287b905be)) (q (w 0x17c430f894511da 0x6e00184a90f92 0x8742a080530185 0x3045a880cb0012) (w 0x29dc16f87130f16 0x1f2c44380bd1432 0x2d400d87d10016 0x1eec19380430952))))))) (q (q (q (q (q (q (w 0x1f043e187cf0f92 0xc21f803f0246 0x2e3e387c50f9a 0x6e05a888f0011) (w 0x187c47681990f71 0x1f242f881ed0fa2 0x1f3c3e08003064e 0x1f1c00587c30f8a)) (q (w 0x34437c83dc8017 0x192c05a8a6b0012 0x2bc004403f887e 0x2dc52f40438182) (w 0x32144d781991176 0xfe01f843f01ae 0x2be03780fd008d 0x2e3e2803f0015))) (q (q (w 0x324a061c0b50011 0x1f2c5b48a33017a 0x22f4065878b002a 0x1f0400187c90b46) (w 0x1f0c3e287cf0016 0x752005c7c5007e 0xad40e34015820a 0x1fc0ea81d1031a)) (q (w 0x3f4060804d0012 0x18c02580e9020a 0x10fc549403f81f2 0x7b407c80830182) (w 0x2d44558a13156a 0x1f4404180c101fe 0x1a1c084404b81f2 0x162065c08303d6)))) (q (q (q (w 0x30405b800901fa 0x35c089804a81af 0x12e07c87d10106 0xb7c06080ff0039) (w 0x1ebc207885b0c7a 0x2d430f88590dce 0x13341f183d6803b 0x3fc455801b00d2)) (q (w 0x6e05a80c101ae 0x2452f807101d5 0x21f2034c43f016e 0x14c06a818d00f2) (w 0x3e400d809d00d2 0x2d40258637007e 0x44c04480428037 0x1eea03cc0f900f6))) (q (q (w 0x17c407c801b003a 0x12c01f87b90f92 0x2c00180790f82 0x443e8401b8f8e) (w 0x1e2c43487b9092e 0x17c42fd85410c22 0x1f2a008c0030f92 0xb2405e817d16d2)) (q (w 0x244c2548339021e 0x18443c588690f2e 0x15040eb801d8bf6 0xfe00187c90be2) (w 0xfdc27c80a11571 0x223c0f2849d0f96 0x10fc05a80690052 0x18443c5886911a2))))) (q (q (q (q (w 0x15642f885fb0a82 0x1f4430f86391456 0x3c400e87bb007e 0x18443c6885b0022) (w 0x1f242a085f10bf6 0x34406140118006 0x1ec08b82a701b2 0x2c00887c10172)) (q (w 0x1f3c3e287c70036 0xd92008c0330017 0x1f443dd8b45053a 0x186401687c3012e) (w 0x2cc5518b4f093a 0x2a1424284970022 0x22dc59f80bd00c6 0x1f0200dc00b087e))) (q (q (w 0x1f443e587b900d6 0x2d401a802d0f86 0x1f3200ec00b0022 0x6c00e802995ae) (w 0xb3200dc00b06ee 0x5c200ec07b004a 0x6c3e3402592ca 0x1e003801c8037)) (q (w 0x137c3e5401d81c2 0xd600187c30f92 0x1c1201fc0070f81 0xb401a404b82fa) (w 0x1a404b803e80d3 0xfe00580110036 0x214397849f023d 0x26c407386850fa2)))) (q (q (q (w 0x1ecc3dd89f50102 0x23443b286d90eee 0x14d44f8857502fa 0x13c2d187c9049e) (w 0x1c40540698006 0x4401f8069009e 0x1ae001801b0016 0x187c2fa88e71929)) (q (w 0x15d430185a31026 0x13c03580070006 0x6c01f8bc900d2 0x2032035c00b0022) (w 0x13c034806b000e 0x44005802d007e 0x1e3e287c70036 0x1c005cc4d0fa1))) (q (q (w 0x6e13980068023 0xc3e481250f71 0x1a6019801a807f 0x24b2035c0df0f81) (w 0xa3447b84550d7a 0x1f2203cc17d064e 0x29c0b840818006 0x6c01487d08107)) (q (w 0x1ec323804c8053 0x1e2026c0bf01c2 0x1f243e584f90a6a 0x2d143da89130006) (w 0x1c251806b005a 0x1f0c014801b00d2 0xa41bb801a8053 0xf2c10e8c1a8053)))))) (q (q (q (q (q (w 0x287c02d83a3038e 0x1ec41ab87630f6e 0x114c57b81750eee 0x128c3e585751632) (w 0x1f0c19380f3005a 0x6c040824f0a62 0xa401a80070052 0x9201ac01b005a)) (q (w 0xb7c154808f01a6 0xc7408389c902ea 0x13403780b7018a 0x1f043e5811500f6) (w 0x128c228864b0f86 0xc0c0408097005a 0x1c01a87d10006 0x1d72012c01b0052))) (q (q (w 0x168c32580250c6e 0x1f42012c01b0052 0x94008804f111a 0x103c08c80d68023) (w 0x36c58782df0746 0x153404281b90a62 0x187c25187c9049e 0x4400d804f0006)) (q (w 0x1f1c0128029000e 0x1f02008c02b000f 0x122c003401b8076 0xa62468006804b) (w 0x1e3442d802b807e 0x17c43028611006b 0x44367808b0102 0xeb40dd89d2807f)))) (q (q (q (w 0xfc6228ae31532 0x1b3a01fc003000e 0x18443c6885b0056 0x4430280810be2) (w 0x1eec4c3801a8057 0xac36787c30236 0x1814308878b10d2 0x4400380810be2)) (q (w 0x2a640da85be8037 0x29c5718bbb0b12 0x114038806d003e 0x1b3c62286370862) (w 0x1c01f801b0006 0x1a00dc7cf0022 0x1b3c008401f8532 0x150430880350057))) (q (q (w 0x4430280810be2 0x1a3c0b640358036 0x3b43e1403f8426 0x1f044c387bb007e) (w 0x18443c58869000e 0x2042f8801b0a82 0xd401580110c0a 0x1c01d87c28037)) (q (w 0x6e3e780350036 0xd60018083008d 0x1f340038b4d0035 0xa9409080428037) (w 0x38403d802d015a 0x6c2ba804a8077 0xfe001880b1062 0x10e35186c900ed))))) (q (q (q (q (w 0x15342fa85750575 0x17d404f40458036 0x64021404b8a9a 0xac025801a8087) (w 0x1e1400d402b8102 0x14e401f404b8022 0x20d401688310036 0x20d401980030056)) (q (w 0x3d201fc0030056 0x192c0ca83b5031e 0x136029801b0b46 0x141c39c80190d39) (w 0x1d5c20d8a010666 0x1ebc1198a811226 0x2a6c35a80930f6a 0x187c00384e3064e))) (q (q (w 0x15d402a854d0bea 0x6c3fd83a709f2 0x1f4401f87c10022 0xac3e74019804a) (w 0x93c2988018804b 0x6601f801b004a 0x214200fc02b003d 0x6c2ba89d50086)) (q (w 0x175c05187ae807f 0xfc10e8381063a 0x12c17582fd10ea 0x3e400384e305be) (w 0x2442a685f5103a 0x187c00d88350a62 0xac4088019003e 0x115c2ef403f8006)))) (q (q (q (w 0x1e743d1828b11a2 0x28940db81b90e66 0x15d429884f9007e 0x187c00886050036) (w 0xac41a85f51022 0x35a01fc003003e 0xfc41d82df009a 0x207407c848d0fce)) (q (w 0x10e01580070032 0x2b8c1d6859700f9 0x1c24484bd09de 0x59c02680d7013a) (w 0x21a44c388750fee 0x20ec0218a250f3a 0x138c24687e7007e 0x20d400f801b000e))) (q (q (w 0x207407c80111022 0xcc00180190056 0x2064022881a807f 0xfc00c80110c0a) (w 0xc012802d003e 0x20c40e487f28087 0x13600180110036 0x13402580450fe9)) (q (w 0xfc008860502da 0x10c346802d003e 0x212021c007004a 0x1a344068051023a) (w 0x2014405802d009e 0x6401f80431022 0x4400d800709c6 0x9200cc0030056)))))))) (q (q (q (q (q (q (w 0x262013c019004e 0x27ec6038717157a 0x2404d82df1372 0x67c39787f3019a) (w 0x25405682a502ea 0x1ec29c88dd063a 0x18dc01280e1005a 0x6c11788c506c6)) (q (w 0x8400f8011004e 0x241a008c0030032 0xa401d89e1063a 0xd8c013861f0c6e) (w 0x15342fa80190042 0x9401680111062 0x46001801f0036 0x640128963000d))) (q (q (w 0x17d415f8026800f 0x4400388190a9a 0x206c001801f0036 0x940168011000e) (w 0x1f12008c7d3000f 0x1f3c00cc0110046 0x6a00fc00b0037 0x1d43e640258216)) (q (w 0x1f4c3dc82f5030a 0x6a43c6885b0c6e 0x11a43e380070a66 0x6c5ed801f004a) (w 0x6e3e780810a2e 0x1bda00fc35f0031 0x2605b80090152 0x40403d835901ed)))) (q (q (q (w 0x4140df808c804b 0xaa415280391186 0x2bc05580090322 0x26012810100f6) (w 0x3bc38e8bff0f6d 0x12d4308838d0f2e 0x1f1c02f87cd117a 0x6b417a87d708d2)) (q (w 0x6c3e5835f0fa2 0x6401188070006 0x20fa012c7cf0022 0xc00384fd0012) (w 0x6fc01c80b68013 0x230c082803d008e 0x64c15482a50022 0x1ec00d83630012))) (q (q (w 0x2601980250202 0x6e1be8c1f116d 0x42402981110689 0x19f407c810d01ae) (w 0x8c39b402583d6 0x32a013c7cf0022 0x61440b40298162 0x9c3e680250012)) (q (w 0x4401187c506be 0x20740148184804b 0x210441680110012 0x1f0a012c027004a) (w 0x9c3e340098012 0x2b2c23787a6804f 0x10ec31080e3095a 0x16403f80148053))))) (q (q (q (q (w 0xebc1e2844d01ba 0x166404e80d700a6 0x51c07c84f115c6 0x164c1d68a94802b) (w 0x543e58ae309da 0xd4c040867f028e 0x440128009004e 0xc9406340098066)) (q (w 0x66c01340158012 0x211c09c40258022 0xae00482f5045a 0xa342b9831d0679) (w 0x1f2c51a817d002e 0xac3e18a4702da 0x19ec3e0848d0f72 0x244c38e878b0016))) (q (q (w 0x17c42a086110f2e 0x16f43e285ff0f92 0xc0048a9d0f9e 0xdc0818ae2802f) (w 0x1f143e7800b002e 0x443e685bd153a 0x6c4b4400b804a 0x2ac01a80cf0736)) (q (w 0x5e004807b00c6 0xd200dc01d0011 0x4200ec969016e 0xae43dc400d801a) (w 0x285402e87d10f92 0x9600180090772 0x1a9200ac1290029 0x216c1b88263097e)))) (q (q (q (w 0x1e043bc871d1226 0x240be822f18e6 0x19402b80048057 0xf5c26b81330062) (w 0x160318485092a 0x14fc3db80670055 0x15345028153029a 0xc3e4822f0bea)) (q (w 0x14143dc402b8012 0x1534015800500ba 0x8bc00a87bb0f92 0x392002c0030012) (w 0x199c26b8355010e 0xae337862904de 0x17401585730ef5 0x1eec00287d1092e))) (q (q (w 0x1f2c0be801509f2 0x1f243e7853f005a 0x1f1c3e2822f0082 0x943e080030012) (w 0x16008800b001a 0x14fc29c802d1061 0x5600180091406 0x9660e82030b09)) (q (w 0xdba015c0bb0f9d 0xec3dc831d05ea 0x1f3c070801b002e 0xd8c01587d10f92) (w 0xc0048021045e 0x2c0028011001a 0xe34207800e800b 0x1f042a6833317e6)))))) (q (q (q (q (w 0x1e4c3ab877d0f92 0x122c3e88bbd0f1a 0x1c00485fd002a 0x1234000400d8006) (w 0x122c00687d70512 0x141b1800b0a2e 0xaba000c0030012 0xbd417f836b029a)) (q (w 0x188c60e848d0f72 0x1f243e0854d0092 0x1e4c38e885b0efa 0x1d245de87970f1a) (w 0x1f5c3e8822f002a 0x360018009003e 0x1f242a680250091 0xb9438e877d06ce))) (q (q (w 0x1cd43cb879305e6 0x8400c85ff177a 0x7c3e887d7001a 0xbc005822f002a) (w 0x1c000800509c6 0x42000c0030012 0x600280010c7e 0x4c0a682fd00c1)) (q (w 0x1edc60e85af082e 0x50c51a80290d52 0x51c33f816d17de 0x168c24687b90f86) (w 0x138c1af87d10a9a 0x1df43cb89130f1a 0x17fc01386110f26 0x5400880230f8a)))) (q (q (w 0x1f243e785f10016 0xe00180090002 0x294064813b0039 0x443e181470172) (w 0x2400087c100f6 0x1f3c01180270006 0x403940038022 0x70006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h110 h116 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2742599 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4027,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u57 Z3003 57)⟩,⟨(R Z352 u69 69),(R Z1337 u122 122),(R u110 Z2359 110),Z3301⟩,⟨Z724,Z1529,Z2554,Z3572⟩,⟨Z954,Z1653,Z2824,Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1189,(R u100 Z2044 100),(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),Z1375,Z2387,Z3322⟩,⟨Z780,Z1557,Z2619,Z3632⟩,⟨(R Z986 u81 81),(R u106 Z1758 106),(R Z2858 u117 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1217,(R u121 (R u106 Z2096 106) 121),(R (R Z3184 u46 46) u64 64)⟩,⟨Z528,Z1438,Z2414,Z3427⟩,⟨Z819,Z1580,Z2662,Z3726⟩,⟨(R Z1037 u116 116),(R u100 Z1851 100),Z2909,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨Z261,(R u57 Z1248 57),(R (R Z2219 u108 108) u123 123),Z3252⟩,⟨Z621,Z1501,Z2434,Z3517⟩,⟨Z922,Z1603,Z2790,Z3786⟩,⟨Z1102,(R Z1931 u46 46),(R u121 Z2939 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u57 Z3013 57)⟩,⟨Z401,Z1341,(R u110 (R u106 Z2366 106) 110),Z3307⟩,⟨Z749,Z1538,Z2565,Z3578⟩,⟨(R Z962 u17 17),Z1657,Z2838,Z3854⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1195,(R u100 Z2048 100),(R u121 Z3132 121)⟩,⟨Z476,(R Z1391 u123 123),Z2392,Z3328⟩,⟨Z787,Z1561,(R (R Z2642 u116 116) u123 123),Z3645⟩,⟨Z993,(R (R Z1787 u33 33) u36 36),(R Z2880 u64 64),Z3879⟩⟩,⟨⟨Z139,Z1222,(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨Z532,Z1447,Z2418,Z3488⟩,⟨Z883,Z1585,(R Z2673 u36 36),Z3752⟩,⟨(R Z1041 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2915 57),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨Z287,(R u121 Z1271 121),(R u44 Z2229 44),(R Z3260 u123 123)⟩,⟨Z648,Z1507,(R (R Z2459 u46 46) u64 64),Z3524⟩,⟨Z926,Z1614,Z2795,Z3793⟩,⟨(R u85 Z1107 85),(R u110 (R u101 Z1936 101) 110),(R u121 Z2943 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),Z2019,(R (R Z3074 u28 28) u64 64)⟩,⟨(R u1 Z408 1),(R Z1364 u28 28),(R u110 Z2371 110),Z3311⟩,⟨Z771,Z1542,(R (R Z2591 u116 116) u122 122),Z3610⟩,⟨Z970,(R (R Z1735 u33 33) u36 36),Z2842,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R u100 Z2054 100),(R u121 Z3144 121)⟩,⟨(R u106 Z495 106),Z1422,Z2399,Z3339⟩,⟨Z797,Z1566,Z2648,Z3665⟩,⟨(R Z1014 u28 28),(R u100 Z1799 100),Z2887,Z3883⟩⟩,⟨⟨(R u100 Z174 100),Z1226,Z2170,(R Z3234 u64 64)⟩,⟨Z554,(R u85 Z1475 85),Z2425,Z3500⟩,⟨Z898,Z1591,Z2766,Z3762⟩,⟨(R u85 Z1062 85),(R u101 Z1889 101),(R u57 Z2921 57),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R Z323 u5 5),Z1288,(R u110 (R u101 Z2304 101) 110),Z3292⟩,⟨Z671,Z1513,(R u110 Z2476 110),Z3545⟩,⟨(R Z932 u81 81),(R (R Z1631 u28 28) u64 64),(R Z2804 u117 117),Z3821⟩,⟨Z1128,(R u37 Z1960 37),(R u57 Z2948 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2031,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨(R u65 Z437 65),Z1369,(R u110 Z2375 110),Z3317⟩,⟨Z775,Z1550,Z2601,Z3617⟩,⟨Z980,(R u106 (R u100 Z1752 100) 106),Z2852,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1206,Z2061,(R (R Z3179 u46 46) u64 64)⟩,⟨(R u106 Z505 106),Z1429,Z2409,Z3385⟩,⟨Z812,Z1572,Z2654,Z3690⟩,⟨Z1020,Z1809,Z2905,(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z183 100),Z1235,Z2183,Z3239⟩,⟨Z558,(R u85 Z1490 85),Z2429,Z3509⟩,⟨(R Z904 u17 17),Z1597,Z2771,Z3778⟩,⟨(R u21 Z1078 21),Z1905,(R u57 Z2925 57),Z3945⟩⟩,⟨⟨Z343,(R Z1312 u28 28),(R u101 Z2313 101),Z3297⟩,⟨(R Z697 u46 46),Z1518,(R u57 Z2490 57),Z3566⟩,⟨Z943,Z1639,Z2813,Z3827⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),(R u57 Z2955 57),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4031,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u57 Z3010 57)⟩,⟨Z369,(R Z1338 u122 122),(R u110 (R u106 Z2361 106) 110),Z3302⟩,⟨Z740,Z1530,Z2560,Z3574⟩,⟨Z956,Z1654,(R Z2829 u53 53),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,Z2045,(R u57 Z3112 57)⟩,⟨Z455,Z1384,Z2388,Z3323⟩,⟨Z781,Z1558,Z2636,Z3639⟩,⟨(R Z988 u81 81),Z1765,Z2859,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u121 (R u106 Z2100 106) 121),(R u110 Z3192 110)⟩,⟨Z529,(R Z1441 u76 76),Z2415,Z3456⟩,⟨Z823,Z1582,Z2665,Z3727⟩,⟨(R Z1038 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2910 u116 116),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z262,(R u57 Z1251 57),(R (R Z2220 u108 108) u123 123),Z3257⟩,⟨Z622,Z1503,Z2435,Z3519⟩,⟨Z923,Z1606,Z2791,Z3787⟩,⟨(R u85 Z1103 85),(R u101 Z1932 101),(R u121 Z2940 121),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u57 Z3014 57)⟩,⟨Z403,Z1352,(R u110 (R u106 Z2367 106) 110),Z3308⟩,⟨Z755,Z1539,Z2567,Z3579⟩,⟨Z967,Z1658,Z2839,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1197,(R u100 Z2049 100),(R u121 Z3137 121)⟩,⟨(R (R Z481 u12 12) u42 42),(R Z1392 u123 123),Z2394,Z3331⟩,⟨Z791,Z1562,(R (R Z2644 u116 116) u123 123),Z3649⟩,⟨(R Z1010 u28 28),(R u100 Z1796 100),(R Z2881 u64 64),Z3880⟩⟩,⟨⟨Z141,Z1223,(R u110 (R u106 Z2148 106) 110),Z3211⟩,⟨(R Z534 u12 12),(R u21 Z1449 21),Z2420,Z3489⟩,⟨Z894,Z1586,Z2753,Z3756⟩,⟨(R u21 Z1044 21),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2918 57),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨Z288,(R u121 Z1274 121),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),(R Z3262 u123 123)⟩,⟨Z657,Z1510,(R u110 Z2464 110),Z3525⟩,⟨Z927,(R (R Z1628 u28 28) u64 64),Z2796,Z3797⟩,⟨(R u85 Z1108 85),(R u101 Z1937 101),(R u121 Z2944 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1167 85),Z2025,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨(R u1 Z411 1),(R Z1365 u28 28),(R u110 (R u106 Z2372 106) 110),Z3313⟩,⟨Z772,Z1543,(R Z2592 u122 122),Z3614⟩,⟨Z971,(R u106 (R u100 Z1749 100) 106),Z2849,Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,(R u100 Z2055 100),(R u121 Z3150 121)⟩,⟨Z502,Z1424,Z2401,Z3341⟩,⟨Z805,Z1569,Z2649,Z3668⟩,⟨(R Z1015 u28 28),(R u100 Z1800 100),Z2893,Z3884⟩⟩,⟨⟨(R u100 Z177 100),Z1227,(R u44 Z2175 44),(R Z3235 u64 64)⟩,⟨Z555,(R u85 Z1482 85),Z2426,Z3501⟩,⟨Z899,Z1592,Z2767,Z3763⟩,⟨(R u85 Z1066 85),(R u101 Z1891 101),(R u57 Z2922 57),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨Z331,(R Z1309 u28 28),(R u110 (R u101 Z2307 101) 110),Z3293⟩,⟨Z672,Z1515,(R u110 Z2477 110),Z3546⟩,⟨(R Z934 u81 81),(R (R Z1632 u28 28) u64 64),Z2806,Z3823⟩,⟨Z1129,(R u37 Z1961 37),(R u57 Z2950 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R Z2033 u36 36),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨(R u65 Z440 65),Z1370,(R u110 Z2379 110),Z3318⟩,⟨Z776,Z1552,Z2615,Z3618⟩,⟨Z982,(R u106 (R u100 Z1753 100) 106),(R Z2853 u117 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u57 Z2076 57),(R Z3180 u64 64)⟩,⟨(R Z506 u76 76),Z1431,Z2411,Z3412⟩,⟨Z813,Z1573,Z2656,Z3716⟩,⟨Z1023,Z1810,(R Z2906 u116 116),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1239 57),Z2196,Z3240⟩,⟨(R Z559 u76 76),(R u85 Z1493 85),Z2431,Z3510⟩,⟨(R Z906 u17 17),Z1598,(R Z2776 u53 53),Z3780⟩,⟨(R u21 Z1079 21),(R u37 Z1906 37),(R u57 Z2926 57),Z3946⟩⟩,⟨⟨Z345,(R Z1314 u28 28),(R u101 Z2316 101),Z3298⟩,⟨(R u110 Z706 110),Z1519,(R u121 Z2516 121),Z3568⟩,⟨Z944,Z1640,Z2814,Z3828⟩,⟨(R u21 Z1140 21),(R u37 Z1974 37),(R u57 Z3000 57),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R u57 Z3011 57)⟩,⟨Z385,(R Z1339 u122 122),(R u110 (R u106 Z2362 106) 110),Z3303⟩,⟨Z746,Z1532,Z2562,Z3575⟩,⟨(R Z957 u17 17),Z1655,(R Z2832 u53 53),Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,Z2046,(R u57 Z3117 57)⟩,⟨Z459,(R Z1389 u123 123),Z2390,Z3325⟩,⟨Z785,Z1559,Z2639,Z3641⟩,⟨Z989,Z1782,Z2863,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1219,(R u121 Z2102 121),(R u110 Z3198 110)⟩,⟨Z530,(R Z1443 u76 76),Z2416,Z3460⟩,⟨(R Z824 u76 76),Z1583,(R Z2668 u36 36),Z3729⟩,⟨(R Z1039 u116 116),(R (R u100 Z1866 100) u108 108),(R Z2911 u116 116),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1265 121),(R (R Z2221 u108 108) u123 123),(R Z3258 u123 123)⟩,⟨Z645,Z1504,(R u44 Z2442 44),Z3521⟩,⟨Z924,Z1608,Z2792,Z3789⟩,⟨(R u85 Z1104 85),(R u110 (R u101 Z1933 101) 110),(R u121 Z2941 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1158 85),Z2009,(R u57 Z3015 57)⟩,⟨Z405,(R Z1362 u28 28),(R u110 (R u106 Z2368 106) 110),Z3309⟩,⟨Z757,Z1540,(R (R Z2588 u116 116) u122 122),Z3596⟩,⟨Z968,Z1712,Z2840,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R u100 Z2050 100),(R u121 Z3138 121)⟩,⟨Z491,(R Z1393 u123 123),Z2395,Z3333⟩,⟨Z792,Z1563,(R (R Z2645 u116 116) u123 123),Z3661⟩,⟨(R Z1011 u28 28),(R u100 Z1797 100),(R Z2884 u64 64),Z3881⟩⟩,⟨⟨Z147,Z1224,(R u110 (R u106 Z2161 106) 110),(R Z3232 u64 64)⟩,⟨Z550,(R u21 Z1461 21),Z2421,Z3491⟩,⟨Z896,Z1587,Z2764,Z3758⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2919 57),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨Z292,(R u121 Z1277 121),Z2276,(R Z3263 u123 123)⟩,⟨(R Z666 u69 69),Z1511,(R u110 Z2465 110),Z3528⟩,⟨Z929,(R (R Z1629 u28 28) u64 64),Z2797,Z3817⟩,⟨(R u85 Z1109 85),(R u110 (R u101 Z1939 101) 110),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4064,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),Z2026,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u1 Z415 1),(R Z1366 u28 28),(R u110 (R u106 Z2373 106) 110),Z3314⟩,⟨Z773,Z1544,(R (R Z2593 u116 116) u122 122),Z3615⟩,⟨Z972,(R u100 Z1750 100),Z2850,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1203,(R u100 Z2056 100),(R Z3155 u117 117)⟩,⟨(R u106 Z503 106),Z1425,Z2402,Z3351⟩,⟨Z806,Z1570,Z2651,Z3670⟩,⟨Z1016,(R u100 Z1801 100),Z2895,Z3886⟩⟩,⟨⟨Z179,Z1230,(R u44 Z2179 44),(R Z3236 u64 64)⟩,⟨Z556,(R u85 Z1487 85),Z2427,Z3505⟩,⟨Z901,Z1595,Z2768,Z3775⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),(R u57 Z2923 57),Z3940⟩⟩,⟨⟨Z334,(R Z1310 u28 28),(R u110 (R u101 Z2310 101) 110),Z3295⟩,⟨(R Z694 u46 46),Z1516,(R Z2486 u108 108),Z3563⟩,⟨Z936,Z1635,Z2811,Z3825⟩,⟨(R u21 Z1130 21),(R u37 Z1969 37),(R u57 Z2951 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u100 Z2042 100),Z3105⟩,⟨(R u65 Z441 65),Z1372,Z2382,Z3319⟩,⟨Z777,Z1553,Z2616,Z3619⟩,⟨(R Z983 u81 81),(R u100 Z1754 100),(R Z2855 u117 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u57 Z2080 57),(R (R Z3181 u46 46) u64 64)⟩,⟨Z512,Z1433,Z2412,Z3418⟩,⟨Z817,Z1574,Z2658,Z3722⟩,⟨Z1029,Z1811,(R Z2907 u116 116),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R Z188 u76 76),(R u57 Z1242 57),Z2214,Z3241⟩,⟨(R Z560 u76 76),Z1496,Z2432,Z3512⟩,⟨Z920,Z1599,(R Z2777 u53 53),Z3783⟩,⟨(R u21 Z1080 21),(R u37 Z1908 37),(R u57 Z2927 57),Z3951⟩⟩,⟨⟨Z346,Z1328,(R u101 Z2317 101),Z3299⟩,⟨(R u110 Z707 110),Z1520,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3569⟩,⟨Z945,Z1646,Z2815,Z3829⟩,⟨(R u21 Z1141 21),(R u101 Z1985 101),(R u57 Z3001 57),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1154,(R u101 Z1997 101),(R u57 Z3012 57)⟩,⟨Z400,(R Z1340 u122 122),(R u110 Z2365 110),Z3305⟩,⟨Z747,Z1537,Z2563,Z3577⟩,⟨(R Z959 u17 17),Z1656,Z2837,Z3837⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,Z1193,Z2047,(R u57 Z3118 57)⟩,⟨Z465,(R Z1390 u123 123),Z2391,Z3327⟩,⟨Z786,Z1560,(R (R Z2641 u116 116) u123 123),Z3644⟩,⟨Z990,Z1785,Z2872,Z3878⟩⟩,⟨⟨(R u65 Z130 65),Z1221,(R u121 Z2106 121),(R u110 Z3200 110)⟩,⟨Z531,(R Z1445 u76 76),Z2417,Z3467⟩,⟨(R Z825 u76 76),Z1584,(R Z2672 u36 36),Z3739⟩,⟨(R Z1040 u116 116),(R (R u100 Z1867 100) u116 116),(R u57 Z2914 57),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z284,(R u121 Z1268 121),(R Z2222 u123 123),(R Z3259 u123 123)⟩,⟨Z647,Z1506,(R u44 Z2453 44),Z3522⟩,⟨Z925,Z1609,Z2794,Z3792⟩,⟨(R u85 Z1106 85),(R u101 Z1934 101),(R u121 Z2942 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2011,Z3052⟩,⟨Z406,(R Z1363 u28 28),(R u110 Z2370 110),Z3310⟩,⟨Z761,Z1541,(R (R Z2589 u116 116) u122 122),Z3608⟩,⟨Z969,(R (R (R Z1734 u33 33) u36 36) u42 42),Z2841,Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4140,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1200,Z2052,(R u121 Z3143 121)⟩,⟨(R u106 Z492 106),Z1421,Z2398,Z3337⟩,⟨Z793,Z1565,(R Z2646 u123 123),Z3663⟩,⟨(R Z1013 u28 28),(R u100 Z1798 100),(R Z2885 u64 64),Z3882⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1225,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3233 u64 64)⟩,⟨Z551,Z1470,Z2424,Z3495⟩,⟨Z897,Z1588,Z2765,Z3759⟩,⟨(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2920 57),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨Z305,(R Z1282 u81 81),(R Z2299 u46 46),Z3291⟩,⟨(R Z670 u69 69),Z1512,(R u110 Z2475 110),Z3540⟩,⟨(R Z930 u81 81),(R Z1630 u64 64),(R Z2803 u117 117),Z3818⟩,⟨(R u85 Z1111 85),Z1958,(R u57 Z2947 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2027,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u65 Z434 65),Z1367,(R u110 (R u106 Z2374 106) 110),Z3316⟩,⟨Z774,Z1549,Z2594,Z3616⟩,⟨Z979,(R u100 Z1751 100),Z2851,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1205,Z2057,Z3158⟩,⟨(R u106 Z504 106),Z1427,Z2406,Z3372⟩,⟨Z811,Z1571,Z2652,Z3672⟩,⟨Z1017,Z1808,Z2899,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z180 100),Z1231,Z2181,Z3237⟩,⟨Z557,(R u85 Z1488 85),Z2428,Z3508⟩,⟨Z903,Z1596,Z2770,Z3776⟩,⟨Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57),Z3944⟩⟩,⟨⟨Z335,(R Z1311 u28 28),(R u110 (R u101 Z2311 101) 110),Z3296⟩,⟨(R Z695 u46 46),Z1517,Z2488,Z3564⟩,⟨Z941,Z1637,Z2812,Z3826⟩,⟨(R u21 Z1131 21),(R u37 Z1970 37),(R u57 Z2953 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R u100 Z2043 100),(R u57 Z3106 57)⟩,⟨(R u65 Z443 65),Z1373,Z2385,Z3321⟩,⟨Z779,Z1554,Z2618,Z3620⟩,⟨(R Z985 u81 81),(R u106 Z1755 106),(R Z2856 u117 117),Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u121 (R u106 Z2093 106) 121),(R (R Z3182 u46 46) u64 64)⟩,⟨Z524,Z1435,Z2413,Z3424⟩,⟨Z818,Z1579,Z2660,Z3725⟩,⟨Z1036,(R Z1817 u97 97),(R Z2908 u116 116),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨Z258,(R u57 Z1245 57),(R (R Z2217 u108 108) u123 123),Z3247⟩,⟨Z618,Z1500,Z2433,Z3515⟩,⟨Z921,Z1601,(R Z2778 u53 53),Z3784⟩,⟨(R u21 Z1083 21),(R u37 Z1911 37),(R u57 Z2929 57),Z3952⟩⟩,⟨⟨(R Z348 u69 69),(R Z1336 u122 122),(R u110 (R u106 Z2356 106) 110),Z3300⟩,⟨Z718,Z1527,Z2541,Z3570⟩,⟨Z946,Z1649,Z2823,Z3830⟩,⟨(R u21 Z1142 21),(R u101 Z1986 101),(R u57 Z3002 57),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
